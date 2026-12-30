/* Frames of an animation after the first one
 *
 * A block of them is one of these kinds. The file tells it by the number of a segment, section 5.9.14 of the specification:
 * these can say that all of their blocks come from the last frame, from which place there, and that nothing else follows. */
#pragma once
#include "encoder-blocks.h"
#include "encoder-earlier.h"
#include "encoder-exact.h"
#include "encoder-moves.h"
#include "encoder-symbols.h"

enum Kind {
	OWN,                         /* predicted from the pixels around it, as in a still picture */
	CHANGED,                     /* the last frame, and a difference */
	SAME,                        /* only the last frame */
	MOVED,                       /* another place of the last frame, and maybe a difference */
	BACK,                        /* an earlier frame, and maybe a difference */
};

/* For an area, in the order of a file: the waves of the difference from one place of the last frame, and if blocks of 8 x 8 pixels
 * have four transforms */
typedef struct {
	vec of4[16][8], of8[16][8], of16[4][32], of32[32];
	uint8_t split[16];
} Change;

typedef struct {
	/* The last picture as decoders have it */
	uint8_t *planes[PLANES];
	int strides[PLANES];
	/* If something moves, two rows of superblocks, which wait until nothing needs the last picture there */
	uint8_t *waiting[PLANES];
	/* For each 8 x 8 pixels, one more than their kind. The first row and column are zero. */
	uint8_t *kinds;
	int columns;
	/* The tables after the last frame, and after the first tile of this one */
	uint16_t tables[8 * PROBABILITY_VECTORS] __attribute__((aligned(16))), next[8 * PROBABILITY_VECTORS];
	/* What the last frame has in place of the superblock, and which squares of 8 x 8 pixels didn't change since then. Those
	 * outside of the picture count as well. */
	uint8_t pixels[PLANES][PLANE_BYTES] __attribute__((aligned(16)));
	uint64_t same;
	/* The same squares for all superblocks, and how many others there are */
	uint64_t *all_same;
	int changed;
	/* The same for pixels that move, if there is a shift. Halved colors are between two others if it's odd. Then blocks of
	 * 4 x 4 of them have others than larger ones, and those are in the last two planes. */
	Shift shift, shift_before;
	int kinds_used, moves, between;
	uint8_t moved[PLANES + 2][PLANE_BYTES] __attribute__((aligned(16)));
	uint64_t moved_same;
	/* The same for the earlier frame that is used */
	Earlier earlier;
	uint64_t back_same;
	uint8_t back[PLANES][PLANE_BYTES] __attribute__((aligned(16)));
	/* For the current area: the kinds of blocks, and the difference for those with CHANGED, MOVED and BACK */
	uint8_t kind[16];
	Change changes[3];
	int has_back;                /* Is there anything from the earlier frame in this superblock? */
} Later;

/* The squares of a block in the superblock, as bits */
INLINE uint64_t
squares_of(int x, int y, int log)
{
	const int n = 1 << (log - 3);
	uint64_t row = (((uint64_t) 1 << n) - 1) << x / 8, all = 0;
	for (int i = 0; i < n; i++)
		all |= row << (y + 8 * i);
	return all;
}

/* The pixels of the last frame from which a block with sides of 2^log comes, for a plane */
INLINE const uint8_t *
source_of(const Later *l, int plane, enum Kind kind, int log)
{
	return kind == BACK ? l->back[plane] : kind != MOVED ? l->pixels[plane] : l->moved[plane && l->between && log == 3 ? plane + 2 : plane];
}

/* Compare the pixels of a superblock with those of the last frame. Only the bits in `mask` count. */
STEP uint64_t
find_same(const uint8_t *now, const uint8_t *before, size_t stride, int width, int height, uint32_t mask)
{
	uint64_t others = 0;
	const vec used = wasm_i32x4_splat(mask);
	for (int top = 0; top < height; top += 8, now += 8 * stride, before += 8 * stride) {
		const int rows = at_most(height - top, 8);
		/* In most of them, nothing changed. */
		vec any = used;
		if (width % 4 == 0) {
			any = wasm_i8x16_const_splat(0);
			for (int y = 0; y < rows; y++)
				for (int x = 0; x < width; x += 4)
					any = wasm_v128_or(any, wasm_v128_xor(wasm_v128_load(now + y * stride + 4 * x), wasm_v128_load(before + y * stride + 4 * x)));
		}
		if (!wasm_v128_any_true(wasm_v128_and(any, used)))
			continue;
		for (int y = 0; y < rows; y++) {
			const uint8_t *const p = now + y * stride, *const q = before + y * stride;
			uint64_t row = 0;
			int x = 0;
			for (; x + 8 <= width; x += 8) {
				const vec c = wasm_v128_xor(wasm_v128_load(p + 4 * x), wasm_v128_load(q + 4 * x));
				const vec d = wasm_v128_xor(wasm_v128_load(p + 4 * x + 16), wasm_v128_load(q + 4 * x + 16));
				row |= (uint64_t) wasm_v128_any_true(wasm_v128_and(wasm_v128_or(c, d), used)) << x / 8;
			}
			for (; x < width; x++) {
				uint32_t c, d;
				memcpy(&c, p + 4 * x, 4);
				memcpy(&d, q + 4 * x, 4);
				row |= (uint64_t) (((c ^ d) & mask) != 0) << x / 8;
			}
			others |= row << top;
		}
	}
	return ~others;
}

/* ---- Which blocks change ---- */

/* What is left of the waves of a square after the last frame */
INLINE void
difference(const vec *waves, const uint8_t *before, int log, vec *out)
{
	const int count = log == 2 ? 2 : log == 3 ? 8 : 32;
	forward(before, out, log);
	for (int i = 0; i < count; i++)
		out[i] = wasm_i16x8_sub(waves[i], out[i]);
}

/* What the difference of 8 x 8 pixels costs with the better kind of transforms */
STEP int
plan_change8(Change *c, const Plan *p, const uint8_t *before, int number, const Quantizer q[SIZES])
{
	vec *const small = c->of4[number], *const large = c->of8[number], sum = wasm_i16x8_const_splat(0);
	difference(p->of8[number], before, 3, large);
	forward4(before, small);
	forward4(before + 4 * PITCH, small + 4);
	for (int i = 0; i < 8; i++)
		small[i] = wasm_i16x8_sub(p->of4[number][i], small[i]);
	for (int i = 0; i < 8; i += 2)
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(small[i], small[i + 1], q[0].cost)));
	const int parts = sum16(sum) + 4 * COST_OF_4, whole = cost_with_first(large, 8, q[1].cost) + COST_OF_8;
	c->split[number] = parts < whole;
	return parts < whole ? parts : whole;
}

/* How different 8 x 8 pixels are */
INLINE int
distance8(const uint8_t *a, const uint8_t *b)
{
	vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
	for (int y = 0; y < 8; y += 2) {
		const vec x = wasm_v128_load64_lane(a + (y + 1) * PITCH, wasm_v128_load64_zero(a + y * PITCH), 1);
		const vec z = wasm_v128_load64_lane(b + (y + 1) * PITCH, wasm_v128_load64_zero(b + y * PITCH), 1);
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_or(wasm_u8x16_sub_sat(x, z), wasm_u8x16_sub_sat(z, x))));
	}
	return sum16(sum);
}

/* The best place for a block, in the last frame, at a shift there or in an earlier one, from what they cost. `least` becomes that cost. */
INLINE enum Kind
better_place(const int costs[3], int *least)
{
	const int best = costs[2] < costs[0] && costs[2] < costs[1] ? 2 : costs[1] < costs[0];
	*least = costs[best];
	return best == 2 ? BACK : best ? MOVED : CHANGED;
}

/* As plan_area() */
STEP void
plan_changes(Later *l, Scene *s, int colors, int left, int top, int width, int height)
{
	Plan *const p = &s->plan;
	uint8_t *at[PLANES];
	find_planes(s, left, top, at);
	const Quantizer *const q = s->quantizers[0];
	const vec *const factors = s->quantizers[1][3 - s->halved - 2].cost;
	int all = 0, large = 0, own_colors = 0, colors32[3] = { 0 }, costs[3] = { 0, INT32_MAX, INT32_MAX }, least;
	/* Which of these places are worth a try, as bits, and which ones for the whole area */
	int places = 1, try_all = 7;
	/* What one of them has for the area */
#define FOR_PLACES(i) for (int i = 0; i < 3; i++) if (places >> i & 1)
#define BEFORE(k, i, log) (source_of(l, k, i == 2 ? BACK : i ? MOVED : CHANGED, log) + (at[k] - s->pixels[k]))
	for (int quarter = 0; quarter < 4; quarter++) {
		const int x = across_of(4 * quarter), y = down_of(4 * quarter);
		if (x >= width || y >= height)
			continue;
		int parts = 0, small = 0, own = 0, colors16[3] = { 0 };
		if (l->moves || l->has_back) {
			int closer = 1;
			for (int i = 4 * quarter; i < 4 * quarter + 4; i++) {
				const int across = across_of(i), down = down_of(i), place = down * PITCH + across;
				if (across >= width || down >= height)
					continue;
				const int still = distance8(at[LUMA] + place, BEFORE(LUMA, 0, 3) + place);
				if (l->moves)
					closer |= (distance8(at[LUMA] + place, BEFORE(LUMA, 1, 3) + place) < still) << 1;
				if (l->has_back)
					closer |= (distance8(at[LUMA] + place, BEFORE(LUMA, 2, 3) + place) < still) << 2;
			}
			places = closer;
			costs[1] = costs[2] = INT32_MAX;
			try_all &= closer;
		}
		for (int i = 4 * quarter; i < 4 * quarter + 4; i++) {
			const int across = across_of(i), down = down_of(i);
			if (across >= width || down >= height)
				continue;
			int new = 0, colors8[3] = { 0 };
			const uint64_t square = (uint64_t) 1 << (top + down + (left + across) / 8);
			const int place = down * PITCH + across;
			for (int k = BLUE; k < PLANES && colors; k++) {
				const int from = (down >> s->halved) * PITCH + (across >> s->halved), size = 3 - s->halved, count = size == 2 ? 2 : 8;
				vec waves[8], others[8];
				forward(at[k] + from, waves, size);
				new += cost_of(waves, count, factors);
				FOR_PLACES(j) {
					difference(waves, BEFORE(k, j, 3) + from, size, others);
					colors8[j] += cost_with_first(others, count, factors);
				}
			}
			own += new;
			new += plan8(p, at[LUMA] + place, i, left + across, top + down, q);
			small += p->parts[i] != WHOLE;
			FOR_PLACES(j) {
				colors16[j] += colors8[j];
				costs[j] = colors8[j] + plan_change8(&l->changes[j], p, BEFORE(LUMA, j, 3) + place, i, q) + COST_OF_CHANGE;
			}
			const enum Kind kind = better_place(costs, &least);
			l->kind[i] = least <= new ? kind : OWN;
			least = at_most(least, new);
			parts += (l->same | l->back_same) & square ? COST_OF_SAME : least;
		}
		if (x + 16 <= width && y + 16 <= height) {
			const int from = y * PITCH + x;
			int whole = INT32_MAX;
			if (small <= MOST_SMALL)
				whole = plan16(p, at[LUMA] + from, quarter, left + x, top + y, parts, &q[2]) + own;
			else {
				forward16(at[LUMA] + from, p->of16[quarter]);
				p->angle16[quarter] = 0;
			}
			FOR_PLACES(j) {
				vec *const waves = l->changes[j].of16[quarter];
				difference(p->of16[quarter], BEFORE(LUMA, j, 4) + from, 4, waves);
				costs[j] = cost_with_first(waves, 32, q[2].cost) + COST_OF_16 + COST_OF_CHANGE + colors16[j];
			}
			enum Kind kind = better_place(costs, &least);
			if (least <= whole)
				whole = least;
			else
				kind = OWN;
			if (whole < parts) {
				memset(p->log + 4 * quarter, 4, 4);
				l->kind[4 * quarter] = kind;
				large++;
				parts = whole;
			}
		}
		all += parts;
		own_colors += own;
		FOR_PLACES(j)
			colors32[j] += colors16[j];
	}
	if (width < AREA || height < AREA || large < 4)
		return;
	const int own = plan32(p, at[LUMA], left, top, &q[3]) + own_colors;
	places = l->moves || l->has_back ? try_all : 1;
	costs[1] = costs[2] = INT32_MAX;
	FOR_PLACES(j) {
		Change *const c = &l->changes[j];
		difference(p->of32, BEFORE(LUMA, j, 5), 5, c->of32);
		costs[j] = cost_with_first(c->of32, 32, q[3].cost) + cost_of_lost(c->of32, c->of16, &q[3]) + COST_OF_32 + COST_OF_CHANGE + colors32[j];
	}
	const enum Kind kind = better_place(costs, &least);
	if (at_most(own, least) < all && (!colors || has_smooth_colors(at, AREA >> s->halved, q[3].smooth))) {
		memset(p->log, 5, 16);
		l->kind[0] = least <= own ? kind : OWN;
	}
#undef BEFORE
#undef FOR_PLACES
}

/* ---- Coding ---- */

/* Whether decoders have enough bits for the waves of a transform. Differences can be twice as large as pixels. */
INLINE int
is_possible(const Quantizer *q, const vec *waves, int log)
{
	const int wide = log > 3 || log == 2 ? 2 : 1, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	vec sums[2] = { wasm_i16x8_const_splat(0), wasm_i16x8_const_splat(0) };
	for (int i = 0; i < count; i++)
		sums[i & (wide - 1)] = wasm_u16x8_add_sat(sums[i & (wide - 1)], wasm_i16x8_abs(waves[i]));
	return fits(q, sums[0], sums[1]);
}

/* A block with a difference, of which the first square has a number in the plan. Returns 0 and changes nothing if the difference
 * is too large, as between black and white. */
STEP int
code_change(Scene *s, Later *l, Block *b, uint8_t *const at[PLANES], int planes, int number, enum Kind kind)
{
	const int log = b->log, size = log - s->halved;
	const Change *const c = &l->changes[kind == BACK ? 2 : kind == MOVED];
	const int split = log == 3 && c->split[number];
	const uint8_t *before[PLANES];
	vec values[32], rest[2][32];
	for (int k = 0; k < planes; k++)
		before[k] = source_of(l, k, kind, log) + (at[k] - s->pixels[k]);
	const vec *const waves = log == 3 ? c->of8[number] : log == 4 ? c->of16[number / 4] : c->of32;
	int possible = split || is_possible(&s->quantizers[0][log - 2], waves, log);
	for (int i = 0; i < 4 && split; i++)
		possible &= is_possible(&s->quantizers[0][0], c->of4[number] + 2 * i, 2);
	for (int k = BLUE; k < planes; k++) {
		vec source[32];
		forward(at[k], source, size);
		difference(source, before[k], size, rest[k - 1]);
		possible &= is_possible(&s->quantizers[1][size - 2], rest[k - 1], size);
	}
	if (!possible)
		return 0;
	b->split = split;
	copy_block(at[LUMA], before[LUMA], 1 << log);
	if (b->split)
		for (int i = 0; i < 4; i++)
			b->ends[LUMA][i] = code_waves(&s->quantizers[0][0], c->of4[number] + 2 * i, 2, s->levels[LUMA] + 16 * i, values,
				at[LUMA] + (i & 1) * 4 + (i >> 1) * 4 * PITCH);
	else
		b->ends[LUMA][0] = code_waves(&s->quantizers[0][log - 2], waves, log, s->levels[LUMA], values, at[LUMA]);
	for (int k = BLUE; k < planes; k++) {
		copy_block(at[k], before[k], 1 << size);
		b->ends[k][0] = code_waves(&s->quantizers[1][size - 2], rest[k - 1], size, s->levels[k], values, at[k]);
	}
	return 1;
}

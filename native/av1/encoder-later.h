/* Frames of an animation after the first one
 *
 * A block of them is one of three kinds. The file tells it by the number of a segment, section 5.9.14 of the specification:
 * these can say that all of their blocks come from the last frame, from the same place there, and that nothing else follows. */
#pragma once
#include "encoder-blocks.h"
#include "encoder-exact.h"
#include "encoder-symbols.h"

enum Kind {
	OWN,                         /* predicted from the pixels around it, as in a still picture */
	CHANGED,                     /* the last frame, and a difference */
	SAME,                        /* only the last frame */
	KINDS_OF_BLOCKS,
};

typedef struct {
	/* The last picture as decoders have it */
	uint8_t *planes[PLANES];
	int strides[PLANES];
	/* For each 8 x 8 pixels, one more than their kind. The first row and column are zero. */
	uint8_t *kinds;
	int columns;
	/* The tables after the last frame, and after the first tile of this one */
	uint16_t tables[8 * PROBABILITY_VECTORS] __attribute__((aligned(16))), next[8 * PROBABILITY_VECTORS];
	/* What the last frame has in place of the superblock, and which squares of 8 x 8 pixels didn't change since then. Those
	 * outside of the picture count as well. */
	uint8_t pixels[PLANES][PLANE_BYTES] __attribute__((aligned(16)));
	uint64_t same;
	/* For the current area, in the order of a file: the waves of the difference, the kinds of blocks, and if CHANGED ones of
	 * 8 x 8 pixels have four transforms */
	vec of4[16][8], of8[16][8], of16[4][32], of32[32];
	uint8_t kind[16], split[16];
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

/* Compare the pixels of a superblock with those of the last frame. Only the bits in `mask` count. */
STEP uint64_t
find_same(const uint8_t *now, const uint8_t *before, size_t stride, int width, int height, uint32_t mask)
{
	uint64_t others = 0;
	const vec used = wasm_i32x4_splat(mask);
	for (int y = 0; y < height; y++, now += stride, before += stride) {
		int x = 0;
		uint64_t row = 0;
		for (; x + 8 <= width; x += 8) {
			const vec a = wasm_v128_xor(wasm_v128_load(now + 4 * x), wasm_v128_load(before + 4 * x));
			const vec b = wasm_v128_xor(wasm_v128_load(now + 4 * x + 16), wasm_v128_load(before + 4 * x + 16));
			row |= (uint64_t) wasm_v128_any_true(wasm_v128_and(wasm_v128_or(a, b), used)) << x / 8;
		}
		for (; x < width; x++) {
			uint32_t a, b;
			memcpy(&a, now + 4 * x, 4);
			memcpy(&b, before + 4 * x, 4);
			row |= (uint64_t) (((a ^ b) & mask) != 0) << x / 8;
		}
		others |= row << (y & ~7);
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

/* What the colors of 8 x 8 pixels cost: from the last frame, and with a flat prediction */
INLINE void
compare_colors(const uint8_t *at, const uint8_t *before, int log, const vec *factors, int *changed, int *own)
{
	vec waves[8], others[8];
	const int count = log == 2 ? 2 : 8;
	forward(at, waves, log);
	difference(waves, before, log, others);
	*own += cost_of(waves, count, factors);
	*changed += cost_with_first(others, count, factors);
}

/* What the difference of 8 x 8 pixels costs with the better kind of transforms */
STEP int
plan_change8(Later *l, const Plan *p, const uint8_t *before, int number, const Quantizer q[SIZES])
{
	vec *const small = l->of4[number], *const large = l->of8[number], sum = wasm_i16x8_const_splat(0);
	difference(p->of8[number], before, 3, large);
	forward4(before, small);
	forward4(before + 4 * PITCH, small + 4);
	for (int i = 0; i < 8; i++)
		small[i] = wasm_i16x8_sub(p->of4[number][i], small[i]);
	for (int i = 0; i < 8; i += 2)
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(small[i], small[i + 1], q[0].cost)));
	const int parts = sum16(sum) + 4 * COST_OF_4, whole = cost_with_first(large, 8, q[1].cost) + COST_OF_8;
	l->split[number] = parts < whole;
	return parts < whole ? parts : whole;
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
	int all = 0, large = 0, changed_colors = 0, own_colors = 0;
	/* What is at the same place of the last frame */
#define BEFORE(k) (l->pixels[k] + (at[k] - s->pixels[k]))
	for (int quarter = 0; quarter < 4; quarter++) {
		const int x = across_of(4 * quarter), y = down_of(4 * quarter);
		if (x >= width || y >= height)
			continue;
		int parts = 0, small = 0, changed = 0, own = 0;
		for (int i = 4 * quarter; i < 4 * quarter + 4; i++) {
			const int across = across_of(i), down = down_of(i);
			if (across >= width || down >= height)
				continue;
			int change = 0, new = 0;
			for (int k = BLUE; k < PLANES && colors; k++) {
				const int from = (down >> s->halved) * PITCH + (across >> s->halved);
				compare_colors(at[k] + from, BEFORE(k) + from, 3 - s->halved, factors, &change, &new);
			}
			changed += change;
			own += new;
			new += plan8(p, at[LUMA] + down * PITCH + across, i, left + across, top + down, q);
			small += p->parts[i] != WHOLE;
			change += plan_change8(l, p, BEFORE(LUMA) + down * PITCH + across, i, q) + COST_OF_CHANGE;
			const int same = l->same >> (top + down + (left + across) / 8) & 1;
			l->kind[i] = change <= new ? CHANGED : OWN;
			parts += same ? COST_OF_SAME : change <= new ? change : new;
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
			difference(p->of16[quarter], BEFORE(LUMA) + from, 4, l->of16[quarter]);
			const int change = cost_with_first(l->of16[quarter], 32, q[2].cost) + COST_OF_16 + COST_OF_CHANGE + changed;
			const enum Kind kind = change <= whole ? CHANGED : OWN;
			if (change <= whole)
				whole = change;
			if (whole < parts) {
				memset(p->log + 4 * quarter, 4, 4);
				l->kind[4 * quarter] = kind;
				large++;
				parts = whole;
			}
		}
		all += parts;
		changed_colors += changed;
		own_colors += own;
	}
	if (width < AREA || height < AREA || large < 4)
		return;
	const int own = plan32(p, at[LUMA], left, top, &q[3]) + own_colors;
	difference(p->of32, BEFORE(LUMA), 5, l->of32);
	const int change = cost_with_first(l->of32, 32, q[3].cost) + cost_of_lost(l->of32, l->of16, &q[3]) + COST_OF_32 + COST_OF_CHANGE + changed_colors;
	if (at_most(own, change) < all && (!colors || has_smooth_colors(at, AREA >> s->halved, q[3].smooth))) {
		memset(p->log, 5, 16);
		l->kind[0] = change <= own ? CHANGED : OWN;
	}
#undef BEFORE
}

/* ---- Coding ---- */

INLINE void
copy_block(uint8_t *to, const uint8_t *from, int n)
{
	for (int y = 0; y < n; y++) {
		if (n == 4)
			memcpy(to + y * PITCH, from + y * PITCH, 4);
		else if (n == 8)
			memcpy(to + y * PITCH, from + y * PITCH, 8);
		else
			for (int x = 0; x < n; x += 16)
				wasm_v128_store(to + y * PITCH + x, wasm_v128_load(from + y * PITCH + x));
	}
}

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

/* A block of the kind CHANGED, of which the first square has a number in the plan. Returns 0 and changes nothing if the difference
 * is too large, as between black and white. */
STEP int
code_change(Scene *s, Later *l, Block *b, uint8_t *const at[PLANES], int planes, int number)
{
	const int log = b->log, size = log - s->halved, split = log == 3 && l->split[number];
	vec values[32], rest[2][32];
	uint8_t *const before = l->pixels[LUMA] + (at[LUMA] - s->pixels[LUMA]);
	const vec *const waves = log == 3 ? l->of8[number] : log == 4 ? l->of16[number / 4] : l->of32;
	int possible = split || is_possible(&s->quantizers[0][log - 2], waves, log);
	for (int i = 0; i < 4 && split; i++)
		possible &= is_possible(&s->quantizers[0][0], l->of4[number] + 2 * i, 2);
	for (int k = BLUE; k < planes; k++) {
		vec source[32];
		forward(at[k], source, size);
		difference(source, l->pixels[k] + (at[k] - s->pixels[k]), size, rest[k - 1]);
		possible &= is_possible(&s->quantizers[1][size - 2], rest[k - 1], size);
	}
	if (!possible)
		return 0;
	b->split = split;
	copy_block(at[LUMA], before, 1 << log);
	if (b->split)
		for (int i = 0; i < 4; i++)
			b->ends[LUMA][i] = code_waves(&s->quantizers[0][0], l->of4[number] + 2 * i, 2, s->levels[LUMA] + 16 * i, values,
				at[LUMA] + (i & 1) * 4 + (i >> 1) * 4 * PITCH);
	else
		b->ends[LUMA][0] = code_waves(&s->quantizers[0][log - 2], waves, log, s->levels[LUMA], values, at[LUMA]);
	for (int k = BLUE; k < planes; k++) {
		copy_block(at[k], l->pixels[k] + (at[k] - s->pixels[k]), 1 << size);
		b->ends[k][0] = code_waves(&s->quantizers[1][size - 2], rest[k - 1], size, s->levels[k], values, at[k]);
	}
	return 1;
}

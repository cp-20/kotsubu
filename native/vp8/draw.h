/* Draws a macroblock: predictions from the samples around it (RFC 6386, 12), and
 * what its levels add to them (14). */
#pragma once
#include <stdint.h>
#include <string.h>
#include "inverse.h"
#include "predict.h"
#include "state.h"

/* ---- Changes ---- */

/* Changes have two bytes for each sample: how much to add, and then for all of them how much to take away. One of
 * both is 0. 255 is enough for all larger numbers, because a sample ends there or at 0. */
INLINE void
keep_changes(int16_t block[16], vec low, vec high)
{
	wasm_v128_store(block, wasm_u8x16_narrow_i16x8(low, high));
	const vec zero = wasm_i16x8_const_splat(0);
	wasm_v128_store(block + 8, wasm_u8x16_narrow_i16x8(wasm_i16x8_sub(zero, low), wasm_i16x8_sub(zero, high)));
}

/* Levels are in the order of ZIGZAG_PAIRED, which the transform needs. Turn those of a
 * block into changes. `first` has the steps for eight of them, and `others` those for
 * the rest. */
INLINE void
transform_block(int16_t b[16], vec first, vec others)
PROMISE(
	needs(object(b, 32)) writes(bytes(b, 32))
	VP8_MEANS(
		writes(said_transform)
		gives(said_transform.calls == before(said_transform.calls) + (before(said_transform.calls) < 2) && !said_transform.alone)
		gives(said_transform.level == before(b[any_place & 15]) && said_transform.result == b[any_place & 15] && said_transform.step == VP8_STEP(first, others))
	)
)
{
	vp8_says_transform(b, VP8_STEP(first, others), 0);
	const vec low = wasm_i16x8_mul(wasm_v128_load(b), first), high = wasm_i16x8_mul(wasm_v128_load(b + 8), others);
	vec v[2];
	differences(low, high, v);
	keep_changes(b, v[0], v[1]);
	vp8_says_transformed(b);
}

/* The same if only the first one isn't zero. If that is zero, too, nothing changes.
 * Meaning: values */
INLINE void
spread_first(int16_t b[16], int step)
PROMISE(
	needs(object(b, 32) && step >= 0 && step <= 65535) writes(bytes(b, 32))
	VP8_MEANS(
		writes(said_transform)
		gives(said_transform.calls == before(said_transform.calls) + (before(said_transform.calls) < 2) && said_transform.alone == 1)
		gives(said_transform.level == before(b[any_place & 15]) && said_transform.result == b[any_place & 15] && said_transform.step == step)
		gives(before(b[0]) != 0 || (b[0] == 0 && b[any_place & 15] == 0))
	)
)
{
	vp8_says_transform(b, step, 1);
	const vec v = wasm_i16x8_splat(((int16_t) (b[0] * step) + 4) >> 3);
	keep_changes(b, v, v);
	vp8_says_transformed(b);
}

/* There are 16 blocks of brightness and 8 of colors. Each has a proof of its own, see "cases" in prove.mjs. */
#ifdef FOR_BRIGHTNESS
#define SIXTEEN(found) FOR_BRIGHTNESS
#else
#define SIXTEEN(found) ((found) >> 16 != 0)
#endif

/* The same for all blocks. Proof: cases FOR_BRIGHTNESS
 * Meaning: cases FOR_BRIGHTNESS; no-tables */
STEP void
transform_blocks(int16_t (*blocks)[16], Found found, const Steps steps)
PROMISE(
	needs(found >> 32 == 0 && (found >> 16 != 0) == SIXTEEN(found) && object(blocks, SIXTEEN(found) ? 512 : 256) && object(steps, sizeof(Steps)))
	writes(SIXTEEN(found): bytes(blocks, 512); !SIXTEEN(found): bytes(blocks, 256))
	VP8_MEANS(
		needs((said_part_from == FIRST_BRIGHTNESS || said_part_from == FIRST_COLOR) && said_transform.calls == 0 && (VP8_OTHER_PART(found) || said_change.calls == 0) && VP8_FOUND_IN(found) != 3)
		writes(said_transform, said_change)
		gives(said_transform.calls == 0 && (VP8_OTHER_PART(found) ? VP8_CHANGE_STAYS(before) :
			VP8_BLOCK_CHANGED(VP8_BLOCK_IN(blocks, found), steps, VP8_FOUND_IN(found), before(VP8_BLOCK_IN(blocks, found)))))
	)
)
{
	const vec others = wasm_i16x8_splat(steps[1]), first = wasm_i16x8_replace_lane(others, 0, steps[0]);
	const Found ones = found & (~0ull / 3 * ONE), many = found & (~0ull / 3 * MANY);
	for (Found left = many; left; left &= left - 1)
	LOOP(
		writes(left VP8_ALSO(said_transform, said_change); SIXTEEN(found): bytes(blocks, 512); !SIXTEEN(found): bytes(blocks, 256))
		keeps((left & ~many) == 0)
		VP8_MEANS(keeps(said_transform.calls == 0 && (VP8_OTHER_PART(found) ? VP8_CHANGE_STAYS(entered) :
			VP8_BLOCK_CHANGED(VP8_BLOCK_IN(blocks, found), steps, VP8_FOUND_IN(many & ~left), entered(VP8_BLOCK_IN(blocks, found))))))
		lessens(left)
	)
	{
		transform_block(blocks[__builtin_ctzll(left) / 2], first, others);
		vp8_says_changed(said_part_from + __builtin_ctzll(left) / 2);
	}
	for (Found left = ones; left; left &= left - 1)
	LOOP(
		writes(left VP8_ALSO(said_transform, said_change); SIXTEEN(found): bytes(blocks, 512); !SIXTEEN(found): bytes(blocks, 256))
		keeps((left & ~ones) == 0)
		VP8_MEANS(keeps(said_transform.calls == 0 && (VP8_OTHER_PART(found) ? VP8_CHANGE_STAYS(entered) :
			VP8_FOUND_IN(many) ? VP8_BLOCK_IN(blocks, found) == entered(VP8_BLOCK_IN(blocks, found)) && VP8_CHANGE_STAYS(entered) :
			VP8_BLOCK_CHANGED(VP8_BLOCK_IN(blocks, found), steps, VP8_FOUND_IN(ones & ~left), entered(VP8_BLOCK_IN(blocks, found))))))
		lessens(left)
	)
	{
		spread_first(blocks[__builtin_ctzll(left) / 2], steps[0]);
		vp8_says_changed(said_part_from + __builtin_ctzll(left) / 2);
	}
}

/* The inverse of the transform for the first level of each block of brightness
 * (14.3). The levels are zero afterwards. Returns ONE for each block that gets something.
 * Meaning: no-tables */
STEP Found
second_transform(int16_t levels[16], const Steps steps, int16_t (*blocks)[16])
PROMISE(
	needs(object(levels, 32) && object(steps, sizeof(Steps)) && object(blocks, 512))
	writes(bytes(levels, 32), bytes(blocks, 512))
	gives(returned >> 32 == 0)
	VP8_MEANS(
		gives(VP8_OTHERS(blocks) == before(VP8_OTHERS(blocks)) && (levels)[any_place & 15] == 0)
		gives((blocks)[((unsigned) any_block - 1) & 15][0] == 0 || (returned >> 2 * (((unsigned) any_block - 1) & 15) & 3))
		gives((returned & 0xaaaaaaaaull) == 0 && (returned != 0) == said_second.any)
		writes(said_second)
		gives(said_second.calls == before(said_second.calls) + (before(said_second.calls) < 2) && said_second.level == before((levels)[any_place & 15]))
		gives(said_second.step == steps[(any_place & 15) > 0] && said_second.first == (blocks)[((unsigned) any_block - 1) & 15][0])
	)
)
{
	int16_t in[16];
	int t[16];
	Found used = 0;
	vp8_says_second_transform(levels, steps);
	/* The rows are in pairs. */
	for (int i = 0; i < 16; i++)
		in[i] = levels[i / 8 * 8 + 2 * (i % 4) + i / 4 % 2] * steps[i > 0];
	memset(levels, 0, 16 * sizeof(*levels));
	for (int i = 0; i < 4; i++) {
		const int a = in[i] + in[12 + i], b = in[4 + i] + in[8 + i], c = in[4 + i] - in[8 + i], d = in[i] - in[12 + i];
		t[i] = a + b;
		t[4 + i] = c + d;
		t[8 + i] = a - b;
		t[12 + i] = d - c;
	}
	for (int i = 0; i < 16; i += 4) {
		const int a = t[i] + t[i + 3] + 3, b = t[i + 1] + t[i + 2], c = t[i + 1] - t[i + 2], d = t[i] - t[i + 3] + 3;
		blocks[i][0] = (a + b) >> 3;
		blocks[i + 1][0] = (c + d) >> 3;
		blocks[i + 2][0] = (a - b) >> 3;
		blocks[i + 3][0] = (d - c) >> 3;
	}
	for (int i = 0; i < 16; i++)
		used |= (Found) (blocks[i][0] != 0) << 2 * i;
	vp8_says_firsts(blocks);
	return used;
}

/* Add changes to samples, and clear them. */
INLINE vec
change_block(vec samples, int16_t block[16])
{
	const vec more = wasm_v128_load(block), less = wasm_v128_load(block + 8), zero = wasm_i8x16_const_splat(0);
	wasm_v128_store(block, zero);
	wasm_v128_store(block + 8, zero);
	return wasm_u8x16_add_sat(wasm_u8x16_sub_sat(samples, less), more);
}

/* ---- Large predictions ---- */

/* Each sample is above + left - corner, or one of these, or a mean. The first one
 * goes to `above`. The others become a difference, which is in `more` if it's
 * positive, and in `less` if it's negative. Each vector is a block. */
typedef struct {
	vec above[4];                /* for a column of blocks */
	vec more[4], less[4];        /* for a row of them */
} Prediction;

INLINE void
predict_large(Prediction *p, int mode, vec above, vec left, vec corner, vec mean)
{
	static const uint8_t used[4][4] = {
		[MODE_DC] = { 0, 0, 0, 255 }, [MODE_TM] = { 255, 255, 255, 0 }, [MODE_V] = { 255, 0, 0, 0 }, [MODE_H] = { 0, 255, 0, 0 },
	};
	const uint8_t *const u = used[mode & 3];
	above = wasm_v128_or(wasm_v128_and(above, wasm_v128_load8_splat(u)), wasm_v128_and(mean, wasm_v128_load8_splat(u + 3)));
	left = wasm_v128_and(left, wasm_v128_load8_splat(u + 1));
	corner = wasm_v128_and(corner, wasm_v128_load8_splat(u + 2));
	const vec low = zip_low8(above, above), high = zip_high8(above, above);
	p->above[0] = zip_low16(low, low);
	p->above[1] = zip_high16(low, low);
	p->above[2] = zip_low16(high, high);
	p->above[3] = zip_high16(high, high);
	const vec more = wasm_u8x16_sub_sat(left, corner), less = wasm_u8x16_sub_sat(corner, left);
#define ROW(i) p->more[i] = wasm_i32x4_shuffle(more, more, i, i, i, i), p->less[i] = wasm_i32x4_shuffle(less, less, i, i, i, i)
	ROW(0);
	ROW(1);
	ROW(2);
	ROW(3);
#undef ROW
}

INLINE vec
predicted(const Prediction *p, int x, int y)
{
	return wasm_u8x16_sub_sat(wasm_u8x16_add_sat(p->above[x], p->more[y]), p->less[y]);
}

/* The sums of four samples next to each other, on both sides. Those outside of the
 * picture don't count. */
INLINE vec
sum_sides(vec above, vec left, int has_above, int has_left)
{
	const vec a = wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_and(above, wasm_i8x16_splat(-has_above)));
	const vec b = wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_and(left, wasm_i8x16_splat(-has_left)));
	return wasm_i32x4_dot_i16x8(wasm_i16x8_add(a, b), SPLAT16(1));
}

/* The mean for this sum, if there are 1 << shift samples on each side */
static int
mean_of(uint32_t sum, int sides, int shift)
{
	return sides ? (sum + (sides << shift >> 1)) >> (shift + sides - 1) : 128;
}

/* Draw the brightness with a single prediction. */
STEP void
draw_large(Blocks *to, Changes *c, int changed, int mode, const Border *above, const Border *left, const Corner *corner, int has_above, int has_left)
PROMISE(
	needs(object(to, sizeof(Blocks)) && object(c, sizeof(Changes)) && object(above, sizeof(Border)) && object(left, sizeof(Border)))
	needs(object(corner, sizeof(Corner)) && has_above >= 0 && has_above <= 1 && has_left >= 0 && has_left <= 1)
	writes(*to, *c)
	VP8_MEANS(
		needs(VP8_GETS_CHANGE(1, 17, VP8_IN_Y(c)))
		gives(VP8_IN_Y(c) == (changed ? 0 : before(VP8_IN_Y(c))) && VP8_FIRST_OF_Y(c) == (changed ? 0 : before(VP8_FIRST_OF_Y(c))))
		gives(VP8_IN_COLOR(c) == before(VP8_IN_COLOR(c)) && VP8_IN_SECOND(c) == before(VP8_IN_SECOND(c)))
	)
	VP8_SAMPLES_MEANS(
		needs(VP8_GETS_SIDES(above, left, corner) && VP8_GETS_EDGES(has_above, has_left))
		needs(VP8_GETS_MODE(mode == said_mode.brightness && changed == (said_mode.parts & 1)))
		writes(said_drawn, said_waits)
		gives(VP8_DRAWS(to, 0) && VP8_DRAWS_ONLY(0))
		gives(c->parts == before(c->parts))
	)
)
{
	const vec a = wasm_v128_load(above->y), b = wasm_v128_load(left->y);
	vec sum = sum_sides(a, b, has_above, has_left);
	sum = wasm_i32x4_add(sum, swap_halves(sum));
	const int mean = mean_of(wasm_u32x4_extract_lane(sum, 0) + wasm_u32x4_extract_lane(sum, 1), has_above + has_left, 4);
	Prediction p;
	predict_large(&p, mode, a, b, wasm_u8x16_splat(corner->y), wasm_u8x16_splat(mean));
	for (int i = 0; i < 16; i++) {
		const vec v = predicted(&p, i & 3, i >> 2);
		to->y[i] = changed ? change_block(v, c->y[i]) : v;
	}
	vp8_says_plane(to, 0);
}

/* Draw both colors. */
STEP void
draw_colors(Blocks *to, Changes *c, int changed, int mode, const Border *above, const Border *left, const Corner *corner, int has_above, int has_left)
PROMISE(
	needs(object(to, sizeof(Blocks)) && object(c, sizeof(Changes)) && object(above, sizeof(Border)) && object(left, sizeof(Border)))
	needs(object(corner, sizeof(Corner)) && has_above >= 0 && has_above <= 1 && has_left >= 0 && has_left <= 1)
	writes(*to, *c)
	VP8_MEANS(
		needs(VP8_GETS_CHANGE(17, BLOCKS, VP8_IN_COLOR(c)))
		gives(VP8_IN_COLOR(c) == (changed ? 0 : before(VP8_IN_COLOR(c))))
		gives(VP8_IN_Y(c) == before(VP8_IN_Y(c)) && VP8_FIRST_OF_Y(c) == before(VP8_FIRST_OF_Y(c)) && VP8_IN_SECOND(c) == before(VP8_IN_SECOND(c)))
	)
	VP8_SAMPLES_MEANS(
		needs(VP8_GETS_SIDES(above, left, corner) && VP8_GETS_EDGES(has_above, has_left))
		needs(VP8_GETS_MODE(mode == said_mode.color && changed == said_mode.parts >> 1))
		writes(said_drawn, said_waits)
		gives(VP8_DRAWS(to, 1) && VP8_DRAWS_ONLY(1))
		gives(c->parts == before(c->parts))
		gives(any_plane != 0 || VP8_WATCHED(to, VP8_IS_BEFORE))
	)
)
{
	const vec a = wasm_v128_load(above->color), b = wasm_v128_load(left->color);
	const vec half = sum_sides(a, b, has_above, has_left), sum = wasm_i32x4_add(half, wasm_i32x4_shuffle(half, half, 1, 0, 3, 2));
	const int sides = has_above + has_left;
	const vec u = wasm_u8x16_splat(mean_of(wasm_u32x4_extract_lane(sum, 0), sides, 3));
	const vec v = wasm_u8x16_splat(mean_of(wasm_u32x4_extract_lane(sum, 2), sides, 3));
	Prediction p;
	predict_large(&p, mode, a, b, low_halves(wasm_u8x16_splat(corner->u), wasm_u8x16_splat(corner->v)), low_halves(u, v));
	for (int i = 0; i < 8; i++) {
		/* Those of v are the last two columns and rows. */
		const int first = i >> 2 << 1;
		const vec block = predicted(&p, first + (i & 1), first + (i >> 1 & 1));
		to->color[i] = changed ? change_block(block, c->color[i]) : block;
	}
	vp8_says_plane(to, 1);
}

/* ---- Small predictions ---- */

/* As for EDGE in smooth.h: the proofs of the compiled code can only tell which samples each block looks
 * at if this is a function of its own. */
#ifndef SMALL_BLOCK
#define SMALL_BLOCK INLINE
#endif

SMALL_BLOCK vec
draw_block(vec edge, int number, int16_t change[16])
{
	const int mode = number & 15;
	vp8_says_draw(edge, mode, change);
	const vec samples = change_block(predict_small(edge, mode), change);
	vp8_says_sample(samples);
	return samples;
}

#define SMALL_MODES(modes) every(i, 16, (modes)[i] < 16)

/* Draw the brightness with a prediction for each block. right has the next four
 * samples of the row above. All rows of blocks use these. Meaning: values; no-tables */
STEP void
draw_small(Blocks *to, Changes *c, const uint8_t modes[16], const Border *above, const uint8_t right[4], const Border *left, const Corner *corner)
PROMISE(
	needs(object(to, sizeof(Blocks)) && object(c, sizeof(Changes)) && object(above, sizeof(Border)) && object(left, sizeof(Border)))
	needs(object(corner, sizeof(Corner)) && object(modes, 16) && object(right, 4))
	writes(*to, *c)
	VP8_MEANS(
		needs(VP8_GETS_CHANGE(1, 17, VP8_IN_Y(c)))
		gives(VP8_IN_Y(c) == 0 && VP8_FIRST_OF_Y(c) == 0 && VP8_IN_COLOR(c) == before(VP8_IN_COLOR(c)) && VP8_IN_SECOND(c) == before(VP8_IN_SECOND(c)))
		writes(VP8_SAID_SMALL)
		gives(!VP8_IN(1, 17) || (said_small.calls == 1 && said_small.mode == (modes[VP8_SMALL_BLOCK] & 15) && said_small.change == before(VP8_IN_Y(c))))
		gives(!VP8_IN(1, 17) || (said_small.sample == VP8_LANE_AT(to->y[VP8_SMALL_BLOCK], any_place) && said_small.edge == VP8_SMALL_EDGE(to, above, right, left, corner)))
	)
	VP8_SAMPLES_MEANS(
		needs(VP8_GETS_SIDES(above, left, corner) && VP8_GETS_RIGHT(right))
		needs(VP8_GETS_MODE(said_mode.brightness == VP8_SMALL && modes[VP8_K] == said_mode.small))
		writes(said_drawn, said_waits)
		gives(VP8_DRAWS(to, 0) && VP8_DRAWS_ONLY(0))
		gives(c->parts == before(c->parts))
	)
)
{
	vp8_says_undrawn();
	const vec behind = wasm_v128_load32_zero(right), side = wasm_v128_load(left->y);
	const vec last = pick8(side, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
	vec top = wasm_v128_load(above->y);
	/* The next five samples on the left, from the corner on */
	vec next = wasm_i8x16_shuffle(wasm_u8x16_splat(corner->y), side, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
	for (int y = 0; y < 4; y++) {
		vec *const r = to->y + 4 * y;
		const uint8_t *const m = modes + 4 * y;
		const vec up = pick8(next, 4, 3, 2, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
		r[0] = draw_block(EDGE_0(up, top), m[0], c->y[4 * y + 0]);
		vp8_says_drew(4 * y + 1);
		r[1] = draw_block(EDGE_1(r[0], top), m[1], c->y[4 * y + 1]);
		vp8_says_drew(4 * y + 2);
		r[2] = draw_block(EDGE_2(r[1], top), m[2], c->y[4 * y + 2]);
		vp8_says_drew(4 * y + 3);
		r[3] = draw_block(EDGE_3(r[2], top, behind), m[3], c->y[4 * y + 3]);
		vp8_says_drew(4 * y + 4);
		top = bottom_row(r);
		next = wasm_i8x16_shuffle(next, last, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19);
	}
	vp8_says_plane(to, 0);
}

/* ---- The next macroblocks ---- */

/* The last column of blocks below each other */
INLINE vec
last_column(vec a, vec b, vec c, vec d)
{
	return high_halves(zip_high32(a, b), zip_high32(c, d));
}

/* Keep the last rows and columns for the macroblocks below and on the right.
 * Meaning: values */
INLINE void
keep_sides(const Blocks *b, Border *above, Border *left, Corner *corner)
PROMISE(
	needs(object(b, sizeof(Blocks)) && object(above, sizeof(Border)) && object(left, sizeof(Border)) && object(corner, sizeof(Corner)))
	writes(*above, *left, *corner)
	VP8_SAMPLES_MEANS(gives(VP8_KEEPS_SIDES(b, above, left, corner)))
)
{
	const vec *const y = b->y, *const c = b->color;
	*corner = (Corner) { above->y[15], above->color[7], above->color[15] };
	wasm_v128_store(above->y, bottom_row(y + 12));
	wasm_v128_store(above->color, bottom_row((const vec[]) { c[2], c[3], c[6], c[7] }));
	wasm_v128_store(left->y, last_column(y[3], y[7], y[11], y[15]));
	wasm_v128_store(left->color, last_column(c[1], c[3], c[5], c[7]));
}

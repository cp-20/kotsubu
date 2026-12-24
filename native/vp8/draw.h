/* Draws a macroblock: predictions from the samples around it (RFC 6386, 12), and
 * what its levels add to them (14). */
#pragma once
#include <stdint.h>
#include "inverse.h"
#include "predict.h"

/* The samples of a macroblock in blocks of 4x4, each of them in column order */
typedef struct {
	vec y[16], color[8];         /* four of u, then four of v */
} Blocks;

/* What is added to these blocks: their levels at first, and then changes of the
 * samples. All are zero again when the macroblock was drawn. */
typedef struct {
	int16_t y[16][16], color[8][16];
} Changes;

/* The samples next to a macroblock on one side: brightness, and eight of each
 * color */
typedef struct {
	uint8_t y[16], color[16];
} Side;

/* The samples between both sides */
typedef struct {
	uint8_t y, u, v;
} Corner;

/* ---- Changes ---- */

/* Turn the levels of a block into changes. */
INLINE void
transform_block(int16_t b[16])
{
	vec v[2];
	differences(wasm_v128_load(b), wasm_v128_load(b + 8), v);
	wasm_v128_store(b, v[0]);
	wasm_v128_store(b + 8, v[1]);
}

/* The same if only the first one isn't zero */
INLINE void
spread_first(int16_t b[16])
{
	const vec v = wasm_i16x8_splat((b[0] + 4) >> 3);
	wasm_v128_store(b, v);
	wasm_v128_store(b + 8, v);
}

/* The same for all blocks. There is a bit for each one, which is set in `many` if
 * it has more than its first level, and in `one` if it only has that. */
STEP void
transform_blocks(int16_t (*blocks)[16], unsigned many, unsigned one)
{
	for (; many; many &= many - 1)
		transform_block(blocks[__builtin_ctz(many)]);
	for (; one; one &= one - 1)
		spread_first(blocks[__builtin_ctz(one)]);
}

/* The inverse of the transform for the first level of each block (14.3) */
static void
second_transform(const int16_t in[16], int16_t (*blocks)[16])
{
	int t[16];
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
}

/* Add changes to samples, and clear them. */
INLINE vec
change_block(vec samples, int16_t block[16])
{
	const vec a = wasm_v128_load(block), b = wasm_v128_load(block + 8), zero = wasm_i8x16_const_splat(0);
	wasm_v128_store(block, zero);
	wasm_v128_store(block + 8, zero);
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(samples), a),
		wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(samples), b));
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
mean_of(int sum, int sides, int shift)
{
	return sides ? (sum + (sides << shift >> 1)) >> (shift + sides - 1) : 128;
}

/* Draw the brightness with a single prediction. */
STEP void
draw_large(Blocks *to, Changes *c, int changed, int mode, const Side *above, const Side *left, const Corner *corner, int has_above, int has_left)
{
	const vec a = wasm_v128_load(above->y), b = wasm_v128_load(left->y);
	vec sum = sum_sides(a, b, has_above, has_left);
	sum = wasm_i32x4_add(sum, swap_halves(sum));
	const int mean = mean_of(wasm_i32x4_extract_lane(sum, 0) + wasm_i32x4_extract_lane(sum, 1), has_above + has_left, 4);
	Prediction p;
	predict_large(&p, mode, a, b, wasm_u8x16_splat(corner->y), wasm_u8x16_splat(mean));
	for (int i = 0; i < 16; i++) {
		const vec v = predicted(&p, i & 3, i >> 2);
		to->y[i] = changed ? change_block(v, c->y[i]) : v;
	}
}

/* Draw both colors. */
STEP void
draw_colors(Blocks *to, Changes *c, int changed, int mode, const Side *above, const Side *left, const Corner *corner, int has_above, int has_left)
{
	const vec a = wasm_v128_load(above->color), b = wasm_v128_load(left->color);
	const vec half = sum_sides(a, b, has_above, has_left), sum = wasm_i32x4_add(half, wasm_i32x4_shuffle(half, half, 1, 0, 3, 2));
	const int sides = has_above + has_left;
	const vec u = wasm_u8x16_splat(mean_of(wasm_i32x4_extract_lane(sum, 0), sides, 3));
	const vec v = wasm_u8x16_splat(mean_of(wasm_i32x4_extract_lane(sum, 2), sides, 3));
	Prediction p;
	predict_large(&p, mode, a, b, low_halves(wasm_u8x16_splat(corner->u), wasm_u8x16_splat(corner->v)), low_halves(u, v));
	for (int i = 0; i < 8; i++) {
		/* Those of v are the last two columns and rows. */
		const int first = i >> 2 << 1;
		const vec block = predicted(&p, first + (i & 1), first + (i >> 1 & 1));
		to->color[i] = changed ? change_block(block, c->color[i]) : block;
	}
}

/* ---- Small predictions ---- */

INLINE vec
draw_block(vec edge, int mode, int16_t change[16])
{
	const vec p = mode == MODE_DC ? predict_dc(edge) : mode == MODE_TM ? predict_tm(edge) : predict_mode(edge, mode);
	return change_block(p, change);
}

/* Draw the brightness with a prediction for each block. right has the next four
 * samples of the row above. All rows of blocks use these. */
STEP void
draw_small(Blocks *to, Changes *c, const uint8_t modes[16], const Side *above, const uint8_t right[4], const Side *left, const Corner *corner)
{
	const vec behind = wasm_v128_load32_zero(right), side = wasm_v128_load(left->y);
	const vec last = pick8(side, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
	vec top = wasm_v128_load(above->y);
	/* The next five samples on the left, from the corner on */
	vec next = wasm_i8x16_shuffle(wasm_u8x16_splat(corner->y), side, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
	for (int y = 0; y < 4; y++) {
		vec *const r = to->y + 4 * y;
		int16_t (*const change)[16] = c->y + 4 * y;
		const uint8_t *const m = modes + 4 * y;
		const vec up = pick8(next, 4, 3, 2, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
		r[0] = draw_block(EDGE_0(up, top), m[0], change[0]);
		r[1] = draw_block(EDGE_1(r[0], top), m[1], change[1]);
		r[2] = draw_block(EDGE_2(r[1], top), m[2], change[2]);
		r[3] = draw_block(EDGE_3(r[2], top, behind), m[3], change[3]);
		top = bottom_row(r);
		next = wasm_i8x16_shuffle(next, last, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19);
	}
}

/* ---- The next macroblocks ---- */

/* The last column of blocks below each other */
INLINE vec
last_column(vec a, vec b, vec c, vec d)
{
	return high_halves(zip_high32(a, b), zip_high32(c, d));
}

/* Keep the last rows and columns for the macroblocks below and on the right. */
INLINE void
keep_sides(const Blocks *b, Side *above, Side *left, Corner *corner)
{
	const vec *const y = b->y, *const c = b->color;
	*corner = (Corner) { above->y[15], above->color[7], above->color[15] };
	wasm_v128_store(above->y, bottom_row(y + 12));
	wasm_v128_store(above->color, bottom_row((const vec[]) { c[2], c[3], c[6], c[7] }));
	wasm_v128_store(left->y, last_column(y[3], y[7], y[11], y[15]));
	wasm_v128_store(left->color, last_column(c[1], c[3], c[5], c[7]));
}

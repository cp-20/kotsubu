/* What predictions leave of a block, as waves. A prediction which is the same along one direction only changes the first row
 * or column of them. */
#pragma once
#include "encoder-angles.h"
#include "encoder-choices.h"
#include "encoder-pixels.h"
#include "encoder-quantizer.h"
#include "encoder-smooth.h"

#define WITHOUT_FIRST wasm_i16x8_const(0, -1, -1, -1, -1, -1, -1, -1)

/* Numbers 0 of 8 vectors with this distance */
INLINE vec
first_lanes(const vec *t, int step)
{
	const vec a = zip_low16(t[0], t[4 * step]), b = zip_low16(t[2 * step], t[6 * step]);
	const vec c = zip_low16(t[step], t[5 * step]), d = zip_low16(t[3 * step], t[7 * step]);
	return zip_low16(zip_low16(a, b), zip_low16(c, d));
}

/* The waves of a block with n rows or columns which are all the same, up to 16
 * of them. The others are zero. */
INLINE void
edge_waves(const vec *x, int n, vec *out)
{
	const vec half = SPLAT32(512);
	vec ends[2][2];              /* sums and differences of both ends */
	const vec last = x[n == 32];
	const vec a = wasm_u16x8_extend_low_u8x16(x[0]);
	const vec b = n == 8 ? pick8(last, 7, -1, 6, -1, 5, -1, 4, -1, 3, -1, 2, -1, 1, -1, 0, -1) :
		pick8(last, 15, -1, 14, -1, 13, -1, 12, -1, 11, -1, 10, -1, 9, -1, 8, -1);
	ends[0][0] = wasm_i16x8_add(a, b);
	ends[1][0] = wasm_i16x8_sub(a, b);
	if (n == 32) {
		const vec c = wasm_u16x8_extend_high_u8x16(x[0]);
		const vec d = pick8(last, 7, -1, 6, -1, 5, -1, 4, -1, 3, -1, 2, -1, 1, -1, 0, -1);
		ends[0][1] = wasm_i16x8_add(c, d);
		ends[1][1] = wasm_i16x8_sub(c, d);
	}
	const int groups = n == 8 ? 1 : 2, pairs = n / 4;
	const int16_t *const factors = n == 8 ? edge_waves8 : n == 16 ? edge_waves16 : edge_waves32;
	vec sums[2][2];
	for (int odd = 0; odd < 2; odd++) {
		for (int g = 0; g < groups; g++) {
			vec sum = half;
			for (int k = 0; k < pairs; k++)
				sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(wasm_v128_load32_splat((const uint32_t *) ends[odd] + k),
					wasm_v128_load(factors + 8 * (groups * (pairs * odd + k) + g))));
			sums[odd][g] = wasm_i32x4_shr(sum, 10);
		}
	}
	if (n == 8) {
		const vec both = wasm_i16x8_narrow_i32x4(sums[0][0], sums[1][0]);
		out[0] = zip_low16(both, swap_halves(both));
	}
	else {
		const vec even = wasm_i16x8_narrow_i32x4(sums[0][0], sums[0][1]), odd = wasm_i16x8_narrow_i32x4(sums[1][0], sums[1][1]);
		out[0] = zip_low16(even, odd);
		out[1] = zip_high16(even, odd);
	}
}

/* The mode that costs least, by the costs of the first row and column of waves: with what remains after each prediction
 * (above and left), and without a direction. The flat one also has the first wave of `row`, which costs `first`.
 * `change` is what the waves cost more or less then than all but the first one of the source. */
INLINE enum Mode
cheapest_mode(int above, int left, int row, int column, int first, int *change)
{
	const int flat = row + column, from_above = above + column + COST_OF_DIRECTION;
	const int from_left = left + row - first + COST_OF_DIRECTION;
	const int better = from_above < from_left ? from_above : from_left;
	*change = (flat <= better ? flat : better) - (flat - first);
	return flat <= better ? FLAT : from_above < from_left ? FROM_ABOVE : FROM_LEFT;
}

/* A block with the best of these modes */
typedef struct {
	enum Mode mode;
	int flat;                    /* the value of a flat prediction */
	int change;                  /* of the costs, see above */
	vec first, above[2], left[2]; /* the waves of all three */
} Straight;

INLINE void
find_straight(Straight *m, const Edges *e, const vec *source, int log, const vec *factors, int has_above, int has_left)
{
	const int n = 1 << log, wide = n < 16 ? 1 : 2;
	vec rows[2];
	m->flat = flat_value(e, n, has_above, has_left);
	m->first = wasm_i16x8_replace_lane(wasm_i16x8_const_splat(0), 0, m->flat * (log == 5 ? 128 : 8 * n));
	edge_waves(e->above, n, m->above);
	edge_waves(e->left, n, m->left);
	for (int k = 0; k < wide; k++)
		rows[k] = first_lanes(source + 8 * wide * k, wide);
	rows[0] = wasm_i16x8_sub(rows[0], m->first);
	const vec top = wasm_v128_and(source[0], WITHOUT_FIRST), above0 = wasm_i16x8_sub(wasm_i16x8_add(rows[0], m->first), m->above[0]);
	if (wide == 1) {
		const vec one = SPLAT16(1), known = costs_of(rows[0], top, factors);
		const vec x = wasm_i32x4_dot_i16x8(pairs_of(costs_of(above0, wasm_i16x8_sub(source[0], m->left[0]), factors)), one);
		const vec y = wasm_i32x4_dot_i16x8(pairs_of(known), one);
		const vec sums = wasm_i32x4_add(wasm_i32x4_shuffle(x, y, 0, 2, 4, 6), wasm_i32x4_shuffle(x, y, 1, 3, 5, 7));
		m->mode = cheapest_mode(wasm_i32x4_extract_lane(sums, 0), wasm_i32x4_extract_lane(sums, 1),
			wasm_i32x4_extract_lane(sums, 2), wasm_i32x4_extract_lane(sums, 3), wasm_u8x16_extract_lane(known, 0), &m->change);
	}
	else {
		const vec known = costs_of(rows[0], rows[1], factors);
		m->mode = cheapest_mode(sum16(pairs_of(costs_of(above0, wasm_i16x8_sub(rows[1], m->above[1]), factors))),
			sum16(pairs_of(costs_of(wasm_i16x8_sub(source[0], m->left[0]), wasm_i16x8_sub(source[1], m->left[1]), factors))),
			sum16(pairs_of(known)), sum16(pairs_of(costs_of(top, source[1], factors))), wasm_u8x16_extract_lane(known, 0), &m->change);
	}
}

INLINE void
forward(const uint8_t *at, vec *waves, int log)
{
	if (log == 2) {
		vec both[4];
		forward4(at, both);
		waves[0] = both[0], waves[1] = both[1];
	}
	else if (log == 3)
		forward8(at, waves);
	else if (log == 4)
		forward16(at, waves);
	else
		forward32(at, waves);
}

/* For four times 4 pixels: number i of 4 waves of each one in half i & 1 of
 * vector i / 2 */
INLINE void
small_edge_waves(vec x, vec *out)
{
	const vec a = pick8(x, 0, -1, 1, -1, 4, -1, 5, -1, 8, -1, 9, -1, 12, -1, 13, -1);
	const vec b = pick8(x, 3, -1, 2, -1, 7, -1, 6, -1, 11, -1, 10, -1, 15, -1, 14, -1);
	const vec sum = wasm_i16x8_add(a, b), difference = wasm_i16x8_sub(a, b), half = SPLAT32(512);
#define WAVE(ends, p, q) wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(ends, PAIR16(p, q)), half), 10)
	out[0] = wasm_i16x8_narrow_i32x4(WAVE(sum, 8192, 8192), WAVE(difference, 10703, 4433));
	out[1] = wasm_i16x8_narrow_i32x4(WAVE(sum, 8192, -8192), WAVE(difference, 4433, -10703));
#undef WAVE
}

/* The mode of a split block. Its transforms are predicted from each other, here
 * from the source. */
INLINE enum Mode
mode_of_split(const Edges *e, const uint8_t *at, const vec *t, const vec factor[2], int *change)
{
	const vec above = low_halves(e->above[0], wasm_v128_load64_zero(at + 3 * PITCH));
	vec left = low_halves(e->left[0], column_of(at + 3, 8));
	left = wasm_i32x4_shuffle(left, left, 0, 2, 1, 3);
	vec a[2], l[2], row[2], column[2];
	small_edge_waves(above, a);
	small_edge_waves(left, l);
	const vec b = zip_low16(t[0], t[4]), c = zip_low16(t[2], t[6]), d = zip_low16(b, c);
	column[0] = d;
	column[1] = zip_high16(b, c);
	row[0] = low_halves(d, zip_low16(zip_high16(t[0], t[4]), zip_high16(t[2], t[6])));
	row[1] = low_halves(zip_low16(zip_low16(t[1], t[5]), zip_low16(t[3], t[7])),
		zip_low16(zip_high16(t[1], t[5]), zip_high16(t[3], t[7])));
	const vec firsts = wasm_i64x2_const(-1, 0);
	const vec flat = wasm_v128_and(wasm_i16x8_shr(wasm_i16x8_add(a[0], l[0]), 1), firsts);
	const vec known = pairs_of(costs_of(wasm_i16x8_sub(row[0], flat), row[1], factor));
	const uint32_t first = wasm_u32x4_extract_lane(known, 0);
	return cheapest_mode(
		sum16(pairs_of(costs_of(wasm_i16x8_sub(row[0], a[0]), wasm_i16x8_sub(row[1], a[1]), factor))),
		sum16(pairs_of(costs_of(wasm_i16x8_sub(column[0], l[0]), wasm_i16x8_sub(column[1], l[1]), factor))),
		sum16(known), sum16(pairs_of(costs_of(wasm_v128_andnot(column[0], firsts), column[1], factor))),
		(first & 0xffff) + (first >> 16), change);
}


/* The coding of a block up to its levels: choose modes, predict, quantize, and
 * leave the pixels that decoders get */
#pragma once
#include "encoder-careful.h"
#include "encoder-palette.h"
#include "encoder-plan.h"

typedef struct {
	uint8_t pixels[PLANES][PLANE_BYTES] __attribute__((aligned(16)));
	const Quantizer (*quantizers)[SIZES]; /* for the brightness and the colors */
	Plan plan;
	int halved;                  /* one color for 2 x 2 pixels */
	/* The brightness of the current block after coding it, as waves */
	vec seen[32];
	int16_t levels[PLANES][256] __attribute__((aligned(16)));
	Palette palettes[2];         /* of the brightness and the colors of the current block */
} Scene;

INLINE void
find_planes(Scene *s, int x, int y, uint8_t *at[PLANES])
{
	at[LUMA] = s->pixels[LUMA] + CORNER + y * PITCH + x;
	x >>= s->halved, y >>= s->halved;
	for (int k = BLUE; k < PLANES; k++)
		at[k] = s->pixels[k] + CORNER + y * PITCH + x;
}

typedef struct {
	int log;                     /* log2 of the side */
	int split;                   /* into transforms of 4 x 4 pixels: only the brightness (1) or everything (2) */
	int has_above, has_left;     /* pixels in the picture */
	int mode, color_mode;
	int factors[2];              /* of the brightness, for both colors */
	int ends[PLANES][4];         /* for each transform, one more than the number of the last wave, or 0 */
	const Palette *palettes[2];  /* for flat modes, or NULL */
} Block;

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

/* The four modes of which one costs least, by the costs of the first row and
 * column of waves: with what remains after each prediction (above and left),
 * and without a direction. The flat one also has the first wave of `row`. */
INLINE enum Mode
cheapest_mode(int above, int left, int row, int column, int first)
{
	const int flat = row + column, from_above = above + column + COST_OF_DIRECTION;
	const int from_left = left + row - first + COST_OF_DIRECTION;
	const enum Mode better = from_above < from_left ? FROM_ABOVE : FROM_LEFT;
	return flat <= (from_above < from_left ? from_above : from_left) ? FLAT : better;
}

/* Levels that would need more than 16 bits in a decoder get smaller. */
STEP int
code_carefully(const Quantizer *q, const int16_t *order, int log, int16_t *levels, vec *values, int end, uint8_t *at)
{
	const int side = log < 4 ? 1 << log : 16;
	while (end && !careful_inverse((const int16_t *) values, log, at, PITCH)) {
		end = 0;
		for (int i = 0; i < side * side; i++) {
			levels[i] = levels[i] * 3 / 4;
			if (levels[i] && order[i] > end)
				end = order[i];
		}
		for (int i = 0; i < side * side / 8; i++)
			values[i] = values_of(wasm_v128_load(levels + 8 * i), q->step[i], q->halved);
	}
	return end;
}

INLINE const int16_t *
order_of(int log)
{
	return log == 2 ? order4 : log == 3 ? order8 : log == 4 ? order16 : order32;
}

/* Quantize the waves of a difference, and add what is left of them to the
 * prediction. Returns the end of the levels. */
INLINE int
code_waves(const Quantizer *q, const vec *waves, int log, int16_t *levels, vec *values, uint8_t *at)
{
	const int end = log == 2 ? quantize4(waves, q, levels, values) : log == 3 ? quantize8(waves, q, levels, values) :
		log == 4 ? quantize16(waves, q, levels, values) : quantize32(waves, q, levels, values);
	if (__builtin_expect(end < 0, 0))
		return code_carefully(q, order_of(log), log, levels, values, -end, at);
	if (end == 1)
		inverse_flat(wasm_i16x8_extract_lane(values[0], 0), at, log);
	else if (end)
		inverse(values, at, log, end);
	return end;
}

/* The brightness of a block with one transform. `source` are its waves. */
INLINE void
code_whole(Scene *s, Block *b, uint8_t *at, const vec *source, int log)
{
	const int n = 1 << log, side = n < 16 ? n : 16, wide = side / 8, count = side * wide;
	const Quantizer *const q = &s->quantizers[0][log - 2];
	Edges e;
	load_edges(&e, at, n, b->has_above, b->has_left);
	const int flat = flat_value(&e, n, b->has_above, b->has_left);
	const vec first = wasm_i16x8_replace_lane(wasm_i16x8_const_splat(0), 0, flat * (log == 5 ? 128 : 8 * n));
	vec above[2], left[2], rows[2], waves[32], values[32];
	edge_waves(e.above, n, above);
	edge_waves(e.left, n, left);
	for (int k = 0; k < wide; k++)
		rows[k] = first_lanes(source + 8 * wide * k, wide);
	rows[0] = wasm_i16x8_sub(rows[0], first);

	enum Mode mode;
	const vec top = wasm_v128_and(source[0], WITHOUT_FIRST), above0 = wasm_i16x8_sub(wasm_i16x8_add(rows[0], first), above[0]);
	if (wide == 1) {
		const vec one = SPLAT16(1), known = costs_of(rows[0], top, q->cost);
		const vec x = wasm_i32x4_dot_i16x8(pairs_of(costs_of(above0, wasm_i16x8_sub(source[0], left[0]), q->cost)), one);
		const vec y = wasm_i32x4_dot_i16x8(pairs_of(known), one);
		const vec sums = wasm_i32x4_add(wasm_i32x4_shuffle(x, y, 0, 2, 4, 6), wasm_i32x4_shuffle(x, y, 1, 3, 5, 7));
		mode = cheapest_mode(wasm_i32x4_extract_lane(sums, 0), wasm_i32x4_extract_lane(sums, 1),
			wasm_i32x4_extract_lane(sums, 2), wasm_i32x4_extract_lane(sums, 3), wasm_u8x16_extract_lane(known, 0));
	}
	else {
		const vec known = costs_of(rows[0], rows[1], q->cost);
		mode = cheapest_mode(sum16(pairs_of(costs_of(above0, wasm_i16x8_sub(rows[1], above[1]), q->cost))),
			sum16(pairs_of(costs_of(wasm_i16x8_sub(source[0], left[0]), wasm_i16x8_sub(source[1], left[1]), q->cost))),
			sum16(pairs_of(known)), sum16(pairs_of(costs_of(top, source[1], q->cost))), wasm_u8x16_extract_lane(known, 0));
	}
	b->mode = mode;

	/* The waves of the difference: other ones are only in the first row or
	 * column. */
	for (int i = 0; i < count; i++)
		waves[i] = source[i];
	if (mode == FROM_LEFT) {
		for (int k = 0; k < wide; k++)
			waves[k] = wasm_i16x8_sub(waves[k], left[k]);
	}
	else if (mode == FROM_ABOVE) {
#define FIRST_LANE(k, i) wasm_i16x8_sub(waves[(8 * k + i) * wide], \
	wasm_v128_and(wasm_i8x16_shuffle(above[k], above[k], 2 * i, 2 * i + 1, 2 * i + 2 & 15, 2 * i + 3 & 15, 2 * i + 4 & 15, \
		2 * i + 5 & 15, 2 * i + 6 & 15, 2 * i + 7 & 15, 2 * i + 8 & 15, 2 * i + 9 & 15, 2 * i + 10 & 15, 2 * i + 11 & 15, \
		2 * i + 12 & 15, 2 * i + 13 & 15, 2 * i + 14 & 15, 2 * i + 15 & 15), SPLAT_FIRST))
#define SPLAT_FIRST KEPT16(-1, 0, 0, 0, 0, 0, 0, 0)
#define EIGHT(k) \
		waves[(8 * k + 0) * wide] = FIRST_LANE(k, 0), waves[(8 * k + 1) * wide] = FIRST_LANE(k, 1), \
		waves[(8 * k + 2) * wide] = FIRST_LANE(k, 2), waves[(8 * k + 3) * wide] = FIRST_LANE(k, 3), \
		waves[(8 * k + 4) * wide] = FIRST_LANE(k, 4), waves[(8 * k + 5) * wide] = FIRST_LANE(k, 5), \
		waves[(8 * k + 6) * wide] = FIRST_LANE(k, 6), waves[(8 * k + 7) * wide] = FIRST_LANE(k, 7)
		EIGHT(0);
		if (wide == 2)
			EIGHT(1);
#undef EIGHT
#undef SPLAT_FIRST
#undef FIRST_LANE
	}
	else
		waves[0] = wasm_i16x8_sub(waves[0], first);

	fill_mode(at, n, &e, mode, flat);
	b->ends[LUMA][0] = code_waves(q, waves, log, s->levels[LUMA], values, at);
	if (b->ends[LUMA][0]) {
		for (int i = 0; i < count; i++)
			s->seen[i] = wasm_i16x8_add(values[i], wasm_i16x8_sub(source[i], waves[i]));
	}
	else {
		for (int i = 0; i < count; i++)
			s->seen[i] = wasm_i16x8_sub(source[i], waves[i]);
	}
}

STEP void
code_whole8(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 3);
}

STEP void
code_whole16(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 4);
}

STEP void
code_whole32(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 5);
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
mode_of_split(const Edges *e, const uint8_t *at, const vec *t, const vec factor[2])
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
		(first & 0xffff) + (first >> 16));
}

/* 4 waves from 4 pixels, as 32-bit numbers */
INLINE vec
four_waves(vec x)
{
	x = wasm_u16x8_extend_low_u8x16(x);
	const vec sum = wasm_i32x4_add(
		wasm_i32x4_dot_i16x8(wasm_i32x4_shuffle(x, x, 0, 0, 0, 0), KEPT16(8192, 8192, 10703, 4433, 8192, -8192, 4433, -10703)),
		wasm_i32x4_dot_i16x8(wasm_i32x4_shuffle(x, x, 1, 1, 1, 1), KEPT16(8192, 8192, -4433, -10703, -8192, 8192, 10703, -4433)));
	return wasm_i32x4_shr(wasm_i32x4_add(sum, SPLAT32(512)), 10);
}

/* The brightness of 8 x 8 pixels with four transforms */
STEP void
code_split(Scene *s, Block *b, uint8_t *corner, const vec *source)
{
	const Quantizer *const q = &s->quantizers[0][0];
	const vec zero = wasm_i16x8_const_splat(0);
	Edges e;
	load_edges(&e, corner, 8, b->has_above, b->has_left);
	const enum Mode mode = mode_of_split(&e, corner, source, q->cost + 2);
	b->mode = mode;
#pragma clang loop unroll(disable)
	for (int i = 0; i < 4; i++) {
		uint8_t *const at = corner + (i & 1) * 4 + (i >> 1) * 4 * PITCH;
		const int has_above = i > 1 || b->has_above, has_left = (i & 1) || b->has_left;
		load_edges(&e, at, 4, has_above, has_left);
		const int flat = mode == FLAT ? flat_value(&e, 4, has_above, has_left) : 0;
		vec waves[2] = { source[2 * i], source[2 * i + 1] }, values[2];
		if (mode == FROM_ABOVE) {
			const vec x = wasm_v128_and(four_waves(e.above[0]), wasm_i32x4_const_splat(0xffff));
			waves[0] = wasm_i16x8_sub(waves[0], zip_low32(x, zero));
			waves[1] = wasm_i16x8_sub(waves[1], zip_high32(x, zero));
		}
		else if (mode == FROM_LEFT)
			waves[0] = wasm_i16x8_sub(waves[0], wasm_i16x8_narrow_i32x4(four_waves(e.left[0]), zero));
		else
			waves[0] = wasm_i16x8_sub(waves[0], wasm_i16x8_replace_lane(zero, 0, 32 * flat));
		fill_mode(at, 4, &e, mode, flat);
		b->ends[LUMA][i] = code_waves(q, waves, 2, s->levels[LUMA] + 16 * i, values, at);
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

INLINE int
nearest_factor(float x)
{
	const int i = (int) __builtin_rintf(x);
	return i < -16 ? -16 : i > 16 ? 16 : i;
}

/* Colors that follow the brightness: whether they cost less than `cost`. Then
 * the factors are in the block, the predictions at `at`, and the waves of the
 * differences in `others`. */
STEP int
follow_luma(Scene *s, Block *b, uint8_t *const at[PLANES], const vec waves[2][32], vec others[2][32], const int flat[2], int cost)
{
	const int log = b->log - s->halved, n = 1 << log, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	const vec zero = wasm_i16x8_const_splat(0), *const factors = s->quantizers[1][log - 2].cost;
	vec *const seen = s->seen;
	if (s->halved) {
		uint8_t means[16 * PITCH];
		for (int y = n - 1; y >= 0; y--) {
			const uint8_t *const p = at[LUMA] + 2 * y * PITCH;
			for (int x = 0; x < n; x += 8) {
				const vec sum = wasm_i16x8_add(wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + 2 * x)), wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + 2 * x + PITCH)));
				const vec mean = wasm_u16x8_shr(wasm_i16x8_add(sum, SPLAT16(2)), 2);
				store_low(means + y * PITCH + x, wasm_u8x16_narrow_i16x8(mean, mean));
			}
		}
		forward(means, seen, log);
	}
	else if (b->split)
		forward8(at[LUMA], seen);
	seen[0] = wasm_v128_and(seen[0], WITHOUT_FIRST);
	/* The factors with the least squared error */
	vec square = zero, sums[2] = { zero, zero };
	for (int i = 0; i < count; i += 8) {
		for (int j = i; j < i + (count < 8 ? count : 8); j++) {
			square = wasm_i32x4_add(square, wasm_i32x4_dot_i16x8(seen[j], seen[j]));
			sums[0] = wasm_i32x4_add(sums[0], wasm_i32x4_dot_i16x8(seen[j], waves[0][j]));
			sums[1] = wasm_i32x4_add(sums[1], wasm_i32x4_dot_i16x8(seen[j], waves[1][j]));
		}
	}
	const float scale = 8.0f / (float) (total(square) + 1);
	b->factors[0] = nearest_factor(scale * (float) total(sums[0]));
	b->factors[1] = nearest_factor(scale * (float) total(sums[1]));
	if (!b->factors[0] && !b->factors[1])
		return 0;
	int other = COST_OF_FACTORS;
	for (int k = 0; k < 2; k++) {
		const vec factor = wasm_i16x8_splat(at_most(b->factors[k] * 2048, 32767));
		for (int i = 0; i < count; i += 8) {
			for (int j = i; j < i + (count < 8 ? count : 8); j++) {
				const vec half = times(seen[j], factor);
				others[k][j] = wasm_i16x8_sub_sat(waves[k][j], wasm_i16x8_add_sat(half, half));
			}
		}
		other += cost_of(others[k], count, factors);
	}
	return other < cost && (s->halved ? fill_from_more_luma : fill_from_luma)(at, n, flat, b->factors);
}

/* Both colors of a block, after its brightness */
STEP void
code_colors(Scene *s, Block *b, uint8_t *const at[PLANES])
{
	const int log = b->log - s->halved, n = 1 << log, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	const Quantizer *const q = &s->quantizers[1][log - 2];
	int flat[2], cost = 0;
	vec waves[2][32], others[2][32];
	for (int k = 0; k < 2; k++) {
		flat[k] = flat_color(at[BLUE + k], n, b->has_above, b->has_left);
		forward(at[BLUE + k], waves[k], log);
		cost += cost_of(waves[k], count, q->cost);
		waves[k][0] = wasm_i16x8_sub(waves[k][0], wasm_i16x8_replace_lane(wasm_i16x8_const_splat(0), 0, flat[k] << (log == 5 ? 7 : 3 + log)));
	}
	Palette *const palette = &s->palettes[1];
	if (log == 3 && !s->halved && cost > COST_OF_PALETTE) {
		find_pairs(palette, at[BLUE], at[RED]);
		if (palette->count > 1 && palette->cost < cost) {
			b->palettes[1] = palette;
			cost = palette->cost;
		}
	}
	const int follow = cost > COST_OF_FACTORS && follow_luma(s, b, at, waves, others, flat, cost);
	b->color_mode = follow ? FROM_LUMA : FLAT;
	if (follow)
		b->palettes[1] = NULL;
	if (b->palettes[1])
		return;
	for (int k = 0; k < 2; k++) {
		vec values[32];
		if (!follow)
			fill_flat(at[BLUE + k], n, flat[k]);
		b->ends[BLUE + k][0] = code_waves(q, follow ? others[k] : waves[k], log, s->levels[BLUE + k], values, at[BLUE + k]);
	}
}

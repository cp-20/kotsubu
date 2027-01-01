/* Transforms of all shapes, from pixels to symbols, for the smallest files
 *
 * A shape is the logarithms of both sides, `lw` and `lh`, from 2 to 5, and one side is at most 4 times as long as the other. Waves are stored one
 * column after the other, each with 8 or 16 numbers. Of a side with 32 pixels, only the first 16 waves are ever used. */
#pragma once
#include "encoder-guesses.h"
#include "encoder-levels.h"
#include "encoder-palette.h"
#include "encoder-prices.h"
#include "encoder-transforms.h"

enum {
	LONGEST = 32,                /* side */
	MOST_WAVES = 256,            /* of a transform */
	VECTORS = MOST_WAVES / 8,
	COLUMN = 16 + 4,             /* levels with room for the next ones after the last row and column */
	SHAPES = 16,
};
#define SHAPE(lw, lh) (4 * ((lw) - 2) + (lh) - 2)
/* Tables for the levels of transforms with about the same number of waves are the same. */
#define SIZE_OF(lw, lh) (((lw) + (lh) - 3) >> 1)

INLINE int
is_shape(int lw, int lh)
{
	return lw >= 2 && lh >= 2 && lw < 6 && lh < 6 && abs(lw - lh) < 3;
}

INLINE int
most_of(int a, int b)
{
	return a > b ? a : b;
}

INLINE int
kept_of(int log)
{
	return log > 4 ? 16 : 1 << log;
}

/* Numbers in each column of waves */
INLINE int
column_of_waves(int lh)
{
	return lh > 3 ? 16 : 8;
}

/* How the waves of a transform come in a file: with cosines or sines in both directions or in none of them, and with a cosine only down or only
 * across */
enum { BOTH_WAYS, ONLY_DOWN, ONLY_ACROSS, ORDERS };
typedef struct {
	int16_t number[MOST_WAVES] __attribute__((aligned(16))); /* of each wave, from 1 on, or 0 if it's never used */
	uint8_t place[MOST_WAVES];   /* of each number */
	uint16_t at[MOST_WAVES];     /* the same in columns of COLUMN */
	uint16_t base[2][MOST_WAVES]; /* the first table for the level, of the brightness and of the colors */
	uint8_t more[MOST_WAVES];    /* the first context for what is above 2 */
	uint8_t line[MOST_WAVES];    /* and the diagonal, or the row or column of a transform with waves in one direction */
	/* For each place, as bytes: its number less 1, and the first of the 16 contexts of a Tariff. There is a vector for each column of 16, or for
	 * two columns of 8. */
	uint8_t last[MOST_WAVES] __attribute__((aligned(16))), class[MOST_WAVES] __attribute__((aligned(16)));
	uint8_t used[MOST_WAVES] __attribute__((aligned(16))); /* 255, or 0 for places without a number */
} Order;
static Order orders[SHAPES][ORDERS];

INLINE int
order_of_kind(enum Transform kind)
{
	return kind == COSINE_DOWN ? ONLY_DOWN : kind == COSINE_ACROSS ? ONLY_ACROSS : BOTH_WAYS;
}

/* Sections 5.11.41 and 8.3.2. Squares change their direction with each diagonal, and others start at the end of their shorter side. */
static void
prepare_order_of(int lw, int lh, int kind)
{
	Order *const o = &orders[SHAPE(lw, lh)][kind];
	const int w = 1 << lw, h = 1 << lh, column = column_of_waves(lh), size = SIZE_OF(lw, lh), both = kind == BOTH_WAYS;
	const int lines = lw > 4 || lh > 4 ? 16 : both ? w + h - 1 : kind == ONLY_DOWN ? h : w;
	for (int line = 0, n = 0; line < lines; line++)
		for (int i = 0; i < (both ? line + 1 : kind == ONLY_DOWN ? w : h); i++) {
			const int turned = both ? lw == lh ? line & 1 : lh > lw : kind == ONLY_ACROSS;
			const int x = !both ? turned ? line : i : turned ? line - i : i, y = both ? line - x : turned ? i : line;
			if (x >= w || y >= h)
				continue;
			const int place = x * column + y, side = lw == lh ? 0 : lh > lw ? y < 2 : x < 2;
			o->place[n] = place;
			o->at[n] = x * COLUMN + y;
			for (int k = 0; k < 2; k++) {
				const int of_size = 2 * size + k;
				if (!both)
					o->base[k][n] = (size < 2 ? AT_BASE_LINES + size * LINE_CONTEXTS : AT_BASE_LINES16) + 5 * at_most(line, 2);
				else if (line && side)
					o->base[k][n] = AT_BASE_SIDES + 10 * (of_size - 2) + 5 * (lw > lh);
				else
					o->base[k][n] = AT_BASE + of_size * BASE_CONTEXTS + (!line ? 0 : line < 2 ? NEAR : line < 4 ? NOT_FAR : FAR);
			}
			o->more[n] = !n ? 0 : both ? x < 2 && y < 2 ? 7 : 14 : !line ? 7 : 14;
			o->line[n] = line;
			o->last[place] = n;
			o->used[place] = 255;
			o->class[place] = !both ? 5 * at_most(line, 2) : !line ? 0 : side || line < 2 ? NEAR : line < 4 ? NOT_FAR : FAR;
			o->number[place] = ++n;
		}
}

static void
prepare_shapes(void)
{
	if (orders[0][0].number[0])
		return;
	for (int lw = 2; lw < 6; lw++)
		for (int lh = 2; lh < 6; lh++)
			for (int kind = 0; kind < ORDERS && is_shape(lw, lh); kind++)
				if (kind == BOTH_WAYS || (lw < 5 && lh < 5))
					prepare_order_of(lw, lh, kind);
}

/* The quantizer of a shape, for each wave. See Quantizer. */
typedef struct {
	vec weak[VECTORS], strong[VECTORS], factor[VECTORS], step[VECTORS], cost[VECTORS];
	vec most[VECTORS];           /* levels whose values still have 16 bits */
	int halved;
} Steps;

/* The weight of a wave in 1 / 32, or 32 for level 0 */
static int
weight_of(int level, int colors, int lw, int lh, int x, int y)
{
	static const uint16_t squares[] = { WEIGHTS4, WEIGHTS8, WEIGHTS16, WEIGHTS32 }, sides[2][4] = { { 0, 0, 32, 160 }, { 0, 0, 416, 480 } };
	if (!level)
		return 32;
	if (lw == lh)
		return wave_weights[WEIGHTS_AT(level, colors) + squares[lw - 2] + x * kept_of(lw) + y];
	const int tall = lh > lw, l = tall ? lh : lw, apart = abs(lw - lh), down = tall ? y : x, across = tall ? x : y;
	return side_weights[WEIGHTS_AT(level, colors) / ALL_WEIGHTS * 608 + sides[apart - 1][l - 2] + across * kept_of(l) + down];
}

STEP void
prepare_steps_of(Steps *q, int first, int index, int level, int colors, int lw, int lh)
{
	const int halved = lw + lh > 8, unit = 1 << halved, column = column_of_waves(lh), usual = step_of(ac_steps, index), of_first = step_of(dc_steps, first);
	memset(q, 0, sizeof(*q));
	q->halved = halved;
	for (int x = 0; x < kept_of(lw); x++)
		for (int y = 0; y < kept_of(lh); y++) {
			const int i = x * column + y, step = ((i ? usual : of_first) * weight_of(level, colors, lw, lh, x, y) + 16) >> 5;
			((int16_t *) q->step)[i] = step;
			((int16_t *) q->weak)[i] = step * WEAK_PART / 100 / unit;
			((int16_t *) q->strong)[i] = step * (i ? STRONG_PART : WEAK_PART) / 100 / unit;
			((int16_t *) q->factor)[i] = at_most((32768 * unit + step / 2) / step, 32767);
			((int16_t *) q->most)[i] = at_most(32767 * unit / step, 32767);
			((int16_t *) q->cost)[i] = at_most((8 * 32768 * unit + step / 2) / step, 32767);
		}
}

/* ---- Transforms ---- */

/* 16 sines: the steps of the inverse transform of a decoder in the other order, each the other way round */
STEP void
forward_sine16(vec *t)
{
	static const uint8_t from[16] = { 0, 8, 12, 4, 6, 14, 10, 2, 3, 11, 15, 7, 5, 13, 9, 1 };
	const vec zero = wasm_i16x8_const_splat(0);
	vec x[16];
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i++)
		x[from[i]] = i & 1 ? wasm_i16x8_sub(zero, t[i]) : t[i];
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 4) {
		HALF_TURN(x[i + 2], x[i + 3]);
		BUTTERFLY(x[i], x[i + 2]);
		BUTTERFLY(x[i + 1], x[i + 3]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 8) {
		TURN_ABOUT(x[i + 4], x[i + 5], COS16, COS48, COS48, -COS16);
		TURN_ABOUT(x[i + 6], x[i + 7], -COS48, COS16, COS16, COS48);
#pragma clang loop unroll(full)
		for (int j = 0; j < 4; j++)
			BUTTERFLY(x[i + j], x[i + j + 4]);
	}
	TURN_ABOUT(x[8], x[9], COS8, COS56, COS56, -COS8);
	TURN_ABOUT(x[10], x[11], COS40, COS24, COS24, -COS40);
	TURN_ABOUT(x[12], x[13], -COS56, COS8, COS8, COS56);
	TURN_ABOUT(x[14], x[15], -COS24, COS40, COS40, COS24);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		BUTTERFLY(x[i], x[i + 8]);
#define LAST(k, c, s) do { \
	TURN_ABOUT(x[2 * (k)], x[2 * (k) + 1], c, -(s), s, c); \
	t[2 * (k)] = x[2 * (k)], t[15 - 2 * (k)] = x[2 * (k) + 1]; \
} while (0)
	LAST(0, COS62, COS2);
	LAST(1, COS54, COS10);
	LAST(2, COS46, COS18);
	LAST(3, COS38, COS26);
	LAST(4, COS30, COS34);
	LAST(5, COS22, COS42);
	LAST(6, COS14, COS50);
	LAST(7, COS6, COS58);
#undef LAST
}

/* What happens to the numbers of each direction */
INLINE int
way_down(enum Transform kind)
{
	return kind == SINES || kind == SINE_DOWN ? BY_SINES : kind == PLAIN || kind == COSINE_ACROSS ? UNCHANGED : BY_COSINES;
}

INLINE int
way_across(enum Transform kind)
{
	return kind == SINES || kind == SINE_ACROSS ? BY_SINES : kind == PLAIN || kind == COSINE_DOWN ? UNCHANGED : BY_COSINES;
}

INLINE void
forward_by(const int16_t *from, int step, vec *to, int step_to, int shift, int log, int way)
{
	vec t[32];
#pragma clang loop unroll(full)
	for (int i = 0; i < 1 << log; i++, from += step)
		t[i] = wasm_v128_load(from);
	if (way == UNCHANGED)
#pragma clang loop unroll(full)
		for (int i = 0; i < 1 << log; i++) {
			const vec twice = log > 2 ? wasm_i16x8_add(t[i], t[i]) : t[i];
			t[i] = log == 3 ? twice : times_root(twice);
		}
	else if (way == BY_SINES)
		log == 2 ? forward_sine4(t) : log == 3 ? forward_sine8(t) : forward_sine16(t);
	else
		log == 2 ? forward_cosine4(t) : log == 3 ? forward_cosine8(t) : log == 4 ? forward_cosine16(t) : forward_cosine32(t);
#pragma clang loop unroll(full)
	for (int i = 0; i < kept_of(log); i++, to += step_to)
		*to = wasm_i16x8_shl(t[i], shift);
}

/* 8 transforms of 2^log numbers, side by side. All of them make numbers larger by the root of half of their count. Each vector is `step` numbers after the one
 * before. Only the first 16 are kept, `step_to` vectors apart, after a shift to the left. */
STEP void
forward_way(const int16_t *from, int step, vec *to, int step_to, int shift, int log, int way)
{
	switch (3 * log + way) {
	case 3 * 2 + BY_COSINES: forward_by(from, step, to, step_to, shift, 2, BY_COSINES); break;
	case 3 * 2 + BY_SINES: forward_by(from, step, to, step_to, shift, 2, BY_SINES); break;
	case 3 * 2 + UNCHANGED: forward_by(from, step, to, step_to, shift, 2, UNCHANGED); break;
	case 3 * 3 + BY_COSINES: forward_by(from, step, to, step_to, shift, 3, BY_COSINES); break;
	case 3 * 3 + BY_SINES: forward_by(from, step, to, step_to, shift, 3, BY_SINES); break;
	case 3 * 3 + UNCHANGED: forward_by(from, step, to, step_to, shift, 3, UNCHANGED); break;
	case 3 * 4 + BY_COSINES: forward_by(from, step, to, step_to, shift, 4, BY_COSINES); break;
	case 3 * 4 + BY_SINES: forward_by(from, step, to, step_to, shift, 4, BY_SINES); break;
	case 3 * 4 + UNCHANGED: forward_by(from, step, to, step_to, shift, 4, UNCHANGED); break;
	default: forward_by(from, step, to, step_to, shift, 5, BY_COSINES);
	}
}

/* A number times `factor` / 32768, after a shift to the left */
typedef struct {
	int shift, factor;
} Scaling;

/* Between both directions, by the sum of both logarithms. Then waves are 8 times as large as those of a transform that keeps the sum of all squares, and
 * 4 times for more than 256 pixels. From 8 x 8 pixels on, they are doubled at the end, so that no number before that needs more than 16 bits. */
static const Scaling between_ways[11] = {
	[4] = { 2, 32768 }, [5] = { 2, 23170 }, [6] = { 0, 32768 }, [7] = { 0, 23170 }, [8] = { 0, 16384 }, [9] = { 0, 5793 }, [10] = { 0, 4096 },
};

/* A difference after the transforms of its columns: one row after the other, each with 8 numbers of 8 columns of waves */
typedef struct {
	vec rows[2][32];
} Halfway;

/* 8 rows of 8 numbers become columns, after they are scaled. */
STEP void
turn_rows_of_waves(const vec *t, int factor, vec *out)
{
	vec turned[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		turned[i] = t[i];
	if (factor != 32768)
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			turned[i] = times(turned[i], wasm_i16x8_splat(factor));
	transpose8(turned);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		out[i] = turned[i];
}

/* The first half of waves_of(). The difference has LONGEST numbers in each row. In blocks with 4 columns, 4 more zeros follow in each row. */
STEP void
waves_down(const int16_t *rest, int lw, int lh, int way, Halfway *out)
{
	const Scaling s = lw + lh == 6 && lw != lh ? (Scaling) { 1, 32768 } : between_ways[lw + lh];
	for (int x = 0; x < 1 << lw; x += 8) {
		vec t[16];
		for (int i = 4; i < 8 && lh < 3; i++)
			t[i] = wasm_i16x8_const_splat(0);
		forward_way(rest + x, LONGEST, t, 1, s.shift, lh, way);
		for (int p = 0; p < (lh > 3 ? 2 : 1); p++)
			turn_rows_of_waves(t + 8 * p, s.factor, out->rows[p] + x);
	}
}

/* And the second half */
STEP void
waves_across(const Halfway *from, int lw, int lh, int way, vec *out)
{
	const int twice = lw + lh > 6 || (lw + lh == 6 && lw == lh), parts = lh > 3 ? 2 : 1;
	for (int p = 0; p < parts; p++)
		forward_way((const int16_t *) from->rows[p], 8, out + p, parts, twice, lw, way);
}

/* The waves of a difference */
STEP void
waves_of(const int16_t *rest, int lw, int lh, enum Transform kind, vec *out)
{
	Halfway h;
	waves_down(rest, lw, lh, way_down(kind), &h);
	waves_across(&h, lw, lh, way_across(kind), out);
}

/* ---- Levels ---- */

/* About what waves cost, by a table */
INLINE int
about_of(const vec *waves, const Steps *q, int count)
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < count; i += 2)
		sum = wasm_i32x4_add(sum, wasm_i32x4_extadd_pairwise_i16x8(pairs_of(costs_of(waves[i], waves[i + 1], q->cost + i))));
	return total(sum);
}

/* As quantize(), for all shapes. Returns the end of the levels. */
STEP int
quantize_shape(const vec *waves, const Steps *q, const int16_t *numbers, int columns, int parts, int16_t *levels, vec *values)
{
	const int count = columns * parts, inner = parts - 1;
	const vec zero = wasm_i16x8_const_splat(0);
	vec weak[VECTORS + 4], any = zero, last = zero;
	for (int i = 0; i < count; i++) {
		weak[i] = wasm_i16x8_gt(wasm_i16x8_abs(waves[i]), q->weak[i]);
		any = wasm_v128_or(any, weak[i]);
	}
	if (!wasm_v128_any_true(any))
		return 0;
	for (int i = count; i < count + 2 * parts; i++)
		weak[i] = zero;
	for (int i = 0; i < count; i++) {
		const int goes_on = inner && !(i & 1);
		const vec here = weak[i], next = weak[i + parts], after = goes_on ? weak[i + 1] : zero, number = wasm_v128_load(numbers + 8 * i);
		const vec near = wasm_v128_or(wasm_v128_or(wasm_v128_or(next, weak[i + 2 * parts]), SECOND_LANES(here, after)),
			wasm_v128_or(NEXT_LANES(here, after), NEXT_LANES(next, goes_on ? weak[i + parts + 1] : zero)));
		vec keep = wasm_v128_or(wasm_v128_and(here, near), wasm_i16x8_gt(wasm_i16x8_abs(waves[i]), q->strong[i]));
		keep = wasm_v128_and(keep, wasm_i16x8_gt(number, zero));
		vec level = wasm_v128_and(times(waves[i], q->factor[i]), keep);
		level = wasm_i16x8_max(wasm_i16x8_min(level, q->most[i]), wasm_i16x8_sub(zero, q->most[i]));
		wasm_v128_store(levels + 8 * i, level);
		values[i] = values_of(level, q->step[i], q->halved);
		last = wasm_i16x8_max(last, wasm_v128_and(number, wasm_i16x8_ne(level, zero)));
	}
	return largest(last);
}

/* Make levels smaller whose values would need more than 16 bits in the transforms of a decoder. Very few blocks have them: noise of black and white.
 * Returns their end. */
static __attribute__((minsize, noinline)) int
shrink_levels(int16_t *levels, vec *values, const Steps *q, const int16_t *numbers, int count)
{
	int end = 0;
	for (int i = 0; i < 8 * count; i++) {
		levels[i] = levels[i] * 3 / 4;
		if (levels[i] && numbers[i] > end)
			end = numbers[i];
	}
	for (int i = 0; i < count; i++)
		values[i] = values_of(wasm_v128_load(levels + 8 * i), q->step[i], q->halved);
	return end;
}

/* What a sum of the squares of errors is worth, each in 1 / 8 of a step */
#define PRICE_OF_SQUARES(sum) ((int) ((sum) * PRICE_OF_ERROR(8) / 64))

/* What the errors of these values are worth, in 1 / 8 bits, times `weight`. Without values, all waves are errors. */
STEP int
price_of_rest(const vec *waves, const vec *values, const Steps *q, int count, float weight)
{
	/* Nothing that is so large is ever chosen. */
	const vec most = SPLAT16(2000), least = SPLAT16(-2000);
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < count; i++) {
		const vec error = wasm_i16x8_max(wasm_i16x8_min(wasm_i16x8_q15mulr_sat(values ? wasm_i16x8_sub_sat(waves[i], values[i]) : waves[i], q->cost[i]), most), least);
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(error, error));
	}
	sum = wasm_i64x2_add(wasm_u64x2_extend_low_u32x4(sum), wasm_u64x2_extend_high_u32x4(sum));
	return (int) (PRICE_OF_ERROR(8.0f) / 64 * (float) (wasm_i64x2_extract_lane(sum, 0) + wasm_i64x2_extract_lane(sum, 1)) * weight);
}

/* The table for how many levels there are, by the logarithm of all places, for transforms with waves in one direction or in both */
INLINE int
table_of_ends(int all, int colors, int lines)
{
	static const uint16_t ends[7][2][2] = {
		{ { AT_END16, AT_END16_LINES }, { AT_END16 + 1, 0 } }, { { AT_END32, AT_END32 + 1 }, { AT_END32 + 2, 0 } },
		{ { AT_END64, AT_END64_LINES }, { AT_END64 + 1, 0 } }, { { AT_END128, AT_END128 + 2 }, { AT_END128 + 4, 0 } },
		{ { AT_END256, 0 }, { AT_END256 + 2, 0 } }, { { AT_END512, 0 }, { AT_END512 + 2, 0 } }, { { AT_END1024, 0 }, { AT_END1024 + 2, 0 } },
	};
	return ends[all - 4][colors][lines];
}

/* What the levels of a transform cost with the probabilities of now, as bytes in 1 / 8 bits. See Prices. Transforms with a longer side have the
 * contexts of their first two rows or columns in place of those near the first wave. */
typedef struct {
	vec levels[4], more, last;
	uint8_t ends[12];
	int ready;
} Tariff;

STEP void
prepare_tariff(Tariff *t, const uint16_t *tables, int lw, int lh, int lines, int colors)
{
	const int size = SIZE_OF(lw, lh), of_size = 2 * size + colors, all = lw + lh;
	if (lines)
		prices_of_four(t->levels, tables + 8 * (size < 2 ? AT_BASE_LINES + size * LINE_CONTEXTS : AT_BASE_LINES16));
	else
		prices_of_four(t->levels, tables + 8 * (AT_BASE + of_size * BASE_CONTEXTS));
	if (!lines && lw != lh) {
		vec sides[4];
		prices_of_four(sides, tables + 8 * (AT_BASE_SIDES + 10 * (of_size - 2) + 5 * (lw > lh)));
		for (int i = 0; i < 4; i++)
			t->levels[i] = wasm_i8x16_shuffle(t->levels[i], sides[i], 0, 16, 17, 18, 19, 20, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
	}
	for (int level = 0; level < 16; level++) {
		/* Levels like this are around a large one. */
		const int at = AT_MORE + of_size * MORE_CONTEXTS + 14 + at_most((level + 1) / 2, 6);
		int sum = level > 14 ? 3 * 8 : level ? 8 : 0;
		for (int rest = level - 3, i = 0; rest >= 0 && i < 4; rest -= 3, i++)
			sum += price_in(tables, at, at_most(rest, 3), 4);
		((uint8_t *) &t->more)[level] = at_most(sum, 255);
		((uint8_t *) &t->last)[level] = level & 3 ? price_in(tables, AT_LAST + of_size * 4 + level / 4, (level & 3) - 1, 3) : 0;
	}
	for (int bits = 0; bits <= all; bits++)
		t->ends[bits] = price_in(tables, table_of_ends(all, colors, lines), bits, all + 1) + (bits > 1 ? 8 * (bits - 1) : 0);
	t->ready = 1;
}

/* What these levels cost, about: only the contexts of what is above 2 aren't exact. */
STEP int
price_of_shape(const int16_t *levels, int end, int lw, int lh, int kind, const Tariff *t)
{
	const Order *const o = &orders[SHAPE(lw, lh)][kind];
	const int tall = lh > 3, all = lw + lh, vectors = kept_of(lw) / (tall ? 1 : 2);
	const vec zero = wasm_i8x16_const_splat(0), three = SPLAT8(3), last = wasm_i8x16_splat(end - 1);
	const vec of_last = wasm_i8x16_splat(4 * ((end > 1) + (end - 1 > 1 << all >> 3) + (end - 1 > 1 << all >> 2)));
	vec sizes[16], low[16 + 4], sum = zero;
	for (int i = 0; i < vectors; i++) {
		sizes[i] = wasm_i8x16_abs(wasm_i8x16_narrow_i16x8(wasm_v128_load(levels + 16 * i), wasm_v128_load(levels + 16 * i + 8)));
		low[i] = wasm_u8x16_min(sizes[i], three);
	}
	for (int i = vectors; i < vectors + 4; i++)
		low[i] = zero;
	for (int i = 0; i < vectors; i++) {
		const vec x = low[i], down = tall ? NEXT_BYTES(x, zero) : wasm_u64x2_shr(x, 8), down2 = tall ? SECOND_BYTES(x, zero) : wasm_u64x2_shr(x, 16);
		const vec across = tall ? low[i + 1] : wasm_i64x2_shuffle(x, low[i + 1], 1, 2), across2 = low[i + 1 + tall];
		vec near = wasm_i8x16_add(down, across);
		if (kind == BOTH_WAYS)
			near = wasm_i8x16_add(near, wasm_i8x16_add(tall ? NEXT_BYTES(across, zero) : wasm_u64x2_shr(across, 8), wasm_i8x16_add(down2, across2)));
		else if (kind == ONLY_DOWN)
			near = wasm_i8x16_add(near, wasm_i8x16_add(down2, wasm_i8x16_add(NEXT_BYTES(down2, zero), SECOND_BYTES(down2, zero))));
		else
			near = wasm_i8x16_add(near, wasm_i8x16_add(across2, tall ? wasm_i8x16_add(low[i + 3], low[i + 4]) :
				wasm_i8x16_add(wasm_i64x2_shuffle(low[i + 1], low[i + 2], 1, 2), low[i + 2])));
		vec context = wasm_i8x16_add(wasm_u8x16_min(wasm_u8x16_avgr(near, zero), SPLAT8(4)), wasm_v128_load(o->class + 16 * i));
		if (!i && kind == BOTH_WAYS)
			context = wasm_v128_and(context, KEPT8(0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1));
		const vec number = wasm_v128_load(o->last + 16 * i);
		const vec few = wasm_v128_bitselect(pick(t->levels[0], context), pick(t->levels[1], context), wasm_i8x16_eq(x, zero));
		const vec many = wasm_v128_bitselect(pick(t->levels[2], context), pick(t->levels[3], context), wasm_i8x16_lt(x, three));
		vec cost = wasm_v128_bitselect(few, many, wasm_i8x16_lt(x, SPLAT8(2)));
		cost = wasm_v128_bitselect(pick(t->last, wasm_i8x16_add(x, of_last)), cost, wasm_i8x16_eq(number, last));
		cost = wasm_u8x16_add_sat(cost, pick(t->more, wasm_u8x16_min(sizes[i], SPLAT8(15))));
		/* Places that are never used have number 0, like the first one, but no levels. */
		const vec used = wasm_v128_and(wasm_u8x16_le(number, last), wasm_v128_load(o->used + 16 * i));
		sum = wasm_i16x8_add(sum, pairs_of(wasm_v128_and(cost, used)));
	}
	return total(wasm_u32x4_extadd_pairwise_u16x8(sum)) + t->ends[31 - __builtin_clz(2 * end - 1)];
}

/* ---- Symbols ---- */

/* The symbols of the levels, after the one for the transform. `signs` is the context of the first sign. `sum` gets what the next transforms have
 * to know about them. Section 5.11.39 */
STEP uint32_t *
put_shape(uint32_t *to, const int16_t *levels, int end, int lw, int lh, int kind, int colors, int signs, int *sum)
{
	const Order *const o = &orders[SHAPE(lw, lh)][kind];
	const int all = lw + lh, of_size = 2 * SIZE_OF(lw, lh) + colors, bits = 31 - __builtin_clz(2 * end - 1), more = AT_MORE + of_size * MORE_CONTEXTS;
	uint8_t sizes[COLUMN * (16 + 4) + 8] = { 0 }, low[COLUMN * (16 + 4) + 8] = { 0 };
	int all_levels = 0;
	to = put(to, table_of_ends(all, colors, kind != BOTH_WAYS), bits, all + 1);
	if (bits > 1) {
		to = put(to, AT_END_BIT + of_size * 9 + bits - 2, (end - 1) >> (bits - 2) & 1, 2);
		to = put_bits(to, (end - 1) & ((1 << (bits - 2)) - 1), bits - 2);
	}
	for (int n = 0; n < end; n++) {
		const int size = abs(levels[o->place[n]]);
		sizes[o->at[n]] = at_most(size, 15);
		low[o->at[n]] = at_most(size, 3);
		all_levels += size;
	}
	/* The next ones of a line with one cosine are all along it. */
	const int step = kind == ONLY_ACROSS ? COLUMN : 1;
	for (int n = end - 1; n >= 0; n--) {
		const uint8_t *const p = low + o->at[n], *const q = sizes + o->at[n];
		if (n == end - 1)
			to = put(to, AT_LAST + of_size * 4 + (n > 0) + (n > 1 << all >> 3) + (n > 1 << all >> 2), p[0] - 1, 3);
		else {
			const int near = p[1] + p[COLUMN] + (kind == BOTH_WAYS ? p[COLUMN + 1] + p[2] + p[2 * COLUMN] : p[2 * step] + p[3 * step] + p[4 * step]);
			to = put(to, o->base[colors][n] + (!n && kind == BOTH_WAYS ? 0 : at_most((near + 1) >> 1, 4)), p[0], 4);
		}
		if (q[0] > 2) {
			const int near = q[1] + q[COLUMN] + (kind == BOTH_WAYS ? q[COLUMN + 1] : q[2 * step]), context = more + o->more[n] + at_most((near + 1) >> 1, 6);
			for (int rest = q[0] - 3, i = 0; rest >= 0 && i < 4; rest -= 3, i++)
				to = put(to, context, at_most(rest, 3), 4);
		}
	}
	for (int n = 0; n < end; n++) {
		const int level = levels[o->place[n]];
		if (!level)
			continue;
		*to++ = nth(n ? BIT_WORD : WORD(AT_DC_SIGN + 3 * colors + signs, 2), level < 0);
		if (abs(level) > 14)
			to = put_exponential(to, abs(level) - 14);
	}
	*sum = at_most(all_levels, 63) | (!levels[0] ? 0 : levels[0] < 0 ? 64 : 128);
	return to;
}

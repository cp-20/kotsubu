/* From waves to levels, and what waves cost in a file */
#pragma once
#include <string.h>
#include "encoder-choices.h"
#include "encoder-pixels.h"
#include "encoder-tables.h"

/* All arrays have a number for each wave of a block. */
typedef struct {
	/* A wave becomes zero if it isn't larger than `weak`. The same happens up
	 * to `strong` if none of the next ones in both directions is larger than
	 * that, because then its level would take many bits. */
	vec weak[32], strong[32];
	vec factor[32], step[32];
	vec most;                    /* levels whose waves still have 16 bits */
	vec cost[32];                /* factors for costs_of(). For 4 x 4 waves, also for the first row of 4 blocks at once, */
	int usual;                   /* the step without weights, */
	float lost;                  /* and one for the squares of waves that can't be coded */
	vec smooth;                  /* see has_smooth_colors() */
	vec column;                  /* limits for inverse transforms, see fits() */
	int all;
	int halved;                  /* for waves of 32 x 32 pixels */
} Quantizer;

enum { SIZES = 4 };              /* 4, 8, 16 and 32 */
/* Those for the brightness and the colors, and for transforms of the brightness without a cosine in some direction, which only
 * the first two sizes have */
enum { OF_LUMA, OF_COLORS, OF_OTHERS, QUANTIZERS };

INLINE vec
first_and_others(int first, int others)
{
	return wasm_i16x8_replace_lane(wasm_i16x8_splat(others), 0, first);
}

static int
at_most(int x, int most)
{
	return x < most ? x : most;
}

/* One more than the number of each wave in a file, or 0 if it is never used. Waves are stored by columns, up to 16 x 16 of
 * them. Blocks with sides of 32 only use those up to the 16th diagonal. */
static int16_t order4[16] __attribute__((aligned(16))), order8[64] __attribute__((aligned(16)));
static int16_t order16[256] __attribute__((aligned(16))), order32[256] __attribute__((aligned(16)));
/* Where the waves are, from the last one in a file to the first one. Symbols follow each other in this order, so these are
 * read from somewhere in them. What comes after the first wave has no place. */
static uint8_t backwards4[16 + 16] __attribute__((aligned(16))), backwards8[64 + 16] __attribute__((aligned(16)));
static uint8_t backwards16[256 + 16] __attribute__((aligned(16)));
/* The same for a cosine down only: first all waves of its slowest part, from the left to the right */
static int16_t order_lines4[16] __attribute__((aligned(16))), order_lines8[64] __attribute__((aligned(16)));
/* The first four of these orders in bytes: for sides of 4 and 8, and for lines */
static uint8_t numbers[2][2][64] __attribute__((aligned(16)));
static uint8_t backwards_lines4[16 + 16] __attribute__((aligned(16))), backwards_lines8[64 + 16] __attribute__((aligned(16)));

static void
prepare_order(int side, int16_t *order, uint8_t *backwards)
{
	int left = side * side;
	memset(backwards + left, 255, 16);
	for (int sum = 0; left; sum++) {
		for (int i = 0; i <= sum; i++) {
			const int across = sum & 1 ? sum - i : i, down = sum - across, place = across * side + down;
			if (across >= side || down >= side)
				continue;
			order[place] = side * side - --left;
			backwards[left] = place;
		}
	}
}

static void
prepare_lines(int side, int16_t *order, uint8_t *backwards)
{
	memset(backwards + side * side, 255, 16);
	for (int i = 0; i < side * side; i++) {
		const int place = i % side * side + i / side;
		order[place] = i + 1;
		backwards[side * side - 1 - i] = place;
	}
}

static void
prepare_orders(void)
{
	if (order4[0])
		return;
	prepare_lines(4, order_lines4, backwards_lines4);
	prepare_lines(8, order_lines8, backwards_lines8);
	prepare_order(4, order4, backwards4);
	prepare_order(8, order8, backwards8);
	prepare_order(16, order16, backwards16);
	for (int i = 0; i < 64; i++) {
		numbers[0][0][i] = i < 16 ? order4[i] : 0;
		numbers[0][1][i] = i < 16 ? order_lines4[i] : 0;
		numbers[1][0][i] = order8[i];
		numbers[1][1][i] = order_lines8[i];
	}
	for (int i = 0; i < 256; i++)
		order32[i] = order16[i] <= 16 * 17 / 2 ? order16[i] : 0;
}

/* The step of a quantizer */
static int
step_of(const uint8_t *differences, int index)
{
	int step = 0;
	for (int i = 0; i <= index; i++)
		step += differences[i];
	return step;
}

/* An index that exists */
static int
in_range(int index)
{
	return index < 0 ? 0 : at_most(index, 255);
}

/* `first` and `index` are those of the steps for the first wave and all others. `level` chooses the weights, for the
 * brightness or the colors, or it's 0 for up to 8 x 8 waves with the same steps. */
STEP void
prepare_quantizer(Quantizer *q, int first, int index, int level, int colors, int log)
{
	static const int starts[] = { WEIGHTS4, WEIGHTS8, WEIGHTS16, WEIGHTS32 };
	static const uint8_t even[64] = { [0 ... 63] = 32 };
	const uint8_t *const weights = level ? wave_weights + WEIGHTS_AT(level, colors) + starts[log - 2] : even;
	const int halved = log == 5, unit = 1 << halved, side = log < 4 ? 1 << log : 16, count = side * side / 8, usual = step_of(ac_steps, index);
	const vec step = wasm_i16x8_splat(usual), half = wasm_i32x4_const_splat(16), most = wasm_i32x4_const_splat(32767);
	const vec ones = wasm_f32x4_splat(32768.0f * (float) unit), eight = wasm_f32x4_const_splat(8);
	const vec weak = wasm_i16x8_splat(32768 / 100 * WEAK_PART / unit), strong = wasm_i16x8_splat(32768 / 100 * STRONG_PART / unit);
	/* The sum of the steps in each column, and of all */
	int longest = 0, sum = 0;
	for (int i = 0; i < count; i++) {
		const vec weight = load_low16(weights + 8 * i);
#define STEPS(product) wasm_u32x4_shr(wasm_i32x4_add(product, half), 5)
		vec steps = wasm_i16x8_narrow_i32x4(STEPS(wasm_u32x4_extmul_low_u16x8(weight, step)), STEPS(wasm_u32x4_extmul_high_u16x8(weight, step)));
#undef STEPS
		if (!i)
			steps = wasm_i16x8_replace_lane(steps, 0, (step_of(dc_steps, first) * weights[0] + 16) >> 5);
		q->step[i] = steps;
		q->weak[i] = times(steps, weak);
		q->strong[i] = times(steps, strong);
		if (!i)
			q->strong[0] = wasm_i16x8_replace_lane(q->strong[0], 0, wasm_i16x8_extract_lane(q->weak[0], 0));
		const vec low = wasm_f32x4_div(ones, wasm_f32x4_convert_i32x4(wasm_u32x4_extend_low_u16x8(steps)));
		const vec high = wasm_f32x4_div(ones, wasm_f32x4_convert_i32x4(wasm_u32x4_extend_high_u16x8(steps)));
#define WHOLE(x) wasm_i32x4_min(wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_nearest(x)), most)
		q->factor[i] = wasm_i16x8_narrow_i32x4(WHOLE(low), WHOLE(high));
		q->cost[i] = wasm_i16x8_narrow_i32x4(WHOLE(wasm_f32x4_mul(low, eight)), WHOLE(wasm_f32x4_mul(high, eight)));
#undef WHOLE
		const int some = sum16(steps);
		sum += some;
		/* The steps grow from the first column to the last one. */
		longest = i < count - side / 8 ? 0 : longest + some;
	}
	if (log == 2) {
		for (int i = 0; i < 16; i++)
			((int16_t *) (q->cost + 2))[i] = ((const int16_t *) q->cost)[i / 4];
		longest = sum;
	}
	const int least = wasm_i16x8_extract_lane(q->step[0], 0);
	q->usual = usual;
	q->most = first_and_others(32767 * unit / least, 32767);
	/* 14 bits for the square of a step, which is about what small waves cost, too */
	q->lost = 8.0f * 14 / (float) (usual * usual);
	q->smooth = bytes_of(1 + usual / 24);
	q->halved = halved;
	/* A level differs from its wave by at most half a step, and by at most 88%. */
	const int largest = log == 2 ? 32767 : 23170, shift = log < 4 ? log - 2 : 2;
	const int column = largest - longest / (2 * unit), all = (largest << shift) - sum / (2 * unit);
	q->column = wasm_i16x8_splat(column > largest * 100 / 188 ? column : largest * 100 / 188);
	q->all = all > (largest << shift) / 188 * 100 ? all : (largest << shift) / 188 * 100;
}

/* About what 16 waves cost, in 1 / 8 bits, as bytes. Small ones cost the error
 * of leaving them out, and large ones their bits. */
INLINE vec
cost_of_eighths(vec x)
{
	const vec most = SPLAT8(15);
	return wasm_i8x16_add(pick(kept(small_costs), wasm_u8x16_min(x, most)),
		pick(kept(large_costs), wasm_v128_and(wasm_u16x8_shr(x, 4), most)));
}

INLINE vec
costs_of(vec a, vec b, const vec factors[2])
{
	return cost_of_eighths(wasm_u8x16_narrow_i16x8(times(wasm_i16x8_abs(a), factors[0]), times(wasm_i16x8_abs(b), factors[1])));
}

INLINE vec
pairs_of(vec costs)
{
	return wasm_u16x8_extadd_pairwise_u8x16(costs);
}

/* The number of the last wave that isn't zero, from its order in each lane */
INLINE int
largest(vec x)
{
	x = wasm_u16x8_max(x, swap_halves(x));
	x = wasm_u16x8_max(x, wasm_i32x4_shuffle(x, x, 1, 0, 3, 2));
	x = wasm_u16x8_max(x, wasm_u32x4_shr(x, 16));
	return wasm_u16x8_extract_lane(x, 0);
}

/* The number of the last level that isn't zero, from the places of all others */
INLINE int
largest_byte(vec x)
{
	x = wasm_u8x16_max(x, swap_halves(x));
	x = wasm_u8x16_max(x, wasm_u64x2_shr(x, 32));
	x = wasm_u8x16_max(x, wasm_u32x4_shr(x, 16));
	return wasm_u8x16_extract_lane(wasm_u8x16_max(x, wasm_u16x8_shr(x, 8)), 0);
}

/* Section 7.12.3: the waves that a decoder gets */
INLINE vec
values_of(vec level, vec step, int halved)
{
	if (!halved)
		return wasm_i16x8_mul(level, step);
	const vec sign = wasm_i16x8_shr(level, 15);
	const vec size = wasm_u16x8_shr(wasm_i16x8_mul(wasm_i16x8_abs(level), step), 1);
	return wasm_i16x8_sub(wasm_v128_xor(size, sign), sign);
}

/* Whether no number in the inverse transform needs more than 16 bits. It is a
 * sum of waves with factors of at most 1. Two of them are added before they are
 * multiplied with cos(pi / 4). `columns` has the sums of the first transforms. */
INLINE int
fits(const Quantizer *q, vec columns, vec more)
{
	return !wasm_v128_any_true(wasm_u16x8_gt(wasm_u16x8_max(columns, more), q->column)) &&
		total(wasm_i32x4_add(wasm_u32x4_extadd_pairwise_u16x8(columns), wasm_u32x4_extadd_pairwise_u16x8(more))) <= q->all;
}

#define NEXT_LANES(a, b) wasm_i16x8_shuffle(a, b, 1, 2, 3, 4, 5, 6, 7, 8)
#define SECOND_LANES(a, b) wasm_i16x8_shuffle(a, b, 2, 3, 4, 5, 6, 7, 8, 9)

/* What a block gets: the end of its levels in the order of a file, which is one
 * more than the number of the last one, or 0 if all are zero. It is negative if
 * the usual inverse transform could be wrong for them. */
INLINE int
usual_end(int end, int fit)
{
	return end < 2 || fit ? end : -end;
}

/* For blocks with 8 or 16 waves in both directions. `order` says for each wave
 * the end that it causes. */
INLINE int
quantize(const vec *waves, int side, const Quantizer *q, const int16_t *order, int16_t *levels, vec *values, int halved)
{
	const int wide = side / 8, count = side * wide;
	const vec zero = wasm_i16x8_const_splat(0);
	vec weak[32 + 4], sums[2] = { zero, zero }, any = zero, last = zero;
#pragma clang loop unroll_count(2)
	for (int i = 0; i < count; i++) {
		const vec size = wasm_i16x8_abs(waves[i]);
		sums[i & (wide - 1)] = wasm_u16x8_add_sat(sums[i & (wide - 1)], size);
		weak[i] = wasm_i16x8_gt(size, q->weak[i]);
		any = wasm_v128_or(any, weak[i]);
	}
	if (!wasm_v128_any_true(any))
		return 0;
	for (int i = count; i < count + 2 * wide; i++)
		weak[i] = zero;
#pragma clang loop unroll_count(2)
	for (int i = 0; i < count; i++) {
		const int inner = wide == 2 && !(i & 1);
		const vec here = weak[i], next = weak[i + wide], after = inner ? weak[i + 1] : zero;
		const vec near = wasm_v128_or(wasm_v128_or(wasm_v128_or(next, weak[i + 2 * wide]), SECOND_LANES(here, after)),
			wasm_v128_or(NEXT_LANES(here, after), NEXT_LANES(next, inner ? weak[i + wide + 1] : zero)));
		const vec number = wasm_v128_load(order + 8 * i);
		vec keep = wasm_v128_or(wasm_v128_and(here, near), wasm_i16x8_gt(wasm_i16x8_abs(waves[i]), q->strong[i]));
		if (halved)
			keep = wasm_v128_and(keep, wasm_i16x8_gt(number, zero));
		vec level = wasm_v128_and(times(waves[i], q->factor[i]), keep);
		if (!i)
			level = wasm_i16x8_max(wasm_i16x8_min(level, q->most), wasm_i16x8_sub(zero, q->most));
		wasm_v128_store(levels + 8 * i, level);
		values[i] = values_of(level, q->step[i], halved);
		last = wasm_i16x8_max(last, wasm_v128_and(number, keep));
	}
	return usual_end(largest(last), fits(q, sums[0], sums[1]));
}

STEP int
quantize8(const vec *waves, const Quantizer *q, const int16_t *order, int16_t *levels, vec *values)
{
	return quantize(waves, 8, q, order, levels, values, 0);
}

STEP int
quantize16(const vec *waves, const Quantizer *q, int16_t *levels, vec *values)
{
	return quantize(waves, 16, q, order16, levels, values, 0);
}

STEP int
quantize32(const vec *waves, const Quantizer *q, int16_t *levels, vec *values)
{
	return quantize(waves, 16, q, order32, levels, values, 1);
}

/* The same for a block with 4 x 4 waves, each half of a vector with those of
 * one column */
INLINE int
quantize4(const vec *waves, const Quantizer *q, const int16_t *order, int16_t *levels, vec *values)
{
	const vec zero = wasm_i16x8_const_splat(0);
	const vec a = wasm_i16x8_abs(waves[0]), b = wasm_i16x8_abs(waves[1]);
	const vec weak0 = wasm_i16x8_gt(a, q->weak[0]), weak1 = wasm_i16x8_gt(b, q->weak[1]);
	if (!wasm_v128_any_true(wasm_v128_or(weak0, weak1)))
		return 0;
	const vec next0 = wasm_i64x2_shuffle(weak0, weak1, 1, 2), next1 = high_halves(weak1, zero);
#define AFTER(x) wasm_v128_or(wasm_u64x2_shr(x, 16), wasm_u64x2_shr(x, 32))
	const vec near0 = wasm_v128_or(wasm_v128_or(AFTER(weak0), weak1), wasm_v128_or(next0, wasm_u64x2_shr(next0, 16)));
	const vec near1 = wasm_v128_or(AFTER(weak1), wasm_v128_or(next1, wasm_u64x2_shr(next1, 16)));
#undef AFTER
	const vec keep0 = wasm_v128_or(wasm_v128_and(weak0, near0), wasm_i16x8_gt(a, q->strong[0]));
	const vec keep1 = wasm_v128_or(wasm_v128_and(weak1, near1), wasm_i16x8_gt(b, q->strong[1]));
	vec level0 = wasm_v128_and(times(waves[0], q->factor[0]), keep0);
	level0 = wasm_i16x8_max(wasm_i16x8_min(level0, q->most), wasm_i16x8_sub(zero, q->most));
	const vec level1 = wasm_v128_and(times(waves[1], q->factor[1]), keep1);
	wasm_v128_store(levels, level0);
	wasm_v128_store(levels + 8, level1);
	values[0] = wasm_i16x8_mul(level0, q->step[0]);
	values[1] = wasm_i16x8_mul(level1, q->step[1]);
	const vec last = wasm_i16x8_max(wasm_v128_and(keep0, wasm_v128_load(order)), wasm_v128_and(keep1, wasm_v128_load(order + 8)));
	return usual_end(largest(last), fits(q, a, b));
}

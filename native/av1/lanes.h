/* What filters need for lanes with 8 and with 16 bits. The first kind is for
 * samples with 8 bits, and the other one for those with 10 or 12. */
#pragma once
#include "frame.h"
#include "../simd.h"

/* How far pixels at an edge may be apart: next to each other on one side of it,
 * across it, and to change more than two of them */
typedef struct {
	vec inner, all, high;
} Limits;

INLINE vec
zip_low_8(vec a, vec b)
{
	return zip_low8(a, b);
}

INLINE vec
zip_high_8(vec a, vec b)
{
	return zip_high8(a, b);
}

INLINE vec
zip_low_16(vec a, vec b)
{
	return zip_low16(a, b);
}

INLINE vec
zip_high_16(vec a, vec b)
{
	return zip_high16(a, b);
}

INLINE vec
most_8(vec a, vec b)
{
	return wasm_u8x16_max(a, b);
}

INLINE vec
most_16(vec a, vec b)
{
	return wasm_i16x8_max(a, b);
}

INLINE vec
apart_8(vec a, vec b)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a));
}

INLINE vec
apart_16(vec a, vec b)
{
	return wasm_i16x8_abs(wasm_i16x8_sub(a, b));
}

/* 0 where a isn't above b, and something else otherwise */
INLINE vec
above_8(vec a, vec b)
{
	return wasm_u8x16_sub_sat(a, b);
}

INLINE vec
above_16(vec a, vec b)
{
	return wasm_i16x8_gt(a, b);
}

/* All bits of a lane are the same in these three. */
INLINE vec
is_above_8(vec a, vec b)
{
	return wasm_i8x16_gt(a, b);
}

INLINE vec
is_above_16(vec a, vec b)
{
	return wasm_i16x8_gt(a, b);
}

INLINE vec
is_none_8(vec a)
{
	return wasm_i8x16_eq(a, SPLAT8(0));
}

INLINE vec
is_none_16(vec a)
{
	return wasm_i16x8_eq(a, SPLAT8(0));
}

/* A number of levels with 8 bits. For more of them, it's as many times larger. */
INLINE vec
same_8(int x, int bits)
{
	(void) bits;
	return wasm_i8x16_splat(x);
}

INLINE vec
same_16(int x, int bits)
{
	return wasm_i16x8_splat(bits > 8 ? x << (bits - 8) : x);
}

/* The number of each unit, for all of its pixels */
INLINE vec
each_unit_8(uint32_t numbers, int bits)
{
	(void) bits;
	return pick8(wasm_i32x4_splat(numbers), 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
}

INLINE vec
each_unit_16(uint32_t numbers, int bits)
{
	const vec lanes = pick8(wasm_i32x4_splat(numbers), 0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1);
	return bits > 8 ? wasm_i16x8_shl(lanes, bits - 8) : lanes;
}

/* What pixels across an edge count: twice the difference of the nearest ones,
 * and half that of the next ones */
INLINE vec
difference_8(vec near, vec far)
{
	return wasm_u8x16_add_sat(wasm_u8x16_add_sat(near, near), wasm_v128_and(wasm_u16x8_shr(far, 1), SPLAT8(127)));
}

INLINE vec
difference_16(vec near, vec far)
{
	return wasm_i16x8_add(wasm_i16x8_add(near, near), wasm_u16x8_shr(far, 1));
}

/* A signed number divided by 8, and rounded down */
INLINE vec
eighth(vec x)
{
	const vec all = wasm_v128_and(wasm_u16x8_shr(wasm_v128_xor(x, SPLAT8(-128)), 3), SPLAT8(31));
	return wasm_i8x16_sub(all, SPLAT8(16));
}

/* The filter that changes one or two pixels on each side. x[7] is the first one
 * behind the edge. */
INLINE void
soften_8(vec *x, vec soft, vec chosen, int bits)
{
	(void) bits;
	const vec sign = SPLAT8(-128);
	const vec far_before = wasm_v128_xor(x[5], sign), before = wasm_v128_xor(x[6], sign);
	const vec behind = wasm_v128_xor(x[7], sign), far_behind = wasm_v128_xor(x[8], sign);
	const vec step = wasm_i8x16_sub_sat(behind, before);
	vec change = wasm_v128_andnot(wasm_i8x16_sub_sat(far_before, far_behind), soft);
	change = wasm_i8x16_add_sat(wasm_i8x16_add_sat(wasm_i8x16_add_sat(change, step), step), step);
	change = wasm_v128_and(change, chosen);
	const vec first = eighth(wasm_i8x16_add_sat(change, SPLAT8(4))), second = eighth(wasm_i8x16_add_sat(change, SPLAT8(3)));
	/* (first + 1) >> 1 */
	const vec half = wasm_i8x16_sub(wasm_u8x16_avgr(wasm_v128_xor(first, sign), sign), sign);
	const vec outer = wasm_v128_and(half, soft);
	x[5] = wasm_v128_xor(wasm_i8x16_add_sat(far_before, outer), sign);
	x[6] = wasm_v128_xor(wasm_i8x16_add_sat(before, second), sign);
	x[7] = wasm_v128_xor(wasm_i8x16_sub_sat(behind, first), sign);
	x[8] = wasm_v128_xor(wasm_i8x16_sub_sat(far_behind, outer), sign);
}

INLINE vec
clipped_16(vec x, vec least, vec most)
{
	return wasm_i16x8_min(wasm_i16x8_max(x, least), most);
}

INLINE void
soften_16(vec *x, vec soft, vec chosen, int bits)
{
	const vec least = wasm_i16x8_splat(-(1 << (bits - 1))), most = wasm_i16x8_splat((1 << (bits - 1)) - 1);
	const vec white = wasm_i16x8_splat((1 << bits) - 1), black = SPLAT16(0);
	const vec step = wasm_i16x8_sub(x[7], x[6]);
	vec change = wasm_v128_andnot(clipped_16(wasm_i16x8_sub(x[5], x[8]), least, most), soft);
	change = clipped_16(wasm_i16x8_add(wasm_i16x8_add(change, step), wasm_i16x8_add(step, step)), least, most);
	change = wasm_v128_and(change, chosen);
	const vec first = wasm_i16x8_shr(wasm_i16x8_min(wasm_i16x8_add(change, SPLAT16(4)), most), 3);
	const vec second = wasm_i16x8_shr(wasm_i16x8_min(wasm_i16x8_add(change, SPLAT16(3)), most), 3);
	const vec outer = wasm_v128_and(wasm_i16x8_shr(wasm_i16x8_add(first, SPLAT16(1)), 1), soft);
	x[5] = clipped_16(wasm_i16x8_add(x[5], outer), black, white);
	x[6] = clipped_16(wasm_i16x8_add(x[6], second), black, white);
	x[7] = clipped_16(wasm_i16x8_sub(x[7], first), black, white);
	x[8] = clipped_16(wasm_i16x8_sub(x[8], outer), black, white);
}

/* The mean of the pixels up to n away from each one, with those that are closest
 * to it twice. Beyond n + 1 pixels from the edge, the last one is used again. */
INLINE void
blur_16(const vec *x, vec *out, int n)
{
	const int before = 6 - n, end = 7 + n, twice = n != 3;
	vec sum = n == 6 ? SPLAT16(8) : SPLAT16(4);
#pragma clang loop unroll(full)
	for (int i = -n; i <= n; i++)
		sum = wasm_i16x8_add(sum, x[i <= 0 ? before : before + i]);
	/* Now it belongs to the pixel at `before`. */
#pragma clang loop unroll(full)
	for (int i = before + 1; i < end; i++) {
		sum = wasm_i16x8_add(sum, wasm_i16x8_sub(x[i + n < end ? i + n : end], x[i - n - 1 > before ? i - n - 1 : before]));
		vec all = wasm_i16x8_add(sum, x[i]);
		if (twice)
			all = wasm_i16x8_add(all, wasm_i16x8_add(x[i - 1], x[i + 1]));
		out[i] = n == 6 ? wasm_u16x8_shr(all, 4) : wasm_u16x8_shr(all, 3);
	}
}

INLINE void
blur_8(const vec *x, vec *out, int n)
{
	const vec zero = SPLAT8(0);
	vec low[14], high[14], low_out[14], high_out[14];
#pragma clang loop unroll(full)
	for (int i = 6 - n; i < 8 + n; i++) {
		low[i] = zip_low8(x[i], zero);
		high[i] = zip_high8(x[i], zero);
	}
	blur_16(low, low_out, n);
	blur_16(high, high_out, n);
#pragma clang loop unroll(full)
	for (int i = 7 - n; i < 7 + n; i++)
		out[i] = wasm_u8x16_narrow_i16x8(low_out[i], high_out[i]);
}

/* Eight pixels as lanes with 16 bits */
INLINE vec
eight_8(const uint8_t *p)
{
	return wasm_u16x8_load8x8(p);
}

INLINE vec
eight_16(const uint16_t *p)
{
	return wasm_v128_load(p);
}

/* These also change what is behind the eight pixels, up to a whole vector. */
INLINE void
put_eight_8(uint8_t *p, vec x)
{
	wasm_v128_store(p, wasm_u8x16_narrow_i16x8(x, x));
}

INLINE void
put_eight_16(uint16_t *p, vec x)
{
	wasm_v128_store(p, x);
}

/* The same number in all lanes */
INLINE vec
all_8(int x)
{
	return wasm_i8x16_splat(x);
}

INLINE vec
all_16(int x)
{
	return wasm_i16x8_splat(x);
}

/* Four sums of neighbours */
INLINE vec
add_lanes_8(vec x)
{
	return wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(x));
}

INLINE vec
add_lanes_16(vec x)
{
	return wasm_i32x4_extadd_pairwise_i16x8(x);
}

/* Eight pixels between the ones above and the last one on the left, or between
 * those on both sides, or the mean of both. `down` and `across` say how close
 * they are to the first ones. */
INLINE vec
smooth_eight_8(vec top, vec across, int bottom, int right, int down, int side, int mode)
{
	const vec far = wasm_i16x8_mul(wasm_i16x8_sub(SPLAT16(256), across), wasm_i16x8_splat(right));
	const vec a = wasm_i16x8_add(wasm_i16x8_mul(top, wasm_i16x8_splat(down)), wasm_i16x8_splat((256 - down) * bottom + (mode == SMOOTH ? 255 : 128)));
	const vec b = wasm_i16x8_add(wasm_i16x8_mul(across, wasm_i16x8_splat(side)), mode == SMOOTH ? far : wasm_i16x8_add(far, SPLAT16(128)));
	/* The mean is (a - 255 + b + 256) >> 1, which fits into 16 bits. */
	return wasm_u16x8_shr(mode == SMOOTH ? wasm_u16x8_avgr(a, b) : mode == SMOOTH_V ? a : b, 8);
}

INLINE vec
smooth_eight_16(vec top, vec across, int bottom, int right, int down, int side, int mode)
{
	const vec far = wasm_i16x8_sub(SPLAT16(256), across), last = wasm_i16x8_splat(bottom), half = SPLAT32(128);
	const vec rows = wasm_i32x4_splat((256 - down) << 16 | down), columns = wasm_i32x4_splat(right << 16 | side);
	const vec a = wasm_i32x4_dot_i16x8(zip_low16(top, last), rows), b = wasm_i32x4_dot_i16x8(zip_high16(top, last), rows);
	const vec c = wasm_i32x4_dot_i16x8(zip_low16(across, far), columns), d = wasm_i32x4_dot_i16x8(zip_high16(across, far), columns);
	if (mode == SMOOTH) {
		const vec one = SPLAT32(256);
		return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_add(a, c), one), 9),
			wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_add(b, d), one), 9));
	}
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(mode == SMOOTH_V ? a : c, half), 8),
		wasm_i32x4_shr(wasm_i32x4_add(mode == SMOOTH_V ? b : d, half), 8));
}

/* Eight pixels from seven neighbours. Sums of those with 12 bits need more than
 * 16 bits. */
INLINE vec
filtered(const int16_t *near, const int8_t (*taps)[8], int bits)
{
	vec sum = SPLAT16(8);
	if (bits <= 10) {
		for (int i = 0; i < 7; i++)
			sum = wasm_i16x8_add(sum, wasm_i16x8_mul(wasm_i16x8_splat(near[i]), wasm_i16x8_load8x8(taps[i])));
		sum = wasm_i16x8_shr(sum, 4);
	} else {
		vec low = SPLAT32(8), high = SPLAT32(8);
		for (int i = 0; i < 8; i += 2) {
			const vec pair = wasm_i32x4_splat(near[i + 1] << 16 | near[i]), a = wasm_i16x8_load8x8(taps[i]), b = wasm_i16x8_load8x8(taps[i + 1]);
			low = wasm_i32x4_add(low, wasm_i32x4_dot_i16x8(zip_low16(a, b), pair));
			high = wasm_i32x4_add(high, wasm_i32x4_dot_i16x8(zip_high16(a, b), pair));
		}
		sum = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(low, 4), wasm_i32x4_shr(high, 4));
	}
	return clipped_16(sum, SPLAT16(0), wasm_i16x8_splat((1 << bits) - 1));
}

/* Two rows with 4 pixels */
INLINE void
put_piece_8(uint8_t *p, int stride, vec x)
{
	const vec bytes = wasm_u8x16_narrow_i16x8(x, x);
	wasm_v128_store32_lane(p, bytes, 0);
	wasm_v128_store32_lane(p + stride, bytes, 1);
}

INLINE void
put_piece_16(uint16_t *p, int stride, vec x)
{
	wasm_v128_store64_lane(p, x, 0);
	wasm_v128_store64_lane(p + stride, x, 1);
}

/* Eight pixels of luma, or of means of 2 or 4 of them, times 8. `below` is the
 * distance to the next row, or 0 if only one is needed. */
INLINE vec
eight_of_luma_8(const uint8_t *p, int below, int half)
{
	if (!half)
		return wasm_i16x8_shl(eight_8(p), 3);
	const vec sum = wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p));
	return below ? wasm_i16x8_shl(wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + below))), 1) : wasm_i16x8_shl(sum, 2);
}

INLINE vec
eight_of_luma_16(const uint16_t *p, int below, int half)
{
	if (!half)
		return wasm_i16x8_shl(eight_16(p), 3);
	const vec sum = wasm_i16x8_narrow_i32x4(add_lanes_16(wasm_v128_load(p)), add_lanes_16(wasm_v128_load(p + 8)));
	if (!below)
		return wasm_i16x8_shl(sum, 2);
	return wasm_i16x8_shl(wasm_i16x8_add(sum, wasm_i16x8_narrow_i32x4(add_lanes_16(wasm_v128_load(p + below)), add_lanes_16(wasm_v128_load(p + below + 8)))), 1);
}

/* Up to 8 colors, and the ones that these numbers choose */
INLINE vec
color_table_8(const uint16_t *colors)
{
	return wasm_u8x16_narrow_i16x8(wasm_v128_load(colors), wasm_v128_load(colors));
}

INLINE vec
color_table_16(const uint16_t *colors)
{
	return wasm_v128_load(colors);
}

INLINE vec
look_up_8(vec table, const uint8_t *numbers)
{
	return wasm_i8x16_swizzle(table, wasm_v128_load(numbers));
}

INLINE vec
look_up_16(vec table, const uint8_t *numbers)
{
	/* The places of both bytes of each color */
	return wasm_i8x16_swizzle(table, wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_load8x8(numbers), SPLAT16(0x0202)), SPLAT16(0x0100)));
}

/* The mean of pixels and the ones on their right and below them, if `right` and
 * `below` aren't 0. */
INLINE vec
mean_of_four_16(const uint16_t *p, int right, int below)
{
	const vec sum = wasm_i16x8_add(wasm_v128_load(p), wasm_v128_load(p + right));
	return wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(sum, SPLAT16(2)), wasm_i16x8_add(wasm_v128_load(p + below), wasm_v128_load(p + below + right))), 2);
}

INLINE vec
mean_of_four_8(const uint8_t *p, int right, int below)
{
	const vec a = wasm_v128_load(p);
	if (!right || !below)
		return wasm_u8x16_avgr(a, wasm_v128_load(p + right + below));
	const vec b = wasm_v128_load(p + 1), c = wasm_v128_load(p + below), d = wasm_v128_load(p + below + 1), zero = SPLAT8(0), two = SPLAT16(2);
	const vec low = wasm_i16x8_add(wasm_i16x8_add(zip_low8(a, zero), zip_low8(b, zero)), wasm_i16x8_add(zip_low8(c, zero), zip_low8(d, zero)));
	const vec high = wasm_i16x8_add(wasm_i16x8_add(zip_high8(a, zero), zip_high8(b, zero)), wasm_i16x8_add(zip_high8(c, zero), zip_high8(d, zero)));
	return wasm_u8x16_narrow_i16x8(wasm_u16x8_shr(wasm_i16x8_add(low, two), 2), wasm_u16x8_shr(wasm_i16x8_add(high, two), 2));
}

/* Rows become columns. */
INLINE void
turn_eight(vec *x)
{
	const vec a = zip_low16(x[0], x[1]), b = zip_high16(x[0], x[1]), c = zip_low16(x[2], x[3]), d = zip_high16(x[2], x[3]);
	const vec e = zip_low16(x[4], x[5]), f = zip_high16(x[4], x[5]), g = zip_low16(x[6], x[7]), h = zip_high16(x[6], x[7]);
	const vec i = zip_low32(a, c), j = zip_high32(a, c), k = zip_low32(b, d), l = zip_high32(b, d);
	const vec m = zip_low32(e, g), n = zip_high32(e, g), o = zip_low32(f, h), p = zip_high32(f, h);
	x[0] = low_halves(i, m);
	x[1] = high_halves(i, m);
	x[2] = low_halves(j, n);
	x[3] = high_halves(j, n);
	x[4] = low_halves(k, o);
	x[5] = high_halves(k, o);
	x[6] = low_halves(l, p);
	x[7] = high_halves(l, p);
}

INLINE vec
least_8(vec a, vec b)
{
	return wasm_u8x16_min(a, b);
}

INLINE vec
least_16(vec a, vec b)
{
	return wasm_i16x8_min(a, b);
}

/* ---- The filter against ringing ---- */

/* Adds the difference to a neighbour, if it's small: it counts as at most `strength`, and less if it's large. */
INLINE vec
add_weak_8(vec sum, vec there, vec own, vec strength, int shift)
{
	const vec up = wasm_u8x16_sub_sat(there, own), down = wasm_u8x16_sub_sat(own, there);
	const vec most = wasm_u8x16_sub_sat(strength, wasm_u8x16_shr(wasm_v128_or(up, down), shift));
	return wasm_i8x16_sub(wasm_i8x16_add(sum, wasm_u8x16_min(up, most)), wasm_u8x16_min(down, most));
}

INLINE vec
add_weak_16(vec sum, vec there, vec own, vec strength, int shift)
{
	const vec up = wasm_u16x8_sub_sat(there, own), down = wasm_u16x8_sub_sat(own, there);
	const vec most = wasm_u16x8_sub_sat(strength, wasm_u16x8_shr(wasm_v128_or(up, down), shift));
	return wasm_i16x8_sub(wasm_i16x8_add(sum, wasm_i16x8_min(up, most)), wasm_i16x8_min(down, most));
}

/* The sums are about near and far neighbours in the direction, and near and far ones across it. A sixteenth of all of them
 * with their weights is rounded to the nearest number, and halves towards 0. */
INLINE vec
sixteenth(vec sum)
{
	return wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_add(sum, SPLAT16(8)), wasm_i16x8_shr(sum, 15)), 4);
}

INLINE vec
add_sixteenth_8(vec own, const vec *sums, int odd)
{
	const vec along = wasm_i16x8_splat(odd ? 0x0303 : 0x0204), across = SPLAT16(0x0102), sign = SPLAT8(-128);
	const vec low = wasm_i16x8_add(wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_low8(sums[0], sums[1]), along),
		wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_low8(sums[2], sums[3]), across));
	const vec high = wasm_i16x8_add(wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_high8(sums[0], sums[1]), along),
		wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_high8(sums[2], sums[3]), across));
	const vec change = wasm_i8x16_narrow_i16x8(sixteenth(low), sixteenth(high));
	return wasm_v128_xor(wasm_i8x16_add_sat(wasm_v128_xor(own, sign), change), sign);
}

INLINE vec
add_sixteenth_16(vec own, const vec *sums, int odd)
{
	const vec along = wasm_i16x8_add(wasm_i16x8_mul(sums[0], wasm_i16x8_splat(odd ? 3 : 4)), wasm_i16x8_mul(sums[1], wasm_i16x8_splat(odd ? 3 : 2)));
	return wasm_i16x8_add(own, sixteenth(wasm_i16x8_add(along, wasm_i16x8_add(wasm_i16x8_add(sums[2], sums[2]), sums[3]))));
}

/* The sums of the pixels in lines, as squares for each number of pixels. 840 can be divided by all these numbers. */
#define LINE_COSTS(...) ({ static const int32_t t_[4] __attribute__((aligned(16))) = { __VA_ARGS__ }; kept(t_); })
#define behind(x, y, n) wasm_i8x16_shuffle(x, y, n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8, n + 9, n + 10, n + 11, n + 12, n + 13, n + 14, n + 15)
/* Lanes that move n places up, and those that leave the vector */
#define up_lanes(x, n) behind(zero, x, 16 - 2 * (n))
#define over_lanes(x, n) behind(x, zero, 16 - 2 * (n))

/* 15 lines with 1 to 8 pixels, for rows that begin one place further each time. The sums of the last lines are in b. */
INLINE vec
cost_of_corners(const vec *rows, int turned)
{
	const vec zero = SPLAT8(0);
	vec a = rows[turned ? 7 : 0], b = zero;
#define ADD_ROW(i) ({ const vec r_ = rows[turned ? 7 - i : i]; a = wasm_i16x8_add(a, up_lanes(r_, i)); b = wasm_i16x8_add(b, over_lanes(r_, i)); })
	ADD_ROW(1);
	ADD_ROW(2);
	ADD_ROW(3);
	ADD_ROW(4);
	ADD_ROW(5);
	ADD_ROW(6);
	ADD_ROW(7);
#undef ADD_ROW
	/* The last line has as many pixels as the first one, and so on. */
	b = wasm_i16x8_shuffle(b, b, 6, 5, 4, 3, 2, 1, 0, 7);
	const vec few = zip_low16(a, b), many = zip_high16(a, b);
	return wasm_i32x4_add(wasm_i32x4_mul(wasm_i32x4_dot_i16x8(few, few), LINE_COSTS(840, 420, 280, 210)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(many, many), LINE_COSTS(168, 140, 120, 105)));
}

/* 11 lines with 2 to 8 pixels, for pairs of rows */
INLINE vec
cost_of_steep(vec first, vec second, vec third, vec fourth)
{
	const vec zero = SPLAT8(0);
	const vec a = wasm_i16x8_add(wasm_i16x8_add(first, up_lanes(second, 1)), wasm_i16x8_add(up_lanes(third, 2), up_lanes(fourth, 3)));
	vec b = wasm_i16x8_add(over_lanes(second, 1), wasm_i16x8_add(over_lanes(third, 2), over_lanes(fourth, 3)));
	b = wasm_i16x8_shuffle(b, b, 2, 1, 0, 3, 4, 5, 6, 7);
	const vec few = zip_low16(a, b), many = zip_high16(a, zero);
	return wasm_i32x4_add(wasm_i32x4_mul(wasm_i32x4_dot_i16x8(few, few), LINE_COSTS(420, 210, 140, 105)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(many, many), LINE_COSTS(105, 105, 105, 105)));
}

/* The costs of three directions that are more vertical than horizontal: steep to the left, straight, and steep to the right */
INLINE void
steep_costs(const vec *rows, vec *out)
{
	const vec a = wasm_i16x8_add(rows[0], rows[1]), b = wasm_i16x8_add(rows[2], rows[3]), c = wasm_i16x8_add(rows[4], rows[5]), d = wasm_i16x8_add(rows[6], rows[7]);
	const vec all = wasm_i16x8_add(wasm_i16x8_add(a, b), wasm_i16x8_add(c, d));
	out[0] = cost_of_steep(d, c, b, a);
	out[1] = wasm_i32x4_mul(wasm_i32x4_dot_i16x8(all, all), LINE_COSTS(105, 105, 105, 105));
	out[2] = cost_of_steep(a, b, c, d);
}

/* The sums of four vectors */
INLINE vec
four_sums(vec a, vec b, vec c, vec d)
{
	const vec e = wasm_i32x4_add(zip_low32(a, b), zip_high32(a, b)), f = wasm_i32x4_add(zip_low32(c, d), zip_high32(c, d));
	return wasm_i32x4_add(low_halves(e, f), high_halves(e, f));
}

/* The first of the directions of 8 rows in which pixels differ the least, and how much more they do across it */
static inline int
best_direction(vec *rows, int *clear)
{
	/* In the order of the specification. 1 to 3 are those of 7 to 5 after rows became columns. */
	vec costs[8];
	costs[0] = cost_of_corners(rows, 0);
	costs[4] = cost_of_corners(rows, 1);
	steep_costs(rows, costs + 5);
	turn_eight(rows);
	vec turned[3];
	steep_costs(rows, turned);
	costs[1] = turned[2];
	costs[2] = turned[1];
	costs[3] = turned[0];
	const vec low = four_sums(costs[0], costs[1], costs[2], costs[3]), high = four_sums(costs[4], costs[5], costs[6], costs[7]);
	const vec half = wasm_i32x4_max(low, high), quarter = wasm_i32x4_max(half, swap_halves(half));
	const vec most = wasm_i32x4_max(quarter, wasm_i32x4_shuffle(quarter, quarter, 1, 0, 3, 2));
	const vec same = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(low, most), wasm_i32x4_eq(high, most));
	const int best = __builtin_ctz(wasm_i16x8_bitmask(same));
	int32_t all[8];
	wasm_v128_store(all, low);
	wasm_v128_store(all + 4, high);
	*clear = (all[best] - all[(best + 4) & 7]) >> 10;
	return best;
}

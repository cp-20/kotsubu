/* Pixels from the sums of colors, or of colors times alpha */
#pragma once
#include "simd.h"

/* Converts sums of products to pixels. */
typedef struct {
	vec scale, full, zero, round, low;
} Finish;

#define FINISH(factor) { \
	.scale = wasm_f32x4_splat(factor), \
	.full = SPLATF(255), \
	.zero = wasm_i32x4_const(0, 0, 0, 0), \
	.round = SPLATF(3 << 22), /* leaves the rounded number in the low bits */ \
	.low = SPLAT32(0xffff), \
}

INLINE vec
opaque_pixel(vec sums, const Finish *k)
{
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sums), k->scale), k->round), k->low);
}

INLINE vec
narrow_pixels(vec a, vec b, vec c, vec d)
{
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d));
}

/* The nearest numbers in the low bits. Those to clip can be outside of 0 to 255. */
INLINE vec
rounded(vec v, const Finish *k, int clip)
{
	return wasm_f32x4_add(clip ? wasm_f32x4_pmin(k->full, wasm_f32x4_pmax(k->zero, v)) : v, k->round);
}

/* Four pixels from sums of colors times alpha. This divides the colors by the share of what is not
 * transparent, all four at once because a division takes long. A transparent pixel has no color: its quotients
 * are infinite or not a number. If all weights are positive, no sum of colors is larger than that of alpha, and
 * nothing has to be clipped. */
INLINE vec
clear_pixels(vec a, vec b, vec c, vec d, const Finish *k, int clip)
{
	const vec shares = high_halves(zip_high32(a, b), zip_high32(c, d));
	/* Transparent pixels are often next to each other. */
	if (!wasm_v128_any_true(shares))
		return shares;
	const vec sums = wasm_f32x4_convert_i32x4(shares);
	const vec inverse = wasm_f32x4_div(k->full, sums), alpha = wasm_i32x4_shl(rounded(wasm_f32x4_mul(sums, k->scale), k, clip), 24);
#define COLORS(v, i) wasm_v128_and(rounded(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(v), wasm_i32x4_shuffle(inverse, inverse, i, i, i, i)), k, clip), k->low)
	const vec colors = narrow_pixels(COLORS(a, 0), COLORS(b, 1), COLORS(c, 2), COLORS(d, 3));
#undef COLORS
	const vec without = wasm_v128_or(wasm_i32x4_eq(alpha, wasm_i32x4_const(0, 0, 0, 0)), SPLAT32(0xff000000));
	return wasm_v128_or(wasm_v128_andnot(colors, without), alpha);
}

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

/* Divides the colors by the share of what is not transparent. Without any,
 * the quotient is not a number or infinite, and clear_hidden() removes it. */
INLINE vec
clear_pixel(vec sums, const Finish *k)
{
	const vec f = wasm_f32x4_convert_i32x4(sums);
	const vec inverse = wasm_f32x4_div(k->full, wasm_i32x4_shuffle(f, f, 3, 3, 3, 3));
	const vec v = wasm_f32x4_mul(f, wasm_i32x4_shuffle(inverse, k->scale, 0, 1, 2, 7));
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_pmin(k->full, wasm_f32x4_pmax(k->zero, v)), k->round), k->low);
}

INLINE vec
narrow_pixels(vec a, vec b, vec c, vec d)
{
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d));
}

/* A transparent pixel has no color. */
INLINE vec
clear_hidden(vec pixels)
{
	return wasm_v128_andnot(pixels, wasm_i32x4_eq(wasm_u32x4_shr(pixels, 24), wasm_i32x4_const(0, 0, 0, 0)));
}

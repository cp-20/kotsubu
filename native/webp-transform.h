/* The inverse transforms for libwebp's decoder of lossy pictures, included by
 * its frame_dec.c. The library's own ones for SIMD have 16 bits for all sums,
 * which isn't enough for some valid files. They also need the high halves of
 * products, and WebAssembly has no instruction for these. */
#pragma once
#include "vp8/inverse.h"

/* 4 x 4 pixels. Rows are BPS bytes apart in the decoder. */
INLINE vec
load_block(const uint8_t *p)
{
	const vec one = wasm_v128_load32_zero(p), two = wasm_v128_load32_lane(p + BPS, one, 1);
	return wasm_v128_load32_lane(p + 3 * BPS, wasm_v128_load32_lane(p + 2 * BPS, two, 2), 3);
}

INLINE void
store_block(uint8_t *p, vec v)
{
	wasm_v128_store32_lane(p, v, 0);
	wasm_v128_store32_lane(p + BPS, v, 1);
	wasm_v128_store32_lane(p + 2 * BPS, v, 2);
	wasm_v128_store32_lane(p + 3 * BPS, v, 3);
}

/* Add what 16 coefficients stand for to predicted pixels. */
STEP void
add_block(const int16_t *in, uint8_t *to)
{
	const vec turned = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const vec columns = wasm_i8x16_swizzle(load_block(to), turned);
	const vec a = wasm_v128_load(in), b = wasm_v128_load(in + 8);
	const vec sum = reconstruct(zip_low16(a, swap_halves(a)), zip_low16(b, swap_halves(b)),
		wasm_u16x8_extend_low_u8x16(columns), wasm_u16x8_extend_high_u8x16(columns));
	store_block(to, wasm_i8x16_swizzle(sum, turned));
}

/* The same if all coefficients behind the first one are zero */
STEP void
add_constant(const int16_t *in, uint8_t *to)
{
	const vec rows = load_block(to), change = wasm_i16x8_splat((*in + 4) >> 3);
	store_block(to, wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(rows), change),
		wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(rows), change)));
}

/* One pixel in front of another. Both have straight alpha in their highest byte.
 * The three colors may have any order. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "simd.h"

/* Every number of the result is the nearest one to the exact mixture. So a
 * color in front of itself stays the same, however many frames do that. */
static inline uint32_t
over(uint32_t top, uint32_t below)
PROMISE(
	needs(1)
	writes()
)
{
	const uint32_t alpha = top >> 24, behind = below >> 24, open = 255 - alpha, two = 0xff00ff;
	if (alpha == 0 || behind == 0)
		return alpha ? top : below;
	if (behind == 255) {
		/* Two colors at a time. For x up to 255 * 255, (x + 128) * 257 >> 16 is
		 * the nearest number to x / 255. */
		uint32_t outer = (top & two) * alpha + (below & two) * open + 0x800080;
		uint32_t inner = (top >> 8 & 255) * alpha + (below >> 8 & 255) * open + 128;
		outer = (outer + (outer >> 8 & two)) >> 8 & two;
		inner = (inner + (inner >> 8)) >> 8;
		return 0xff000000 | outer | inner << 8;
	}
	/* A quotient with a half more above is never so close to a whole number that
	 * the rounded reciprocal matters. */
	const uint32_t rest = behind * open, sum = alpha * 255 + rest;
	const double one = 1. / sum, half = sum / 2 + 0.5;
#define MIXED(shift) ((uint32_t) (((top >> shift & 255) * alpha * 255 + (below >> shift & 255) * rest + half) * one) << shift)
	return (sum + 127) / 255 << 24 | MIXED(16) | MIXED(8) | MIXED(0);
#undef MIXED
}

/* The same for four pixels. All steps for the colors are exact: the numbers are whole and below 2^24, up to the quotient. With dividends below
 * 2^24 and divisors below 2^16, that never rounds up to the next whole number. */
INLINE vec
over_four(vec top, vec below)
PROMISE(
	needs(1)
	writes()
)
{
	const vec low = SPLAT32(255), full = SPLAT32(0xff000000), full16 = SPLAT16(255), half16 = SPLAT16(128);
	const vec alpha = wasm_u32x4_shr(top, 24), behind = wasm_u32x4_shr(below, 24);
	if (wasm_i32x4_all_true(wasm_i32x4_eq(behind, low))) {
		const vec alphas = wasm_v128_or(alpha, wasm_i32x4_shl(alpha, 16));
		const vec first = wasm_i32x4_shuffle(alphas, alphas, 0, 0, 1, 1), second = wasm_i32x4_shuffle(alphas, alphas, 2, 2, 3, 3);
		vec left = wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(top), first), right = wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(top), second);
		left = wasm_i16x8_add(wasm_i16x8_add(left, half16), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(below), wasm_i16x8_sub(full16, first)));
		right = wasm_i16x8_add(wasm_i16x8_add(right, half16), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(below), wasm_i16x8_sub(full16, second)));
		left = wasm_u16x8_shr(wasm_i16x8_add(left, wasm_u16x8_shr(left, 8)), 8);
		right = wasm_u16x8_shr(wasm_i16x8_add(right, wasm_u16x8_shr(right, 8)), 8);
		return wasm_v128_or(wasm_u8x16_narrow_i16x8(left, right), full);
	}
	const vec own = wasm_i32x4_sub(wasm_i32x4_shl(alpha, 8), alpha), rest = wasm_i32x4_mul(behind, wasm_i32x4_sub(low, alpha)), sum = wasm_i32x4_add(own, rest);
	const vec times = wasm_f32x4_convert_i32x4(own), others = wasm_f32x4_convert_i32x4(rest), all = wasm_f32x4_convert_i32x4(sum);
	const vec half = wasm_f32x4_convert_i32x4(wasm_u32x4_shr(sum, 1)), more = wasm_i32x4_add(sum, SPLAT32(128));
	vec mixed = wasm_i32x4_shl(wasm_u32x4_shr(wasm_i32x4_add(more, wasm_u32x4_shr(more, 8)), 8), 24);
#define MIXED(shift) wasm_i32x4_shl(wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_div(wasm_f32x4_add(half, wasm_f32x4_add( \
	wasm_f32x4_mul(times, wasm_f32x4_convert_i32x4(wasm_v128_and(wasm_u32x4_shr(top, shift), low))), \
	wasm_f32x4_mul(others, wasm_f32x4_convert_i32x4(wasm_v128_and(wasm_u32x4_shr(below, shift), low))))), all)), shift)
	mixed = wasm_v128_or(wasm_v128_or(mixed, MIXED(16)), wasm_v128_or(MIXED(8), MIXED(0)));
#undef MIXED
	/* Without any alpha on one side, the other one stays as it is. */
	mixed = wasm_v128_bitselect(top, mixed, wasm_i32x4_eq(behind, SPLAT32(0)));
	return wasm_v128_bitselect(below, mixed, wasm_i32x4_eq(alpha, SPLAT32(0)));
}

/* AC refinement of a progressive JPEG visits coefficients in zigzag
 * order. Build a single bitset before modifying the block. The decoder
 * only advances, so a newly inserted coefficient cannot be visited again.
 * Bit zero (DC) never participates. Each pair of narrowed rows holds
 * 16 coefficients in raster order. The four output vectors rearrange
 * them into groups of 16 consecutive zigzag positions.
 */
#pragma once
#include <stdint.h>
#include <wasm_simd128.h>

// The sign and magnitude do not matter here. Saturating narrowing
// preserves the distinction between zero and nonzero.
static inline uint64_t
nonzero_ac_mask(const JCOEF *block)
{
	_Static_assert(sizeof(JCOEF) == 2, "expected 16-bit JPEG coefficients");
	const v128_t zero = wasm_i8x16_splat(0);
	const v128_t x0 = wasm_i8x16_narrow_i16x8(wasm_v128_load(block + 0),
		wasm_v128_load(block + 8));
	const v128_t x1 = wasm_i8x16_narrow_i16x8(wasm_v128_load(block + 16),
		wasm_v128_load(block + 24));
	const v128_t x2 = wasm_i8x16_narrow_i16x8(wasm_v128_load(block + 32),
		wasm_v128_load(block + 40));
	const v128_t x3 = wasm_i8x16_narrow_i16x8(wasm_v128_load(block + 48),
		wasm_v128_load(block + 56));
	if (!wasm_v128_any_true(wasm_v128_or(
			wasm_v128_or(wasm_i8x16_replace_lane(x0, 0, 0), x1),
			wasm_v128_or(x2, x3))))
		return 0;
	const v128_t lo0 = wasm_i8x16_shuffle(x0, x1,
		0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 0, 25, 18, 11, 4, 5);
	const v128_t out0 = wasm_i8x16_shuffle(lo0, x2,
		0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 11, 12, 13, 14, 15);
	const v128_t lo1 = wasm_i8x16_shuffle(x0, x1,
		12, 19, 26, 0, 0, 0, 0, 0, 27, 20, 13, 6, 7, 14, 21, 28);
	const v128_t hi1 = wasm_i8x16_shuffle(x2, x3,
		0, 0, 0, 1, 8, 16, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0);
	const v128_t out1 = wasm_i8x16_shuffle(lo1, hi1,
		0, 1, 2, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15);
	const v128_t lo2 = wasm_i8x16_shuffle(x0, x1,
		0, 0, 0, 0, 0, 0, 0, 0, 29, 22, 15, 23, 30, 0, 0, 0);
	const v128_t hi2 = wasm_i8x16_shuffle(x2, x3,
		3, 10, 17, 24, 25, 18, 11, 4, 0, 0, 0, 0, 0, 5, 12, 19);
	const v128_t out2 = wasm_i8x16_shuffle(lo2, hi2,
		16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 29, 30, 31);
	const v128_t hi3 = wasm_i8x16_shuffle(x2, x3,
		26, 27, 20, 13, 6, 0, 7, 14, 21, 28, 29, 22, 15, 23, 30, 31);
	const v128_t out3 = wasm_i8x16_shuffle(x1, hi3,
		16, 17, 18, 19, 20, 15, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
	return ~UINT64_C(1) & ~((uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(out0, zero)) | ((uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(out1, zero)) << 16) | ((uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(out2, zero)) << 32) | ((uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(out3, zero)) << 48));
}

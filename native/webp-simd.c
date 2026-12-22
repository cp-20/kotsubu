/* Specialise libwebp 1.6.0's hot encoder loop for the target we ship.
 * Compile in place of libwebp's quant_enc.o. Keeping these calls direct
 * lets LLVM fuse loads and avoid dispatch through the Wasm function table.
 * The rest of the codec retains libwebp's normal DSP dispatch.
 */
#include <wasm_simd128.h>
#include "src/dsp/dsp.h"
#include "src/enc/vp8i_enc.h"

static inline v128_t
quantize_eight(int16_t *in, const VP8Matrix *matrix, int i)
{
	v128_t x = wasm_v128_load(in + i);
	v128_t coeff = wasm_i16x8_add(wasm_i16x8_abs(x),
		wasm_v128_load(matrix->sharpen + i));
	v128_t scale = wasm_v128_load(matrix->iq + i);
	/* zthresh is the last input for which (coeff * iq + bias) >> QFIX
	 * is zero. The unsigned widening multiply handles all 16 bits of iq.
	 */
	v128_t lo = wasm_u32x4_extmul_low_u16x8(coeff, scale);
	v128_t hi = wasm_u32x4_extmul_high_u16x8(coeff, scale);
	lo = wasm_u32x4_shr(wasm_i32x4_add(lo, wasm_v128_load(matrix->bias + i)), QFIX);
	hi = wasm_u32x4_shr(wasm_i32x4_add(hi, wasm_v128_load(matrix->bias + i + 4)), QFIX);
	v128_t level = wasm_i16x8_min(wasm_i16x8_narrow_i32x4(lo, hi),
		wasm_i16x8_splat(MAX_LEVEL));
	v128_t sign = wasm_i16x8_shr(x, 15);
	level = wasm_i16x8_sub(wasm_v128_xor(level, sign), sign);
	wasm_v128_store(in + i, wasm_i16x8_mul(level, wasm_v128_load(matrix->q + i)));
	return level;
}

static inline int
quantize_block(int16_t *in, int16_t *out, const VP8Matrix *matrix)
{
	v128_t a = quantize_eight(in, matrix, 0);
	v128_t b = quantize_eight(in, matrix, 8);
	wasm_v128_store(out, wasm_i16x8_shuffle(a, b, 0, 1, 4, 8, 5, 2, 3, 6));
	wasm_v128_store(out + 8, wasm_i16x8_shuffle(a, b, 9, 12, 13, 10, 7, 11, 14, 15));
	return wasm_v128_any_true(wasm_v128_or(a, b));
}

static inline int
quantize_pair(int16_t *in, int16_t *out, const VP8Matrix *matrix)
{
	int first = quantize_block(in, out, matrix);
	return first | (quantize_block(in + 16, out + 16, matrix) << 1);
}

#define VP8EncQuantizeBlock quantize_block
#define VP8EncQuantize2Blocks quantize_pair

static inline v128_t
load_4x4(const uint8_t *p)
{
	v128_t rows = wasm_v128_load32_zero(p);
	rows = wasm_v128_load32_lane(p + BPS, rows, 1);
	rows = wasm_v128_load32_lane(p + 2 * BPS, rows, 2);
	return wasm_v128_load32_lane(p + 3 * BPS, rows, 3);
}

static inline int
horizontal_sum(v128_t v)
{
	v = wasm_i32x4_add(v, wasm_i32x4_shuffle(v, v, 2, 3, 0, 1));
	v = wasm_i32x4_add(v, wasm_i32x4_shuffle(v, v, 1, 0, 3, 2));
	return wasm_i32x4_extract_lane(v, 0);
}

static inline int
error_4x4(const uint8_t *src, const uint8_t *ref)
{
	v128_t a = load_4x4(src);
	v128_t b = load_4x4(ref);
	v128_t lo = wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(a),
		wasm_u16x8_extend_low_u8x16(b));
	v128_t hi = wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(a),
		wasm_u16x8_extend_high_u8x16(b));
	return horizontal_sum(wasm_i32x4_add(wasm_i32x4_dot_i16x8(lo, lo),
		wasm_i32x4_dot_i16x8(hi, hi)));
}

#define VP8SSE4x4 error_4x4

#include "src/enc/quant_enc.c"

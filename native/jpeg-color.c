/* Specialise libjpeg-turbo's scanline colour conversion for 8-bit BGRA.
 * Keep upsampling and the other colour spaces in the JPEG decoder.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#define JPEG_INTERNALS
#include <jpeglib.h>
#include <wasm_simd128.h>

#if LIBJPEG_TURBO_VERSION_NUMBER != 3001003
#error "Check the internal colour converter interface before updating libjpeg-turbo"
#endif

static inline uint8_t
limit_byte(int v)
{
	return v < 0 ? 0 : v > 255 ? 255 : (uint8_t) v;
}

static inline v128_t
green(v128_t pairs)
{
	const v128_t weights = wasm_i16x8_const(-11277, 9367, -11277, 9367,
		-11277, 9367, -11277, 9367);
	v128_t sum = wasm_i32x4_dot_i16x8(pairs, weights);
	return wasm_i32x4_shr(wasm_i32x4_add(sum, wasm_i32x4_splat(16384)), 15);
}

static void
ycc_to_bgra(uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v,
	unsigned width)
{
	const v128_t bias = wasm_i16x8_splat(128);
	unsigned i = 0;
	for (; i + 8 <= width; i += 8) {
		v128_t luma = wasm_u16x8_load8x8(y + i);
		v128_t cb = wasm_i16x8_sub(wasm_u16x8_load8x8(u + i), bias);
		v128_t cr = wasm_i16x8_sub(wasm_u16x8_load8x8(v + i), bias);

		/* Subtract integer parts before multiplying. The blue and
		 * green residuals are exact Q15. For red, rounding 26345/2
		 * up to 13173 gives identical rounded products for all
		 * cr in [-128,127]. test-color.c checks the entire domain.
		 */
		v128_t b = wasm_i16x8_add(wasm_i16x8_add(luma, wasm_i16x8_shl(cb, 1)),
			wasm_i16x8_q15mulr_sat(cb, wasm_i16x8_splat(-7471)));
		v128_t r = wasm_i16x8_add(wasm_i16x8_add(luma, cr),
			wasm_i16x8_q15mulr_sat(cr, wasm_i16x8_splat(13173)));
		v128_t gl = green(wasm_i16x8_shuffle(cb, cr, 0, 8, 1, 9, 2, 10, 3, 11));
		v128_t gh = green(wasm_i16x8_shuffle(cb, cr, 4, 12, 5, 13, 6, 14, 7, 15));
		v128_t g = wasm_i16x8_add(wasm_i16x8_sub(luma, cr),
			wasm_i16x8_narrow_i32x4(gl, gh));
		v128_t br = wasm_u8x16_narrow_i16x8(b, r);
		v128_t ga = wasm_u8x16_narrow_i16x8(g, wasm_i16x8_splat(255));
		wasm_v128_store(out + 4 * i, wasm_i8x16_shuffle(br, ga, 0, 16, 8, 24,
			1, 17, 9, 25, 2, 18, 10, 26, 3, 19, 11, 27));
		wasm_v128_store(out + 4 * i + 16, wasm_i8x16_shuffle(br, ga, 4, 20, 12, 28,
			5, 21, 13, 29, 6, 22, 14, 30, 7, 23, 15, 31));
	}
	for (; i < width; i++) {
		int cb = u[i] - 128, cr = v[i] - 128;
		out[4 * i] = limit_byte(y[i] + ((116130 * cb + 32768) >> 16));
		out[4 * i + 1] = limit_byte(y[i] + ((-22554 * cb - 46802 * cr + 32768) >> 16));
		out[4 * i + 2] = limit_byte(y[i] + ((91881 * cr + 32768) >> 16));
		out[4 * i + 3] = 255;
	}
}

static void
convert_rows(j_decompress_ptr c, JSAMPIMAGE planes, JDIMENSION row,
	JSAMPARRAY dst, int rows)
{
	for (int j = 0; j < rows; j++, row++)
		ycc_to_bgra(dst[j], planes[0][row], planes[1][row], planes[2][row],
			c->output_width);
}

void
use_jpeg_simd(j_decompress_ptr c)
{
	if (c->cconvert && c->data_precision == 8 && c->jpeg_color_space == JCS_YCbCr &&
		c->out_color_space == JCS_EXT_BGRA && c->output_components == 4)
		c->cconvert->color_convert = convert_rows;
}

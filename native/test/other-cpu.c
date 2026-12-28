/* The JPEG writer on a CPU which returns nonsense wherever the specification
 * of relaxed SIMD leaves a choice. jpeg-writer.c compares its files with those
 * of the usual one, so no byte can depend on such a result. */
#include <wasm_simd128.h>

#define EACH(n, part, value) ({ union { v128_t v; part l[n]; } r_; for (int i = 0; i < n; i++) r_.l[i] = (value); r_.v; })
#define LANE(v, part, i) (((union { v128_t all; part l[16 / sizeof(part)]; }) { v }).l[i])

/* The choice is about -32768 * -32768. */
static v128_t
other_q15mulr(v128_t a, v128_t b)
{
	return EACH(8, int16_t, LANE(a, int16_t, i) == -32768 && LANE(b, int16_t, i) == -32768 ? 0x1234
		: (LANE(a, int16_t, i) * LANE(b, int16_t, i) + 16384) >> 15);
}

/* About places from 16 to 127 */
static v128_t
other_swizzle(v128_t a, v128_t from)
{
	return EACH(16, uint8_t, LANE(from, uint8_t, i) < 16 ? LANE(a, uint8_t, LANE(from, uint8_t, i)) : LANE(from, uint8_t, i) < 128 ? 0xa5 : 0);
}

/* About lanes of the mask with different bits */
static v128_t
other_laneselect(v128_t a, v128_t b, v128_t mask)
{
	return EACH(8, uint16_t, LANE(mask, uint16_t, i) == 0xffff ? LANE(a, uint16_t, i) : LANE(mask, uint16_t, i) ? 0x5a5a : LANE(b, uint16_t, i));
}

/* About bytes of b above 127, and sums that don't fit */
static v128_t
other_dot(v128_t a, v128_t b)
{
	return EACH(8, int16_t, ({
		const int c = LANE(b, uint8_t, 2 * i), d = LANE(b, uint8_t, 2 * i + 1), sum = LANE(a, int8_t, 2 * i) * c + LANE(a, int8_t, 2 * i + 1) * d;
		(int16_t) (c > 127 || d > 127 || sum > 32767 || sum < -32768 ? 0x7531 : sum);
	}));
}

#define wasm_i16x8_relaxed_q15mulr other_q15mulr
#define wasm_i8x16_relaxed_swizzle other_swizzle
#define wasm_i16x8_relaxed_laneselect other_laneselect
#define wasm_i16x8_relaxed_dot_i8x16_i7x16 other_dot
#define jpeg_write other_jpeg_write
#define jpeg_write_planes other_jpeg_write_planes
#include "../jpeg-writer.c"
#include "jpeg-behind.h"
int
jpeg_behind(const uint8_t *samples, const int8_t *beyond, int quality, int8_t *behind)
{
	return block_behind(samples, beyond, SIDE, quality, behind);
}

/* All samples of these pixels, in planes with complete MCUs, and how far each one of brightness should be behind white or black */
void
jpeg_samples(const JpegSettings *s, uint8_t *pixels, uint8_t *const planes[COMPONENTS], int8_t *beyond)
{
	Writer *const w = new_writer(s, pixels, NULL);
	if (!w)
		return;
	for (int row = 0; row < w->rows; row++) {
		fill_strip(w, row);
		for (int c = 0; c < COMPONENTS; c++) {
			const size_t size = SIDE * (c ? 1 : w->per) * w->stride[c];
			memcpy(planes[c] + row * size, w->strip[c], size);
			if (!c && beyond && w->per == 2)
				for (size_t i = 0; i < size; i++)
					beyond[row * size + i] = ANY_BEYOND(w)[i % w->stride[0] / 16] ? BEYOND(w)[i] : 0;
		}
	}
	drop_writer(w);
}

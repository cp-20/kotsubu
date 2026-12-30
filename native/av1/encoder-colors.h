/* From RGBA pixels to the planes of a superblock */
#pragma once
#include "encoder.h"
#include "encoder-pixels.h"

/* The brightness and the two differences of colors from it, as in BT.601, for 8
 * pixels. All numbers have 7 bits for fractions. */
INLINE void
planes_of_colors(vec a, vec b, uint8_t *const to[PLANES])
{
	const vec mask = SPLAT32(255 << 7), half = SPLAT16(64), gray = SPLAT16((128 << 7) + 64);
	const vec red = wasm_i16x8_narrow_i32x4(wasm_v128_and(wasm_i32x4_shl(a, 7), mask), wasm_v128_and(wasm_i32x4_shl(b, 7), mask));
	const vec green = wasm_i16x8_narrow_i32x4(wasm_v128_and(wasm_u32x4_shr(a, 1), mask), wasm_v128_and(wasm_u32x4_shr(b, 1), mask));
	const vec blue = wasm_i16x8_narrow_i32x4(wasm_v128_and(wasm_u32x4_shr(a, 9), mask), wasm_v128_and(wasm_u32x4_shr(b, 9), mask));
#define PART(x, factor) times(x, SPLAT16((int) (32768 * (factor) + 0.5)))
	const vec luma = wasm_i16x8_add(wasm_i16x8_add(PART(red, 0.299), PART(green, 0.587)), PART(blue, 0.114));
	const vec u = PART(wasm_i16x8_sub(blue, luma), 0.5 / (1 - 0.114)), v = PART(wasm_i16x8_sub(red, luma), 0.5 / (1 - 0.299));
#undef PART
	const vec y = wasm_u16x8_shr(wasm_i16x8_add(luma, half), 7);
	store_low(to[LUMA], wasm_u8x16_narrow_i16x8(y, y));
	const vec both = wasm_u8x16_narrow_i16x8(wasm_u16x8_shr(wasm_i16x8_add_sat(u, gray), 7), wasm_u16x8_shr(wasm_i16x8_add_sat(v, gray), 7));
	wasm_v128_store64_lane(to[BLUE], both, 0);
	wasm_v128_store64_lane(to[RED], both, 1);
}

/* The brightness of 8 pixels in two rows, and one color for 2 x 2 of them */
INLINE void
planes_of_halved(vec a, vec b, vec c, vec d, uint8_t *luma, uint8_t *below, uint8_t *blue, uint8_t *red)
{
	uint8_t rest[2][16];
	planes_of_colors(a, b, (uint8_t *const [PLANES]) { luma, rest[0], rest[1] });
	planes_of_colors(c, d, (uint8_t *const [PLANES]) { below, rest[0], rest[1] });
	/* The mean of 2 x 2 pixels, rounded once */
	const vec even = wasm_i32x4_const_splat(0xff00ff);
#define SUM(x, y) wasm_i16x8_add(wasm_v128_and(x, even), wasm_v128_and(y, even))
#define ODD(x) wasm_u32x4_shr(x, 8)
	const vec p = SUM(a, c), q = SUM(ODD(a), ODD(c)), r = SUM(b, d), s = SUM(ODD(b), ODD(d));
#define PAIRS(x, y) wasm_i16x8_add(wasm_i32x4_shuffle(x, y, 0, 2, 4, 6), wasm_i32x4_shuffle(x, y, 1, 3, 5, 7))
	const vec two = wasm_i16x8_const_splat(2), rb = wasm_u16x8_shr(wasm_i16x8_add(PAIRS(p, r), two), 2), ga = wasm_u16x8_shr(wasm_i16x8_add(PAIRS(q, s), two), 2);
	const vec mean = wasm_v128_or(rb, wasm_i32x4_shl(ga, 8));
#undef SUM
#undef ODD
#undef PAIRS
	uint8_t unused[8], u[8], v[8];
	planes_of_colors(mean, mean, (uint8_t *const [PLANES]) { unused, u, v });
	memcpy(blue, u, 4);
	memcpy(red, v, 4);
}

/* Without a loss: green, blue and red */
INLINE void
planes_of_pixels(vec a, vec b, uint8_t *const to[PLANES])
{
	const vec order = KEPT8(1, 5, 9, 13, 2, 6, 10, 14, 0, 4, 8, 12, 3, 7, 11, 15);
	a = wasm_i8x16_swizzle(a, order), b = wasm_i8x16_swizzle(b, order);
	const vec x = zip_low32(a, b), y = zip_high32(a, b);
	wasm_v128_store64_lane(to[LUMA], x, 0);
	wasm_v128_store64_lane(to[BLUE], x, 1);
	wasm_v128_store64_lane(to[RED], y, 0);
}

INLINE void
plane_of_alpha(vec a, vec b, uint8_t *const to[PLANES])
{
	const vec x = wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(a, 24), wasm_u32x4_shr(b, 24));
	store_low(to[LUMA], wasm_u8x16_narrow_i16x8(x, x));
}

/* Load a part of a superblock with halved colors. */
STEP void
load_halved(uint8_t planes[PLANES][PLANE_BYTES], const uint8_t *rgba, size_t stride, int width, int height)
{
	const int right = (width + 7) & ~7, bottom = (height + 7) & ~7;
	uint8_t rows[2][4 * SIDE];
	for (int y = 0; y < bottom; y += 2) {
		const uint8_t *from[2];
		for (int i = 0; i < 2; i++) {
			const uint8_t *const row = rgba + at_most(y + i, height - 1) * stride;
			from[i] = row;
			if (width < right) {
				memcpy(rows[i], row, 4 * width);
				for (int x = width; x < right; x++)
					memcpy(rows[i] + 4 * x, row + 4 * (width - 1), 4);
				from[i] = rows[i];
			}
		}
		uint8_t *const luma = planes[LUMA] + CORNER + y * PITCH, *const blue = planes[BLUE] + CORNER + y / 2 * PITCH, *const red = planes[RED] + CORNER + y / 2 * PITCH;
		for (int x = 0; x < right; x += 8)
			planes_of_halved(wasm_v128_load(from[0] + 4 * x), wasm_v128_load(from[0] + 4 * x + 16), wasm_v128_load(from[1] + 4 * x), wasm_v128_load(from[1] + 4 * x + 16),
				luma + x, luma + PITCH + x, blue + x / 2, red + x / 2);
	}
}

/* Copy a part of planes. */
STEP void
load_planes(uint8_t planes[PLANES][PLANE_BYTES], const Av1Picture *p, int left, int top, int width, int height, int halved)
{
	for (int k = 0; k < PLANES; k++) {
		const int half = k ? halved : 0, stride = p->stride >> half, w = width >> half;
		const uint8_t *from = p->planes[k] + (top >> half) * stride + (left >> half);
		uint8_t *to = planes[k] + CORNER;
		for (int y = height >> half; y > 0; y--, from += stride, to += PITCH) {
			int x = 0;
			for (; x < w - 8; x += 16)
				wasm_v128_store(to + x, wasm_v128_load(from + x));
			/* Rows with halved colors can end after another 8 samples. */
			if (x < w)
				store_low(to + x, wasm_v128_load64_zero(from + x));
		}
	}
}

enum Content { COLORS, PIXELS, ALPHA };

/* Load the part of a superblock which is inside of the picture. Its last column
 * and row are repeated up to a multiple of 8. */
INLINE void
load_part(uint8_t planes[PLANES][PLANE_BYTES], const uint8_t *rgba, size_t stride, int width, int height, enum Content content)
{
	const int whole = width & ~7;
	for (int y = 0; y < height; y++, rgba += stride) {
		uint8_t *to[PLANES] = { planes[LUMA] + CORNER + y * PITCH, planes[BLUE] + CORNER + y * PITCH, planes[RED] + CORNER + y * PITCH };
#define CONVERT(from) do { \
	const vec a = wasm_v128_load(from), b = wasm_v128_load((from) + 16); \
	if (content == COLORS) \
		planes_of_colors(a, b, to); \
	else if (content == PIXELS) \
		planes_of_pixels(a, b, to); \
	else \
		plane_of_alpha(a, b, to); \
} while (0)
		for (int x = 0; x < whole; x += 8) {
			CONVERT(rgba + 4 * x);
#pragma clang loop unroll(full)
			for (int k = 0; k < PLANES; k++)
				to[k] += 8;
		}
		if (whole < width) {
			uint32_t rest[8];
			for (int i = 0; i < 8; i++)
				memcpy(rest + i, rgba + 4 * (whole + i < width ? whole + i : width - 1), 4);
			CONVERT((const uint8_t *) rest);
		}
#undef CONVERT
	}
	for (int y = height; y & 7; y++) {
		for (int k = 0; k < (content == ALPHA ? 1 : PLANES); k++)
			memcpy(planes[k] + CORNER + y * PITCH, planes[k] + CORNER + (height - 1) * PITCH, SIDE);
	}
}

STEP void
load_colors(uint8_t planes[PLANES][PLANE_BYTES], const uint8_t *rgba, size_t stride, int width, int height)
{
	load_part(planes, rgba, stride, width, height, COLORS);
}

STEP void
load_pixels(uint8_t planes[PLANES][PLANE_BYTES], const uint8_t *rgba, size_t stride, int width, int height)
{
	load_part(planes, rgba, stride, width, height, PIXELS);
}

STEP void
load_alpha(uint8_t planes[PLANES][PLANE_BYTES], const uint8_t *rgba, size_t stride, int width, int height)
{
	load_part(planes, rgba, stride, width, height, ALPHA);
}

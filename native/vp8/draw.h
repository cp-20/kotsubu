/* Draws a macroblock: predictions from the samples around it (RFC 6386, 12), and
 * what its frequencies add to them (14). */
#pragma once
#include <stdint.h>
#include <string.h>
#include "../simd.h"
#include "inverse.h"

/* The predictions, in the order of the tables for 4 x 4 samples. Larger squares
 * only have the first four, and WHOLE stands for 16 small squares. */
enum { MEAN, SLOPE, DOWN, ACROSS, RIGHT_DOWN, DOWN_RIGHT, LEFT_DOWN, DOWN_LEFT, ACROSS_DOWN, ACROSS_UP, SMALL };

/* A macroblock is drawn in this place, below a row and next to a column of the
 * samples around it. */
enum { LINE = 32 };
typedef struct {
	uint8_t y[17 * LINE], u[9 * LINE], v[9 * LINE];
} Canvas;

/* The place of the sample at (x, y) in a plane */
#define PLACE(x, y) (((y) + 1) * LINE + (x) + 1)

static int
sample(int v)
{
	return v < 0 ? 0 : v > 255 ? 255 : v;
}

/* ---- Predictions ---- */

/* Each sample is the average of two or three neighbours on the edge, which goes
 * from the bottom on the left to the right above. Place 0 is the last sample on
 * the left again, places 1 to 4 are those on the left, 5 is the corner, 6 to 13
 * are those above, and 14 is the last one again. A number is the place in the
 * middle of three samples, or 16 more than the first one of two. */
static const uint8_t vp8_directions[8][16] = {
#define PAIR(place) (16 + (place))
	{ 6, 7, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9, 6, 7, 8, 9 },
	{ 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1 },
	{ 5, 6, 7, 8, 4, 5, 6, 7, 3, 4, 5, 6, 2, 3, 4, 5 },
	{ PAIR(5), PAIR(6), PAIR(7), PAIR(8), 5, 6, 7, 8, 4, PAIR(5), PAIR(6), PAIR(7), 3, 5, 6, 7 },
	{ 7, 8, 9, 10, 8, 9, 10, 11, 9, 10, 11, 12, 10, 11, 12, 13 },
	{ PAIR(6), PAIR(7), PAIR(8), PAIR(9), 7, 8, 9, 10, PAIR(7), PAIR(8), PAIR(9), 11, 8, 9, 10, 12 },
	{ PAIR(4), 5, 6, 7, PAIR(3), 4, PAIR(4), 5, PAIR(2), 3, PAIR(3), 4, PAIR(1), 2, PAIR(2), 3 },
	{ PAIR(3), 3, PAIR(2), 2, PAIR(2), 2, PAIR(1), 1, PAIR(1), 1, PAIR(0), PAIR(0), PAIR(0), PAIR(0), PAIR(0), PAIR(0) },
#undef PAIR
};

/* Continue the slopes of the edges: left + above - corner */
static void
predict_slope(uint8_t *to, int size)
{
	const uint8_t *const above = to - LINE;
	for (int y = 0; y < size; y++, to += LINE)
		for (int x = 0; x < size; x++)
			to[x] = sample(to[-1] + above[x] - above[-1]);
}

/* Predict 4 x 4 samples. */
static void
predict_small(uint8_t *to, int mode)
{
	const uint8_t *const above = to - LINE;
	if (mode == SLOPE) {
		predict_slope(to, 4);
		return;
	}
	if (mode == MEAN) {
		int sum = 4;
		for (int i = 0; i < 4; i++)
			sum += above[i] + to[i * LINE - 1];
		for (int y = 0; y < 4; y++)
			memset(to + y * LINE, sum >> 3, 4);
		return;
	}
	uint8_t edge[15];
	for (int i = 0; i < 4; i++)
		edge[4 - i] = to[i * LINE - 1];
	edge[0] = edge[1];
	memcpy(edge + 5, above - 1, 9);
	edge[14] = edge[13];
	for (int i = 0; i < 16; i++) {
		const int place = vp8_directions[mode - DOWN][i];
		const uint8_t *const e = edge + (place & 15);
		to[i / 4 * LINE + i % 4] = place & 16 ? (e[0] + e[1] + 1) >> 1 : (e[-1] + 2 * e[0] + e[1] + 2) >> 2;
	}
}

/* Predict 8 x 8 or 16 x 16 samples. Means leave out edges outside of the picture. */
static void
predict_large(uint8_t *to, int size, int mode, int has_left, int has_above)
{
	const uint8_t *const above = to - LINE;
	if (mode == SLOPE) {
		predict_slope(to, size);
		return;
	}
	int sum = 0, count = 0;
	for (int i = 0; i < size; i++)
		sum += (has_above ? above[i] : 0) + (has_left ? to[i * LINE - 1] : 0);
	count = size * (has_above + has_left);
	const int mean = count ? (sum + count / 2) / count : 128;
	for (int y = 0; y < size; y++, to += LINE)
		if (mode == DOWN)
			memcpy(to, above, size);
		else
			memset(to, mode == MEAN ? mean : to[-1], size);
}

/* ---- Frequencies ---- */

/* The inverse of the transform for the first level of each small square (14.3) */
static void
inverse_second(const int16_t in[16], int16_t *out)
{
	int t[16];
	for (int i = 0; i < 4; i++) {
		const int a = in[i] + in[12 + i], b = in[4 + i] + in[8 + i], c = in[4 + i] - in[8 + i], d = in[i] - in[12 + i];
		t[i] = a + b;
		t[4 + i] = c + d;
		t[8 + i] = a - b;
		t[12 + i] = d - c;
	}
	for (int i = 0; i < 16; i += 4) {
		const int a = t[i] + t[i + 3] + 3, b = t[i + 1] + t[i + 2], c = t[i + 1] - t[i + 2], d = t[i] - t[i + 3] + 3;
		out[16 * i] = (a + b) >> 3;
		out[16 * (i + 1)] = (c + d) >> 3;
		out[16 * (i + 2)] = (a - b) >> 3;
		out[16 * (i + 3)] = (d - c) >> 3;
	}
}

/* 4 x 4 samples */
INLINE vec
load_block(const uint8_t *p)
{
	const vec one = wasm_v128_load32_zero(p), two = wasm_v128_load32_lane(p + LINE, one, 1);
	return wasm_v128_load32_lane(p + 3 * LINE, wasm_v128_load32_lane(p + 2 * LINE, two, 2), 3);
}

INLINE void
store_block(uint8_t *p, vec v)
{
	wasm_v128_store32_lane(p, v, 0);
	wasm_v128_store32_lane(p + LINE, v, 1);
	wasm_v128_store32_lane(p + 2 * LINE, v, 2);
	wasm_v128_store32_lane(p + 3 * LINE, v, 3);
}

/* Add what 16 frequencies stand for to predicted samples. */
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

/* The same if only the first one isn't zero */
STEP void
add_constant(const int16_t *in, uint8_t *to)
{
	const vec rows = load_block(to), change = wasm_i16x8_splat((*in + 4) >> 3);
	store_block(to, wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(rows), change),
		wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(rows), change)));
}

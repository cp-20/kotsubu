/* Colors of pixels that nobody sees. A file needs fewer bytes if they are similar to those around them. */
#pragma once
#include "encoder-choices.h"
#include "encoder-colors.h"
#include "../contracts.h"

enum {
	/* Squares of 8 x 8 pixels in a row of a superblock */
	CELLS = SIDE / 8,
	SEEN_STRIDE = 4 * SIDE,
};

/* A superblock with other colors for faint pixels, and the mean color of the one before */
typedef struct {
	uint8_t pixels[SIDE * SEEN_STRIDE];
	vec mean;
	/* A bit for each square without any seen pixel */
	uint64_t hidden;
} Seen;

/* For four pixels: the colors multiplied with alpha, and 255 times alpha */
INLINE vec
add_weighted(vec sum, vec pixels)
{
	const vec alpha = wasm_i8x16_shuffle(pixels, pixels, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
	const vec all = wasm_v128_or(pixels, wasm_i32x4_const_splat((int) 0xff000000));
	const vec low = wasm_u16x8_extmul_low_u8x16(all, alpha), high = wasm_u16x8_extmul_high_u8x16(all, alpha);
	sum = wasm_i32x4_add(sum, wasm_i32x4_add(wasm_u32x4_extend_low_u16x8(low), wasm_u32x4_extend_high_u16x8(low)));
	return wasm_i32x4_add(sum, wasm_i32x4_add(wasm_u32x4_extend_low_u16x8(high), wasm_u32x4_extend_high_u16x8(high)));
}

/* The mean of some pixels. If hardly any of them is seen, it is similar to the one of a larger square. */
INLINE vec
mean_color(vec sum, vec around)
{
	const vec few = wasm_f32x4_const_splat(255 * 255), all = wasm_f32x4_convert_u32x4(sum);
	const vec weight = wasm_f32x4_add(wasm_i32x4_shuffle(all, all, 3, 3, 3, 3), few);
	return wasm_f32x4_div(wasm_f32x4_add(wasm_f32x4_mul(all, wasm_f32x4_const_splat(255)), wasm_f32x4_mul(around, few)), weight);
}

/* Replace the colors of faint pixels in a square. */
INLINE void
fill_cell(uint8_t *at, vec mean)
{
	const vec faint = SPLAT16(FAINT), half = SPLAT16(FAINT / 2), alphas = wasm_i32x4_const_splat((int) 0xff000000);
	const vec wide = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(mean, wasm_f32x4_const_splat(0.5f))), color = wasm_i16x8_narrow_i32x4(wide, wide);
	for (int y = 0; y < 8; y++, at += SEEN_STRIDE)
		for (int x = 0; x < 32; x += 16) {
			const vec p = wasm_v128_load(at + x), alpha = wasm_u8x16_min(wasm_i8x16_shuffle(p, p, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15), SPLAT8(FAINT));
#define MIX(part) wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_u16x8_extmul_##part##_u8x16(p, alpha), \
	wasm_i16x8_mul(color, wasm_i16x8_sub(faint, wasm_u16x8_extend_##part##_u8x16(alpha)))), half), FAINT_LOG)
			const vec mixed = wasm_u8x16_narrow_i16x8(MIX(low), MIX(high));
#undef MIX
			wasm_v128_store(at + x, wasm_v128_bitselect(p, mixed, alphas));
		}
}

/* Returns 0 if no pixel is faint. Then there is nothing to change. */
STEP int
hide_colors(Seen *s, const uint8_t *from, size_t stride, int w, int h)
{
	vec least = wasm_i32x4_const_splat(-1);
	for (int y = 0; y < h; y++) {
		const uint8_t *const row = from + y * stride;
		int x = 0;
		for (; x + 4 <= w; x += 4)
			least = wasm_u8x16_min(least, wasm_v128_load(row + 4 * x));
		for (; x < w; x++)
			least = wasm_u8x16_min(least, wasm_v128_load32_splat(row + 4 * x));
	}
	least = wasm_u8x16_min(least, wasm_i32x4_shuffle(least, least, 2, 3, 0, 1));
	least = wasm_u8x16_min(least, wasm_i32x4_shuffle(least, least, 1, 0, 3, 2));
	if (wasm_u8x16_extract_lane(least, 3) >= FAINT)
		return 0;
	s->hidden = 0;
	for (int y = 0; y < h; y++) {
		uint8_t *const row = s->pixels + y * SEEN_STRIDE;
		memcpy(row, from + y * stride, 4 * w);
		for (int x = w; x & 7; x++)
			memcpy(row + 4 * x, row + 4 * (w - 1), 4);
	}
	/* Sums of squares with 8, 16, 32 and 64 pixels on a side. Those of the smallest ones start at 0. */
	enum { STARTS = 64 + 16 + 4 + 1 };
	static const uint8_t starts[4] = { 0, 64, 80, 84 };
	vec sums[STARTS], means[STARTS];
	memset(sums, 0, sizeof(sums));
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			const uint8_t *const at = s->pixels + y * SEEN_STRIDE + 4 * x;
			vec *const sum = sums + y / 8 * CELLS + x / 8;
			*sum = add_weighted(add_weighted(*sum, wasm_v128_load(at)), wasm_v128_load(at + 16));
		}
	for (int level = 1; level < 4; level++)
		for (int i = 0, side = CELLS >> (level - 1); i < side * side; i++) {
			vec *const larger = sums + starts[level] + i / side / 2 * (side / 2) + i % side / 2;
			*larger = wasm_i32x4_add(*larger, sums[starts[level - 1] + i]);
		}
	means[STARTS - 1] = s->mean = mean_color(sums[STARTS - 1], s->mean);
	for (int level = 2; level >= 0; level--)
		for (int i = 0, side = CELLS >> level; i < side * side; i++)
			means[starts[level] + i] = mean_color(sums[starts[level] + i], means[starts[level + 1] + i / side / 2 * (side / 2) + i % side / 2]);
	for (int y = 0; y < h; y += 8)
		for (int x = 0; x < w; x += 8) {
			const int i = y / 8 * CELLS + x / 8;
			fill_cell(s->pixels + y * SEEN_STRIDE + 4 * x, means[i]);
			s->hidden |= (uint64_t) !wasm_i32x4_extract_lane(sums[i], 3) << i;
		}
	return 1;
}

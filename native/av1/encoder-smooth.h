/* Predictions from both sides of a block at once, section 7.11.2.6 and 7.11.2.2
 *
 * A smooth one goes from the pixels above to the last one on the left, and from those on the left to the last one above. Each of the two
 * is a product of a row and a column, so its waves are products of theirs. The other one takes the neighbor for each pixel that is
 * closest to the sum of both sides without the corner. */
#pragma once
#include "encoder-pixels.h"

/* How much the pixels of the first side count, in 1 / 256, for blocks with sides of 4, 8, 16 and 32 */
static const uint16_t smooth_parts[4][32] __attribute__((aligned(16))) = {
	{ 255, 149, 85, 64 },
	{ 255, 197, 146, 105, 73, 50, 37, 32 },
	{ 255, 225, 196, 170, 145, 123, 102, 84, 68, 54, 43, 33, 26, 20, 17, 16 },
	{ 255, 240, 225, 210, 196, 182, 169, 157, 145, 133, 122, 111, 101, 92, 83, 74, 66, 59, 52, 45, 39, 34, 29, 25, 21, 17, 14, 12, 10, 9, 8, 8 },
};
/* The waves of these numbers, where 1 would be 1 << 14 */
static const int16_t smooth_waves[4][16] __attribute__((aligned(16))) = {
	{ 8848, 4547, 1360, 316 },
	{ 7160, 4654, 1304, 478, 280, 139, 75, 35 },
	{ 6308, 4682, 1242, 509, 291, 175, 131, 83, 68, 44, 37, 25, 22, 13, -4, 4 },
	{ 5886, 4691, 1199, 517, 297, 183, 133, 91, 79, 53, 42, 34, 21, 23, 26, 16 },
};

/* 8 pixels in a row: `above` are those over them, `parts` how much `left` counts for each one, and `right` what comes from the last one above */
INLINE vec
smooth_pixels(vec above, int part, int below, int left, vec parts, vec right)
{
	/* These use all 16 bits without a sign, so sums that saturate, though they never do, keep the check for others. */
	const vec a = wasm_u16x8_add_sat(wasm_i16x8_mul(above, wasm_i16x8_splat(part)), wasm_i16x8_splat((int16_t) ((256 - part) * below)));
	const vec b = wasm_u16x8_add_sat(wasm_i16x8_mul(parts, wasm_i16x8_splat(left)), right);
	const vec half = wasm_u16x8_sub_sat(wasm_u16x8_avgr(a, b), wasm_v128_and(wasm_v128_xor(a, b), SPLAT16(1)));
	return wasm_u16x8_shr(wasm_u16x8_add_sat(half, SPLAT16(128)), 8);
}

INLINE vec
part_of_last(vec parts, int last)
{
	return wasm_i16x8_mul(wasm_i16x8_sub(SPLAT16(256), parts), wasm_i16x8_splat(last));
}

INLINE void
fill_smooth(uint8_t *at, int log, const Edges *e)
{
	const int n = 1 << log, right = ((const uint8_t *) e->above)[n - 1], below = ((const uint8_t *) e->left)[n - 1];
	const uint16_t *const parts = smooth_parts[log - 2];
	for (int x = 0; x < n; x += 8) {
		const vec p = wasm_v128_load(parts + x), last = part_of_last(p, right), above = load_low16((const uint8_t *) e->above + x);
		for (int y = 0; y < n; y++) {
			const vec row = smooth_pixels(above, parts[y], below, ((const uint8_t *) e->left)[y], p, last), bytes = wasm_u8x16_narrow_i16x8(row, row);
			if (n == 4)
				wasm_v128_store32_lane(at + y * PITCH, bytes, 0);
			else
				store_low(at + y * PITCH + x, bytes);
		}
	}
}

/* 16 pixels from those above and on the left of them */
INLINE vec
nearest_pixels(vec above, vec left, vec corner)
{
#define DISTANCE(a, b) wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a))
	const vec from_left = DISTANCE(above, corner), from_above = DISTANCE(left, corner);
	/* Both go into the same direction, or not. */
	const vec same = wasm_i8x16_eq(wasm_u8x16_ge(above, corner), wasm_u8x16_ge(left, corner));
	const vec from_corner = wasm_v128_bitselect(wasm_u8x16_add_sat(from_left, from_above), DISTANCE(from_left, from_above), same);
#undef DISTANCE
	const vec other = wasm_v128_bitselect(above, corner, wasm_u8x16_le(from_above, from_corner));
	return wasm_v128_bitselect(left, other, wasm_v128_and(wasm_u8x16_le(from_left, from_above), wasm_u8x16_le(from_left, from_corner)));
}

INLINE void
fill_nearest(uint8_t *at, int log, const Edges *e, int corner)
{
	const int n = 1 << log;
	for (int y = 0; y < n; y++) {
		const vec left = wasm_i8x16_splat(((const uint8_t *) e->left)[y]);
		for (int x = 0; x < n; x += 16) {
			const vec row = nearest_pixels(e->above[x / 16], left, bytes_of(corner));
			if (n == 4)
				wasm_v128_store32_lane(at + y * PITCH, row, 0);
			else if (n == 8)
				store_low(at + y * PITCH, row);
			else
				wasm_v128_store(at + y * PITCH + x, row);
		}
	}
}

STEP void
fill_from_both(uint8_t *at, int log, int mode, const Edges *e, int corner)
{
	if (mode == SMOOTH)
		fill_smooth(at, log, e);
	else
		fill_nearest(at, log, e, corner);
}

/* The waves of a smooth prediction for a block with a side of 2^log, from those of both sides, see find_straight() */
INLINE void
find_smooth_waves(const Edges *e, const vec *above, const vec *left, int log, vec *out)
{
	const int n = 1 << log, wide = n < 16 ? 1 : 2, unit = log == 5 ? 128 : 8 * n;
	const int right = ((const uint8_t *) e->above)[n - 1], below = ((const uint8_t *) e->left)[n - 1];
	const int16_t *const waves = smooth_waves[log - 2];
	const vec zero = wasm_i16x8_const_splat(0);
	vec a[2], b[2];
	for (int k = 0; k < wide; k++)
		a[k] = above[k], b[k] = left[k];
	a[0] = wasm_i16x8_sub(a[0], wasm_i16x8_replace_lane(zero, 0, below * unit));
	b[0] = wasm_i16x8_sub(b[0], wasm_i16x8_replace_lane(zero, 0, right * unit));
	for (int i = 0; i < 8 * wide; i++) {
		const vec w = wasm_i16x8_splat(waves[i]), x = wasm_v128_load16_splat((const int16_t *) a + i);
		for (int k = 0; k < wide; k++)
			out[i * wide + k] = wasm_i16x8_add(times(b[k], w), times(x, wasm_v128_load(waves + 8 * k)));
	}
	out[0] = wasm_i16x8_add(out[0], wasm_i16x8_replace_lane(zero, 0, (right + below) * unit / 2));
}

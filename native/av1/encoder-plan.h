/* Which blocks and transforms a picture gets
 *
 * The source is transformed with all sizes before anything is coded. What these
 * waves cost decides about the sizes, and later they become the waves of
 * the differences without another transform: a prediction which is the same
 * along one direction only changes the first row or column of them. */
#pragma once
#include "encoder-palette.h"

enum { AREA = 32 };              /* planned at once, the side of the largest blocks */

/* How the brightness of 8 x 8 pixels is coded: with one transform, four, or
 * without a loss */
enum Parts { WHOLE, SPLIT, WITH_PALETTE };

/* An area has 16 blocks of 8 x 8 pixels in the order of a file: the four in each
 * quarter follow each other. */
typedef struct {
	vec of4[16][8], of8[16][8], of16[4][32], of32[32];
	uint8_t log[16];             /* of the side of the block there */
	uint8_t parts[16];           /* enum Parts for blocks of 8 x 8 pixels */
	Palette palettes[16];
} Plan;

#define WITHOUT_FIRST wasm_i16x8_const(0, -1, -1, -1, -1, -1, -1, -1)

/* The cost of all waves but the first one, for a multiple of 8 vectors */
STEP int
cost_of(const vec *waves, int count, const vec *factors)
{
	vec sum = wasm_i16x8_const_splat(0), some = WITHOUT_FIRST;
	if (count == 2)
		return sum16(pairs_of(costs_of(wasm_v128_and(waves[0], some), waves[1], factors)));
	for (int i = 0; i < count; i += 8) {
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(wasm_v128_and(waves[i], some), waves[i + 1], factors + i)));
		for (int j = i + 2; j < i + 8; j += 2)
			sum = wasm_i16x8_add(sum, pairs_of(costs_of(waves[j], waves[j + 1], factors + j)));
		some = wasm_i8x16_const_splat(-1);
	}
	return sum16(sum);
}

/* Returns what the best way to code 8 x 8 pixels costs. */
STEP int
plan8(Plan *p, const uint8_t *at, int number, const Quantizer q[SIZES])
{
	vec *const small = p->of4[number], *const large = p->of8[number];
	forward4(at, small);
	forward4(at + 4 * PITCH, small + 4);
	forward8(at, large);
	vec sum = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 8; i += 2)
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(wasm_v128_and(small[i], WITHOUT_FIRST), small[i + 1], q[0].cost)));
	const int parts = sum16(sum) + 4 * COST_OF_4, whole = cost_of(large, 8, q[1].cost) + COST_OF_8;
	int least = parts < whole ? parts : whole;
	p->log[number] = 3;
	p->parts[number] = parts < whole ? SPLIT : WHOLE;
	if (least > COST_OF_PALETTE) {
		Palette *const palette = &p->palettes[number];
		find_palette(palette, at, 0);
		if (!palette->count) {
			/* Values close to each other become one color. The error of that costs about half as much as the same error of waves. */
			find_palette(palette, at, q->usual / 8);
			if (palette->count)
				palette->cost += (int) (83.2f * 64 * (float) fill_palette(palette, (uint8_t *) at, 0) / ((float) q->usual * q->usual));
		}
		if (palette->count > 1 && palette->cost < least) {
			p->parts[number] = WITH_PALETTE;
			least = palette->cost;
		}
	}
	return least + COST_OF_BLOCK;
}

STEP int
plan16(Plan *p, const uint8_t *at, int quarter, const Quantizer *q)
{
	forward16(at, p->of16[quarter]);
	return cost_of(p->of16[quarter], 32, q->cost) + COST_OF_16 + COST_OF_BLOCK;
}

/* The squares of waves that the largest blocks can't have: those in the faster
 * half of either direction, which are the same for the quarters of a block, */
INLINE vec
fast_waves(const vec waves[32])
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < 16; i += 2) {
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[i + 1], waves[i + 1]));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[16 + i], waves[16 + i]));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[17 + i], waves[17 + i]));
	}
	return sum;
}

/* and those which are too late in a file. */
INLINE vec
late_waves(const vec waves[32])
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < 32; i++) {
		const vec late = wasm_v128_and(waves[i], wasm_i16x8_eq(wasm_v128_load(order32 + 8 * i), wasm_i16x8_const_splat(0)));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(late, late));
	}
	return sum;
}

STEP int
plan32(Plan *p, const uint8_t *at, const Quantizer *q)
{
	forward32(at, p->of32);
	vec lost = wasm_i32x4_shl(late_waves(p->of32), 2);
	for (int quarter = 0; quarter < 4; quarter++)
		lost = wasm_i32x4_add(lost, fast_waves(p->of16[quarter]));
	const float most = 1 << 20, cost = q->lost * (float) total(lost);
	return cost_of(p->of32, 32, q->cost) + (int) (cost < most ? cost : most) + COST_OF_32 + COST_OF_BLOCK;
}

/* Whether the largest blocks keep the colors of an area: no pixel is far from
 * the mean of the two next to it, in both directions. */
STEP int
has_smooth_colors(uint8_t *const at[PLANES], int side, vec most)
{
	vec worst = wasm_i8x16_const_splat(0);
	for (int plane = BLUE; plane <= RED; plane++) {
		const uint8_t *row = at[plane];
#define FAR(p, step) do { \
	const vec here = wasm_v128_load(p), mean = wasm_u8x16_avgr(wasm_v128_load((p) - (step)), wasm_v128_load((p) + (step))); \
	worst = wasm_u8x16_max(worst, wasm_v128_or(wasm_u8x16_sub_sat(here, mean), wasm_u8x16_sub_sat(mean, here))); \
} while (0)
		for (int y = 0; y < side; y++, row += PITCH) {
			FAR(row + 1 - (side < AREA), 1);
			if (side == AREA)
				FAR(row + 15, 1);
			if (y > 0 && y < side - 1) {
				FAR(row, PITCH);
				if (side == AREA)
					FAR(row + 16, PITCH);
			}
		}
#undef FAR
	}
	return !wasm_v128_any_true(wasm_u8x16_sub_sat(worst, most));
}

/* Where block number i of 8 x 8 pixels is in an area */
INLINE int
across_of(int i)
{
	return (i & 1) * 8 + (i >> 2 & 1) * 16;
}

INLINE int
down_of(int i)
{
	return (i >> 1 & 1) * 8 + (i >> 3) * 16;
}

/* `colors` is 1 if there are any, or 2 if they are halved. `width` and `height` say how much of the area is inside of the
 * picture. */
STEP void
plan_area(Plan *p, uint8_t *const planes[PLANES], int colors, int width, int height, const Quantizer q[SIZES])
{
	const uint8_t *const at = planes[LUMA];
	int all = 0;
	for (int quarter = 0; quarter < 4; quarter++) {
		const int x = across_of(4 * quarter), y = down_of(4 * quarter);
		if (x >= width || y >= height)
			continue;
		int parts = 0;
		for (int i = 4 * quarter; i < 4 * quarter + 4; i++) {
			if (across_of(i) < width && down_of(i) < height)
				parts += plan8(p, at + down_of(i) * PITCH + across_of(i), i, q);
		}
		if (x + 16 <= width && y + 16 <= height) {
			const int whole = plan16(p, at + y * PITCH + x, quarter, &q[2]);
			if (whole < parts) {
				memset(p->log + 4 * quarter, 4, 4);
				parts = whole;
			}
		}
		all += parts;
	}
	if (width >= AREA && height >= AREA && plan32(p, at, &q[3]) < all && (!colors || has_smooth_colors(planes, AREA >> (colors - 1), q[3].smooth)))
		memset(p->log, 5, 16);
}

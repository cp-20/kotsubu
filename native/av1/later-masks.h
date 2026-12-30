/* How two predictions of a block are mixed, sections 7.11.3.10 to 7.11.3.15 of the
 * specification */
#pragma once
#include <stdlib.h>
#include "later-tables.h"
#include "later.h"

/* For 2, 4, 8, 16 and 32 pixels: how much the own prediction counts next to that of another block */
static const uint8_t overlap_weights[62] = {
	45, 64, 39, 50, 59, 64, 36, 42, 48, 53, 57, 61, 64, 64, 34, 37, 40, 43, 46, 49, 52, 54, 56, 58, 60, 61, 64, 64, 64, 64,
	33, 35, 36, 38, 40, 41, 43, 44, 45, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 60, 61, 62, 64, 64, 64, 64, 64, 64, 64, 64
};

/* and next to pixels around it, by the distance to them for a block with 128 of them */
static const uint8_t inner_weights[128] = {
	60, 58, 56, 54, 52, 50, 48, 47, 45, 44, 42, 41, 39, 38, 37, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 22, 21, 20,
	19, 19, 18, 18, 17, 16, 16, 15, 15, 14, 14, 13, 13, 12, 12, 12, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7,
	6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2,
	2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
};

/* The weights in the first n lanes, and 64 in the others */
INLINE vec
keep_first(vec weights, int n)
{
	const vec first = wasm_i16x8_lt(wasm_i16x8_const(0, 1, 2, 3, 4, 5, 6, 7), wasm_i16x8_splat(n));
	return wasm_v128_bitselect(weights, wasm_i16x8_const_splat(64), first);
}

/* Section 7.11.3.13 */
static void
find_inner_mask(uint8_t *mask, int mode, int w, int h)
{
	const int step = 128 / larger(w, h);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++)
			mask[y * MOST_WIDE + x] = mode == INNER_DC ? 32 : inner_weights[step * (mode == INNER_V ? y : mode == INNER_H ? x : smaller(x, y))];
}

enum { LEVEL, UPRIGHT, SLANTED27, SLANTED63, SLANTED117, SLANTED153 };

/* A soft edge through the middle of 64x64 numbers from 0 to 64 */
static int
weight_at(int direction, int x, int y)
{
	/* In even and odd rows of slanted ones, and for straight ones, from the pixel 28 on */
	static const uint8_t weights[3][8] = { { 1, 4, 11, 27, 46, 58, 62, 63 }, { 1, 2, 6, 18, 37, 53, 60, 63 }, { 0, 2, 7, 21, 43, 57, 62, 64 } };
	const int inverse = direction >= SLANTED117;
	int row = y, at = x;
	if (direction == LEVEL || direction == SLANTED27) {
		row = x;
		at = y;
	} else if (direction == SLANTED117) {
		at = 63 - x;
	} else if (direction == SLANTED153) {
		row = x;
		at = 63 - y;
	}
	const int straight = direction == LEVEL || direction == UPRIGHT;
	const int place = straight ? at - 28 : at - 16 + ((row + 1) >> 1) - 28;
	const int weight = place < 0 ? 0 : place > 7 ? 64 : weights[straight ? 2 : row & 1][place];
	return inverse ? 64 - weight : weight;
}

/* Section 7.11.3.11 */
static void
find_wedge(uint8_t *mask, const Block *b)
{
	/* The direction, and the middle in eighths of the block: for tall blocks, wide ones, and squares. The last
	 * eight are the same for all of them. */
	static const uint8_t first[3][4][3] = {
		{ { LEVEL, 4, 2 }, { LEVEL, 4, 4 }, { LEVEL, 4, 6 }, { UPRIGHT, 4, 4 } },
		{ { UPRIGHT, 2, 4 }, { UPRIGHT, 4, 4 }, { UPRIGHT, 6, 4 }, { LEVEL, 4, 4 } },
		{ { LEVEL, 4, 2 }, { LEVEL, 4, 6 }, { UPRIGHT, 2, 4 }, { UPRIGHT, 6, 4 } }
	};
	static const uint8_t others[8][3] = {
		{ SLANTED27, 4, 2 }, { SLANTED27, 4, 6 }, { SLANTED153, 4, 2 }, { SLANTED153, 4, 6 },
		{ SLANTED63, 2, 4 }, { SLANTED63, 6, 4 }, { SLANTED117, 2, 4 }, { SLANTED117, 6, 4 }
	};
	const uint8_t middle[3] = { SLANTED27 + (b->wedge & 3), 4, 4 };
	const uint8_t *const wedge = b->wedge < 4 ? middle : b->wedge < 8 ? first[b->h > b->w ? 0 : b->h < b->w ? 1 : 2][b->wedge - 4] : others[b->wedge - 8];
	const int w = 4 * b->w, h = 4 * b->h, left = 32 - (wedge[1] * w >> 3), top = 32 - (wedge[2] * h >> 3);
	/* The first prediction gets the side on which it counts more at the block's upper and left border. */
	int sum = 0;
	for (int x = 0; x < w; x++)
		sum += weight_at(wedge[0], left + x, top);
	for (int y = 1; y < h; y++)
		sum += weight_at(wedge[0], left, top + y);
	const int turned = (sum + (w + h - 1) / 2) / (w + h - 1) < 32;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int weight = weight_at(wedge[0], left + x, top + y);
			mask[y * MOST_WIDE + x] = turned == b->inverse ? weight : 64 - weight;
		}
}

/* Section 7.11.3.15: the closer a frame is in time, the more its prediction counts. */
static void
find_time_weights(const Decoder *d, const Motion *m, int *weights)
{
	static const uint8_t limits[3][2] = { { 2, 3 }, { 2, 5 }, { 2, 7 } }, all[4][2] = { { 9, 7 }, { 11, 5 }, { 12, 4 }, { 13, 3 } };
	int times[2];
	for (int i = 0; i < 2; i++)
		times[i] = smaller(abs(time_between(d->sequence, d->frame->orders[m->references[i]], d->frame->order)), 31);
	const int order = times[1] <= times[0];
	int i = times[0] && times[1] ? 0 : 3;
	for (; i < 3; i++) {
		const int second = times[1] * limits[i][order], first = times[0] * limits[i][!order];
		if (order ? second > first : second < first)
			break;
	}
	weights[0] = all[i][order];
	weights[1] = all[i][!order];
}

/* Frames of an animation in which something only moves, such as a page that scrolls
 *
 * Blocks can come from two places of the last frame: from the same one, and from one that is away by a shift, which is the same
 * for all of them. For decoders, these are two references to the same frame, of which the second one moves as a whole. */
#pragma once
#include "encoder-choices.h"
#include "encoder-pixels.h"
#include "encoder-quantizer.h"

/* How far the pixels of the last frame are from the ones that they predict. One of both is zero. */
typedef struct {
	int x, y;
} Shift;

/* Pixels with their first row and column, and the ones after the last */
typedef struct {
	int left, top, right, bottom;
} Area;

enum {
	MOST_SHIFT = 64,             /* what a header can have */
	/* The search compares sums of this many pixels, and all sums of so many lines at once. At first, it only looks at some lines. */
	PIXELS_OF_SUM = 32, LINES_OF_SUMS = 16, LINES_AT_FIRST = 4,
	SHIFTS = 2 * MOST_SHIFT + 1,
	SHIFTS_TO_TRY = 8,
};

/* ---- The search ---- */

/* Sums of the colors in the rows of an area: half of the pixels for each 32 ones. What is left on the right doesn't count. */
STEP void
sum_rows(const uint8_t *rgba, size_t stride, Area area, uint32_t mask, uint16_t *to, int count)
{
	const vec used = wasm_i32x4_splat(mask);
	for (int y = area.top; y < area.bottom; y++, to += count) {
		const uint8_t *from = rgba + y * stride + 4 * area.left;
		for (int i = 0; i < (area.right - area.left) / PIXELS_OF_SUM; i++, from += 4 * PIXELS_OF_SUM) {
			vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
			for (int k = 0; k < 8; k += 2)
				sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_and(wasm_v128_load(from + 16 * k), used)));
			to[i] = total(wasm_u32x4_extadd_pairwise_u16x8(sum)) >> 3;
		}
	}
}

/* The same for the columns */
STEP void
sum_columns(const uint8_t *rgba, size_t stride, Area area, uint32_t mask, uint16_t *to, int count)
{
	const vec used = wasm_i32x4_splat(mask);
	for (int i = 0; i < (area.bottom - area.top) / PIXELS_OF_SUM; i++) {
		const uint8_t *const from = rgba + (area.top + i * PIXELS_OF_SUM) * stride + 4 * area.left;
		uint16_t *out = to + i;
		for (int x = 0; x + 4 <= area.right - area.left; x += 4, out += 4 * count) {
			vec sum = wasm_i16x8_const_splat(0);
			for (int y = 0; y < PIXELS_OF_SUM; y += 2)
				sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_and(wasm_v128_load(from + y * stride + 4 * x), used)));
			sum = wasm_u32x4_shr(wasm_u32x4_extadd_pairwise_u16x8(sum), 3);
			wasm_v128_store16_lane(out, sum, 0);
			wasm_v128_store16_lane(out + count, sum, 2);
			wasm_v128_store16_lane(out + 2 * count, sum, 4);
			wasm_v128_store16_lane(out + 3 * count, sum, 6);
		}
	}
}

/* How different 16 lines are, or only every fourth one of them, for 8 sums in each. A sum has at most 16 * 3 * 255 / 8. */
INLINE vec
compare_lines(const uint16_t *a, const uint16_t *b, int count, int step)
{
	vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
	for (int i = 0; i < LINES_OF_SUMS; i += step) {
		const vec x = wasm_v128_load(a + i * count), y = wasm_v128_load(b + i * count);
		sum = wasm_i16x8_add(sum, wasm_v128_or(wasm_u16x8_sub_sat(x, y), wasm_u16x8_sub_sat(y, x)));
	}
	return sum;
}

/* What the lines of an area cost with each shift from `first` to `last`, in `costs`, and without one, which is the result. Each part
 * of them costs what is different in the last frame, at the same place or at the other one, or what is different from the line
 * before it. That is little where a prediction from the pixels around is good. `before` also has `above` lines before those of
 * the area, and `below` ones after them. */
INLINE uint32_t
compare_shifts(const uint16_t *now, const uint16_t *before, int lines, int above, int below, int count, int step, int first, int last, uint32_t *costs)
{
	uint32_t all = 0;
	for (int k = first; k <= last; k++)
		costs[k + MOST_SHIFT] = 0;
	/* The first line has none before it. */
	for (int y = 1; y + LINES_OF_SUMS <= lines; y += LINES_OF_SUMS) {
		for (int i = 0; i < count; i += 8) {
			const uint16_t *const here = now + y * count + i, *const there = before + (above + y) * count + i;
			const vec same = wasm_u16x8_min(compare_lines(here, there, count, step), compare_lines(here, here - count, count, step));
			if (!wasm_v128_any_true(same))
				continue;
			const uint32_t most = total(wasm_u32x4_extadd_pairwise_u16x8(same));
			all += most;
			for (int k = first; k <= last; k++) {
				const int inside = y + k >= -above && y + k + LINES_OF_SUMS <= lines + below;
				costs[k + MOST_SHIFT] += !inside ? most :
					total(wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_min(same, compare_lines(here, there + k * count, count, step))));
			}
		}
	}
	return all;
}

/* Find how far the lines moved. `left` is how much of the cost stays with that shift. */
STEP int
find_distance(const uint16_t *now, const uint16_t *before, int lines, int above, int below, int count, float *left)
{
	uint32_t costs[SHIFTS], least = UINT32_MAX, all = 0;
	int best = 0;
	compare_shifts(now, before, lines, above, below, count, LINES_OF_SUMS / LINES_AT_FIRST, -MOST_SHIFT, MOST_SHIFT, costs);
	/* Look at all lines for those that seem good. */
	for (int i = 0; i < SHIFTS_TO_TRY; i++) {
		int k = 0;
		for (int j = 1; j < SHIFTS; j++)
			k = costs[j] < costs[k] ? j : k;
		uint32_t cost[SHIFTS];
		all = compare_shifts(now, before, lines, above, below, count, 1, k - MOST_SHIFT, k - MOST_SHIFT, cost);
		if (cost[k] < least) {
			least = cost[k];
			best = k - MOST_SHIFT;
		}
		costs[k] = UINT32_MAX;
	}
	*left = all > least && all - least > LEAST_SAVED ? (float) least / (float) all : 1;
	return best;
}

/* The shift that explains most of what changed in an area, or none. Only the bits in `mask` count. */
STEP Shift
find_shift(const uint8_t *now, const uint8_t *before, size_t stride, int width, int height, Area area, uint32_t mask)
{
	/* The lines that can move there */
	const int above = at_most(area.top, MOST_SHIFT), below = at_most(height - area.bottom, MOST_SHIFT);
	const int ahead = at_most(area.left, MOST_SHIFT), behind = at_most(width - area.right, MOST_SHIFT);
	const int w = area.right - area.left, h = area.bottom - area.top, across = (w / PIXELS_OF_SUM + 7) & ~7, down = (h / PIXELS_OF_SUM + 7) & ~7;
	const size_t rows = (size_t) across * h, columns = (size_t) down * w, all_rows = rows + across * (above + below), all_columns = columns + down * (ahead + behind);
	const size_t most = rows + all_rows > columns + all_columns ? rows + all_rows : columns + all_columns;
	Shift best = { 0, 0 };
	uint16_t *const sums = most ? calloc(most, sizeof(*sums)) : NULL;
	if (!sums)
		return best;
	float least = MOST_LEFT, left;
	sum_rows(now, stride, area, mask, sums, across);
	sum_rows(before, stride, (Area) { area.left, area.top - above, area.right, area.bottom + below }, mask, sums + rows, across);
	const int y = find_distance(sums, sums + rows, h, above, below, across, &left);
	if (left < least) {
		best.y = y;
		least = left;
	}
	memset(sums, 0, most * sizeof(*sums));
	sum_columns(now, stride, area, mask, sums, down);
	sum_columns(before, stride, (Area) { area.left - ahead, area.top, area.right + behind, area.bottom }, mask, sums + columns, down);
	const int x = find_distance(sums, sums + columns, w, ahead, behind, down, &left);
	if (left < least)
		best = (Shift) { x, 0 };
	free(sums);
	return best;
}

/* ---- Pixels ---- */

/* Up to 64 bytes. The call of memcpy() would take longer. */
INLINE void
copy_short(uint8_t *to, const uint8_t *from, int n)
{
	int i = 0;
	for (; i + 16 <= n; i += 16)
		wasm_v128_store(to + i, wasm_v128_load(from + i));
	for (; i < n; i++)
		to[i] = from[i];
}

/* A row of a superblock. The calls of memcpy() would take longer. */
INLINE void
copy_row(uint8_t *to, const uint8_t *from, int side)
{
	for (int x = 0; x < side; x += 16)
		wasm_v128_store(to + x, wasm_v128_load(from + x));
}

/* A square of a plane with this many pixels in a row. Places behind its edges have the pixels there. */
STEP void
load_square(uint8_t *to, const uint8_t *plane, size_t stride, int width, int height, int x, int y, int side)
{
	/* How many of them are inside, and how many before that */
	const int first = x < 0 ? at_most(-x, side) : 0, end = width - x < side ? width - x < first ? first : width - x : side;
	for (int i = 0; i < side; i++, to += PITCH) {
		const int row = y + i < 0 ? 0 : at_most(y + i, height - 1);
		const uint8_t *const from = plane + row * stride;
		if (first)
			memset(to, from[0], first);
		copy_short(to + first, from + x + first, end - first);
		if (end < side)
			memset(to + end, from[width - 1], side - end);
	}
}

/* Pixels in the middle of two others, section 7.11.3.4: in blocks with sides of 4 pixels, and in larger ones. `next` is
 * where the next one is. */
STEP void
load_between(uint8_t *small, uint8_t *large, const uint8_t *from, int next, int side)
{
	for (int y = 0; y < side; y++, from += PITCH, small += PITCH, large += PITCH) {
		for (int x = 0; x < side; x += 8) {
#define PAIR(a, b) wasm_i16x8_add(load_low16(from + x + (a) * next), load_low16(from + x + (b) * next))
			const vec near = wasm_i16x8_mul(PAIR(0, 1), SPLAT16(38)), far = PAIR(-1, 2), farthest = PAIR(-2, 3);
#undef PAIR
			const vec all[2] = {
				wasm_i16x8_sub(near, wasm_i16x8_mul(far, SPLAT16(6))),
				wasm_i16x8_add(wasm_i16x8_sub(near, wasm_i16x8_mul(far, SPLAT16(7))), farthest),
			};
#pragma clang loop unroll(full)
			for (int i = 0; i < 2; i++) {
				/* Decoders round after the rows, and once more after the columns. */
				const vec value = next == 1 ? wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_shr(wasm_i16x8_add(all[i], SPLAT16(2)), 2), SPLAT16(8)), 4) :
					wasm_i16x8_shr(wasm_i16x8_add(all[i], SPLAT16(32)), 6);
				store_low((i ? large : small) + x, wasm_u8x16_narrow_i16x8(value, value));
			}
		}
	}
}

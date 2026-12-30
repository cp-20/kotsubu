/* Lines that go on into a block from the pixels around it, section 7.11.2.4 of the specification. The pixels have 16 bits
 * here. The encoder uses this, too. */
#pragma once
#include "lanes.h"
#include "tables.h"

/* An edge has up to 128 pixels, with the one between both edges before them. This
 * is the room for more numbers on both sides, so that vectors can start or end
 * there. */
enum { EDGE_START = 24, EDGE_SIZE = EDGE_START + 128 + 24 };

/* Rows of 8 pixels, or columns: the first one is `at` / 64 pixels away from the
 * pixels x of an edge, and each further one `slope` more. An edge with twice as
 * many pixels is `doubled`. Pixels from `last` on are the same, and those that
 * would be before the edge aren't used later. */
STEP void
follow_edge(vec *out, const int16_t *edge, int at, int slope, int count, int x, int last, int doubled)
{
	for (int i = 0; i < count; i++, at += slope) {
		if (doubled) {
			const int from = at >> 5 < -18 ? -18 : at >> 5, part = at & 31;
			const vec parts = wasm_i32x4_splat(part << 16 | (32 - part)), half = SPLAT32(16);
			const vec low = wasm_i32x4_dot_i16x8(wasm_v128_load(edge + from), parts);
			const vec high = wasm_i32x4_dot_i16x8(wasm_v128_load(edge + from + 8), parts);
			out[i] = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(low, half), 5), wasm_i32x4_shr(wasm_i32x4_add(high, half), 5));
		} else {
			const int place = (at >> 6) + x, from = place < -9 ? -9 : place > last ? last : place;
			const vec first = wasm_v128_load(edge + from), step = wasm_i16x8_sub(wasm_v128_load(edge + from + 1), first);
			/* The step times (at >> 1 & 31) / 32, and rounded */
			out[i] = wasm_i16x8_add(first, wasm_i16x8_q15mulr_sat(step, wasm_i16x8_splat((at & 62) << 9)));
		}
	}
}

/* Up to 8 rows of 8 pixels of a block at x, y, from the pixels above it and those on the left */
INLINE void
follow_edges(vec *out, const int16_t *const edges[2], int angle, int x, int y, int rows, int size, const int doubled[2])
{
	const int up = angle < 180, side = angle > 90;
	const int dx = angle < 90 ? slopes[angle] : up ? -slopes[180 - angle] : 0, dy = !side ? 0 : up ? -slopes[angle - 90] : slopes[270 - angle];
	/* How many pixels are below the ones above the block, in the first row and in the last one */
#define BELOW(row) (((-(y + (row) + 1) * dx - 1) >> 6) - x)
	const int least = !side ? 0 : up ? BELOW(0) : 8, most = !side ? 0 : up ? BELOW(rows - 1) : 8;
	vec from_left[8];
	if (least < 8)
		follow_edge(out, edges[0], (y + 1) * dx, dx, rows, x, size - 1, doubled[0]);
	if (most <= 0)
		return;
	follow_edge(from_left, edges[1], (x + 1) * dy, dy, 8, y, size - 1, doubled[1]);
	turn_eight(from_left);
	for (int i = 0; i < rows; i++)
		out[i] = least >= 8 ? from_left[i] : wasm_v128_bitselect(from_left[i], out[i], wasm_i16x8_gt(wasm_i16x8_splat(BELOW(i)), KEPT16(0, 1, 2, 3, 4, 5, 6, 7)));
#undef BELOW
}

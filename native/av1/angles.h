/* Predictions in a direction, sections 7.11.2.4 and 7.11.2.9 to 7.11.2.12 of
 * the specification. The pixels around a block have 16 bits here, for samples of
 * all sizes. */
#pragma once
#include "lanes.h"
#include "tables.h"

/* An edge has up to 128 pixels, with the one between both edges before them. This
 * is the room for more numbers on both sides, so that vectors can start or end
 * there. */
enum { EDGE_START = 24, EDGE_SIZE = EDGE_START + 128 + 24 };

/* Section 7.11.2.9: how much the pixels around a block are blurred */
static int
edge_strength(int size, int smooth, int angle)
{
	if (smooth)
		return size <= 8 ? (angle >= 40) + (angle >= 64) : size <= 16 ? (angle >= 20) + (angle >= 48) : size <= 24 && angle < 4 ? 0 : 3;
	if (size <= 8)
		return angle >= 56;
	if (size <= 16)
		return angle >= 40;
	if (size <= 24)
		return (angle >= 8) + (angle >= 16) + (angle >= 32);
	return size > 32 ? 3 : 1 + (angle >= 4) + (angle >= 32);
}

/* Pixels from `first` on, up to 16 behind the edge */
INLINE void
extend_edge(int16_t *edge, int first, int count, int pixel)
{
	for (int i = first; i < count + 16; i += 8)
		wasm_v128_store(edge + i, wasm_i16x8_splat(pixel));
}

/* Section 7.11.2.12: the first `known` pixels become means of the five around them. The others are outside of the
 * picture and have the same color as the last one in it. */
STEP void
blur_edge(int16_t *out, const int16_t *edge, int known, int count, int strength)
{
	static const uint8_t factors[3][3] = { { 8, 4, 0 }, { 6, 5, 0 }, { 4, 4, 2 } };
	const vec here = wasm_i16x8_splat(factors[strength - 1][0]), next = wasm_i16x8_splat(factors[strength - 1][1]);
	const vec far = wasm_i16x8_splat(factors[strength - 1][2]), half = SPLAT16(8);
	for (int i = 0; i < known; i += 8) {
		const vec one = wasm_i16x8_add(wasm_v128_load(edge + i - 1), wasm_v128_load(edge + i + 1));
		const vec two = wasm_i16x8_add(wasm_v128_load(edge + i - 2), wasm_v128_load(edge + i + 2));
		const vec sum = wasm_i16x8_add(wasm_i16x8_mul(wasm_v128_load(edge + i), here), wasm_i16x8_mul(one, next));
		wasm_v128_store(out + i, wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(sum, wasm_i16x8_mul(two, far)), half), 4));
	}
	out[-1] = out[-2] = edge[-1];
	extend_edge(out, known, count, (known < count ? edge : out)[count - 1]);
}

/* Section 7.11.2.11: up to 16 pixels, and one more before each of them. The
 * first one is at out[-1]. */
STEP void
double_edge(int16_t *out, const int16_t *edge, int count, int bits)
{
	const vec white = wasm_i16x8_splat((1 << bits) - 1);
	for (int i = 0; i < count; i += 8) {
		const vec here = wasm_v128_load(edge + i), near = wasm_i16x8_add(wasm_v128_load(edge + i - 1), here);
		const vec far = wasm_i16x8_add(wasm_v128_load(edge + i - 2), wasm_v128_load(edge + i + 1));
		/* (9 * near - far + 8) >> 4 */
		const vec more = wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_sub(near, far), SPLAT16(8)), 3);
		const vec between = clipped_16(wasm_i16x8_shr(wasm_i16x8_add(near, more), 1), SPLAT16(0), white);
		wasm_v128_store(out + 2 * i - 1, zip_low16(between, here));
		wasm_v128_store(out + 2 * i + 7, zip_high16(between, here));
	}
	out[-2] = edge[-1];
	out[2 * count - 2] = edge[count - 1];
	extend_edge(out, 2 * count - 1, 2 * count - 1, edge[count - 1]);
}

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

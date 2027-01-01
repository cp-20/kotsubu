/* Blocks of 4 x 4 with samples of 8 bits. Detailed pictures mostly consist of these, so
 * they have a path of their own: everything stays in registers. */
#pragma once
#include "residual.h"
#include "tables.h"

/* The samples beside a block in one vector: 8 on the left from top to bottom, and 8
 * above. The last one on the left is the corner instead, for predictions that need it.
 * Samples that don't exist repeat the ones before. */
INLINE vec
small_edges(const Block *b, const uint8_t *p, int stride, const uint8_t *left)
{
	const uint8_t *const above = p - stride, *const seventh = b->mode < 10 ? left + 7 : above - 1;
	vec v = wasm_v128_load64_lane(above, wasm_v128_load64_zero(left), 1);
	v = wasm_v128_load8_lane(seventh, v, 7);
	return wasm_i8x16_swizzle(v, kept(hevc_small_edges[(b->below > 0) + 2 * (b->right > 0) + 4 * (b->mode >= 10)]));
}

/* The predictions are two vectors with two rows each. */
INLINE void
small_planar(vec edges, vec out[2])
{
	const vec ways = KEPT16(3, 2, 1, 0, 3, 2, 1, 0);
	const vec above = pick8(edges, 8, -1, 9, -1, 10, -1, 11, -1, 8, -1, 9, -1, 10, -1, 11, -1);
	const vec below = pick8(edges, 4, -1, 4, -1, 4, -1, 4, -1, 4, -1, 4, -1, 4, -1, 4, -1);
	const vec right = pick8(edges, 12, -1, 12, -1, 12, -1, 12, -1, 12, -1, 12, -1, 12, -1, 12, -1);
	const vec first = pick8(edges, 0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1);
	const vec second = pick8(edges, 2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1);
	const vec same = wasm_i16x8_add(wasm_i16x8_mul(right, KEPT16(1, 2, 3, 4, 1, 2, 3, 4)), SPLAT16(4));
	const vec a = wasm_i16x8_add(wasm_i16x8_mul(above, KEPT16(3, 3, 3, 3, 2, 2, 2, 2)), wasm_i16x8_mul(below, KEPT16(1, 1, 1, 1, 2, 2, 2, 2)));
	/* Two rows further down */
	const vec b = wasm_i16x8_add(a, wasm_i16x8_shl(wasm_i16x8_sub(below, above), 1));
	out[0] = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(first, ways), same), a), 3);
	out[1] = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(second, ways), same), b), 3);
}

INLINE void
small_even(vec edges, int filter, vec out[2])
{
	const vec used = wasm_v128_and(edges, KEPT8(-1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0));
	const vec sums = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(used));
	const vec all = wasm_i16x8_splat((wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 2) + 4) >> 3);
	out[0] = out[1] = all;
	if (!filter)
		return;
	/* The first row and column go a quarter of the way to the samples beside them. */
	const vec above = wasm_i16x8_sub(pick8(edges, 8, -1, 9, -1, 10, -1, 11, -1, 0, -1, 1, -1, 2, -1, 3, -1), all);
	const vec first = wasm_v128_and(above, KEPT16(-1, -1, -1, -1, 0, 0, 0, 0));
	const vec a = wasm_i16x8_add(first, pick8(above, 8, 9, -1, -1, -1, -1, -1, -1, 10, 11, -1, -1, -1, -1, -1, -1));
	const vec b = pick8(above, 12, 13, -1, -1, -1, -1, -1, -1, 14, 15, -1, -1, -1, -1, -1, -1);
	out[0] = wasm_i16x8_add(all, wasm_i16x8_shr(wasm_i16x8_add(a, SPLAT16(2)), 2));
	out[1] = wasm_i16x8_add(all, wasm_i16x8_shr(wasm_i16x8_add(b, SPLAT16(2)), 2));
}

INLINE void
small_angular(vec edges, int mode, int filter, vec out[2])
{
	const vec a = wasm_i8x16_swizzle(edges, kept(hevc_small_places[mode])), b = wasm_i8x16_swizzle(edges, kept(hevc_small_places[mode] + 16));
	out[0] = between(wasm_u16x8_extend_low_u8x16(a), wasm_u16x8_extend_low_u8x16(b), kept(hevc_small_parts[mode]));
	out[1] = between(wasm_u16x8_extend_high_u8x16(a), wasm_u16x8_extend_high_u8x16(b), kept(hevc_small_parts[mode] + 8));
	if (!filter || (mode != 10 && mode != 26))
		return;
	/* The first row or column follows the samples beside it. */
	const vec corner = pick8(edges, 7, -1, 7, -1, 7, -1, 7, -1, 7, -1, 7, -1, 7, -1, 7, -1);
	const vec zero = wasm_i16x8_const_splat(0), most = SPLAT16(255);
	if (mode == 10) {
		const vec above = pick8(edges, 8, -1, 9, -1, 10, -1, 11, -1, 7, -1, 7, -1, 7, -1, 7, -1);
		out[0] = wasm_i16x8_add(out[0], wasm_i16x8_shr(wasm_i16x8_sub(above, corner), 1));
		out[0] = wasm_i16x8_min(wasm_i16x8_max(out[0], zero), most);
		return;
	}
	const vec first = pick8(edges, 0, -1, 7, -1, 7, -1, 7, -1, 1, -1, 7, -1, 7, -1, 7, -1);
	const vec second = pick8(edges, 2, -1, 7, -1, 7, -1, 7, -1, 3, -1, 7, -1, 7, -1, 7, -1);
	out[0] = wasm_i16x8_add(out[0], wasm_i16x8_shr(wasm_i16x8_sub(first, corner), 1));
	out[1] = wasm_i16x8_add(out[1], wasm_i16x8_shr(wasm_i16x8_sub(second, corner), 1));
	out[0] = wasm_i16x8_min(wasm_i16x8_max(out[0], zero), most);
	out[1] = wasm_i16x8_min(wasm_i16x8_max(out[1], zero), most);
}

/* Builds blocks from number i on, until there is one that isn't usual, and returns its
 * number. */
INLINE int
small_blocks(const Sequence *s, const Picture *picture, Tree *t, int plane, int color, int i, uint8_t *at, int stride, uint8_t *lefts)
{
	const int count = t->count[plane];
	for (; i < count; i++) {
		const Block *const b = &t->blocks[plane][i];
		if (b->size != 2 || b->kind > TRANSFORM || b->cross || (b->around & (LEFT | ABOVE | CORNER)) != (LEFT | ABOVE | CORNER))
			break;
		uint8_t *const p = at + b->y * stride + b->x, *const left = lefts + b->y;
		const vec edges = small_edges(b, p, stride, left);
		vec rows[2];
		if (b->mode > 1)
			small_angular(edges, b->mode, !color && !b->plain, rows);
		else if (b->mode)
			small_even(edges, !color, rows);
		else
			small_planar(edges, rows);
		if (b->kind == TRANSFORM) {
			int16_t *const levels = t->levels + 16 * b->levels;
			hevc_scale(s, picture, b, plane, levels, 1, 1);
			const vec even = wasm_v128_load(levels), odd = wasm_v128_load(levels + 8), zero = wasm_i16x8_const_splat(0);
			vec more[2];
			wasm_v128_store(levels, zero);
			wasm_v128_store(levels + 8, zero);
			small_transform(color ? hevc_waves_4 : hevc_sines_4, even, odd, SPLAT32(2048), 12, more);
			rows[0] = wasm_i16x8_add_sat(rows[0], more[0]);
			rows[1] = wasm_i16x8_add_sat(rows[1], more[1]);
		}
		const vec v = wasm_u8x16_narrow_i16x8(rows[0], rows[1]);
		wasm_v128_store32_lane(p, v, 0);
		wasm_v128_store32_lane(p + stride, v, 1);
		wasm_v128_store32_lane(p + 2 * stride, v, 2);
		wasm_v128_store32_lane(p + 3 * stride, v, 3);
		const vec last = wasm_u32x4_shr(v, 24), pairs = wasm_i16x8_narrow_i32x4(last, last);
		wasm_v128_store32_lane(left, wasm_u8x16_narrow_i16x8(pairs, pairs), 0);
	}
	return i;
}

STEP int
small_blocks_of_brightness(const Sequence *s, const Picture *picture, Tree *t, int i, uint8_t *at, int stride, uint8_t *left)
{
	return small_blocks(s, picture, t, 0, 0, i, at, stride, left);
}

STEP int
small_blocks_of_colors(const Sequence *s, const Picture *picture, Tree *t, int plane, int i, uint8_t *at, int stride, uint8_t *left)
{
	return small_blocks(s, picture, t, plane, 1, i, at, stride, left);
}

/* The pixels of a superblock, and predictions from the ones next to a block,
 * section 7.11 of the specification
 *
 * All sizes and distances are constants here, so that loads don't need any
 * calculations. A block is replaced by what decoders get as soon as it is
 * coded, and then the next ones are predicted from it. */
#pragma once
#include <string.h>
#include <stdlib.h>
#include "encoder-waves.h"

enum {
	CORNER = PITCH + 16,         /* the first pixel. Before it, there are the ones above and on the left. */
	PLANE_BYTES = (SIDE + 1) * PITCH,
	/* Planes */
	LUMA = 0, BLUE = 1, RED = 2, PLANES = 3,
};

/* The pixels above and on the left of a block with sides of up to 32 */
typedef struct {
	vec above[2], left[2];
} Edges;

INLINE void
store_low(void *to, vec x)
{
	wasm_v128_store64_lane(to, x, 0);
}

INLINE vec
bytes_of(int value)
{
	return wasm_i8x16_splat((int8_t) value);
}

/* n numbers from one column, up to 16, the last one first: then the others
 * need no check of their own. */
INLINE vec
column_of(const uint8_t *p, int n)
{
	vec x = wasm_i8x16_const_splat(0);
#define FROM(i) if (i < n) x = wasm_v128_load8_lane(p + i * PITCH, x, i)
	FROM(15); FROM(14); FROM(13); FROM(12); FROM(11); FROM(10); FROM(9); FROM(8);
	FROM(7); FROM(6); FROM(5); FROM(4); FROM(3); FROM(2); FROM(1); FROM(0);
#undef FROM
	return x;
}

/* For a size n of 4 to 32. Pixels outside of the picture have the values which
 * the specification defines. */
INLINE void
load_edges(Edges *e, const uint8_t *at, int n, int has_above, int has_left)
{
	const uint8_t *const row = at - PITCH;
	if (n == 4)
		e->above[0] = wasm_v128_load32_zero(row);
	else if (n == 8)
		e->above[0] = wasm_v128_load64_zero(row);
	else
		e->above[0] = wasm_v128_load(row);
	e->left[0] = column_of(at - 1, n < 16 ? n : 16);
	if (n == 32) {
		e->above[1] = wasm_v128_load(row + 16);
		e->left[1] = column_of(at - 1 + 16 * PITCH, 16);
	}
	if (__builtin_expect(!has_above, 0))
		e->above[0] = e->above[1] = bytes_of(has_left ? at[-1] : 127);
	if (__builtin_expect(!has_left, 0))
		e->left[0] = e->left[1] = bytes_of(has_above ? at[-PITCH] : 129);
}

INLINE int
total(vec sums)
{
	sums = wasm_i32x4_add(sums, swap_halves(sums));
	return wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 1);
}

INLINE int
sum16(vec x)
{
	return total(wasm_i32x4_dot_i16x8(x, SPLAT16(1)));
}

/* The sum of n bytes at the start of one or two vectors */
INLINE int
sum_of(const vec *x, int n)
{
	vec sum = wasm_u16x8_extadd_pairwise_u8x16(n == 4 ? wasm_v128_and(x[0], wasm_u32x4_const(-1, 0, 0, 0)) :
		n == 8 ? low_halves(x[0], wasm_i8x16_const_splat(0)) : x[0]);
	if (n == 32)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(x[1]));
	return sum16(sum);
}

/* The mean of the pixels at the sides that exist */
INLINE int
flat_value(const Edges *e, int n, int has_above, int has_left)
{
	if (__builtin_expect(has_above && has_left, 1))
		return (sum_of(e->above, n) + sum_of(e->left, n) + n) / (2 * n);
	if (has_above || has_left)
		return (sum_of(has_above ? e->above : e->left, n) + n / 2) / n;
	return 128;
}

/* The same for a color, of which nothing else is needed from these sides */
INLINE int
flat_color(const uint8_t *at, int n, int has_above, int has_left)
{
	int above = 0, left = 0;
	if (n == 4) {
		const uint8_t *const p = at - 1, *const q = at - PITCH;
		left = p[3 * PITCH] + p[2 * PITCH] + p[PITCH] + p[0];
		above = q[3] + q[2] + q[1] + q[0];
	}
	else for (int i = 0; i < n; i += 8) {
		const uint8_t *const p = at - 1 + i * PITCH;
		left += p[7 * PITCH] + p[6 * PITCH] + p[5 * PITCH] + p[4 * PITCH] + p[3 * PITCH] + p[2 * PITCH] + p[PITCH] + p[0];
		above += sum16(load_low16(at - PITCH + i));
	}
	if (__builtin_expect(has_above && has_left, 1))
		return (above + left + n) / (2 * n);
	return has_above || has_left ? ((has_above ? above : left) + n / 2) / n : 128;
}

enum Mode { FLAT, FROM_ABOVE, FROM_LEFT, MODES = 13, FROM_LUMA = MODES };

/* Fill a block. The pixels of modes which aren't used are zero in `base`, which
 * is the same in all rows, and in `left`. */
INLINE void
fill(uint8_t *at, int n, const vec *base, const vec *left)
{
	for (int y = n - 1; y >= 0; y--) {
		const vec row = wasm_i8x16_splat(((const uint8_t *) left)[y]);
		if (n == 4)
			wasm_v128_store32_lane(at + y * PITCH, wasm_v128_or(base[0], row), 0);
		else if (n == 8)
			store_low(at + y * PITCH, wasm_v128_or(base[0], row));
		else
			wasm_v128_store(at + y * PITCH, wasm_v128_or(base[0], row));
		if (n == 32)
			wasm_v128_store(at + y * PITCH + 16, wasm_v128_or(base[1], row));
	}
}

INLINE vec
only_if(int condition, vec x)
{
	return wasm_v128_and(x, wasm_i8x16_splat(condition ? -1 : 0));
}

/* n is 4, 8, 16 or 32. */
INLINE void
fill_flat(uint8_t *at, int n, int value)
{
	const vec x = bytes_of(value);
	if (n == 4) {
		for (int i = 3; i >= 0; i--)
			wasm_v128_store32_lane(at + i * PITCH, x, 0);
		return;
	}
	for (int y = 0; y < n; y += 8, at += 8 * PITCH) {
		if (n == 8) {
			for (int i = 7; i >= 0; i--)
				store_low(at + i * PITCH, x);
		}
		else for (int part = 0; part < n; part += 16) {
			for (int i = 7; i >= 0; i--)
				wasm_v128_store(at + i * PITCH + part, x);
		}
	}
}

INLINE void
fill_mode(uint8_t *at, int n, const Edges *e, enum Mode mode, int flat)
{
	const int parts = n == 32 ? 2 : 1;
	vec base[2], left[2];
	const vec same = only_if(mode == FLAT, bytes_of(flat));
	for (int i = 0; i < parts; i++) {
		base[i] = wasm_v128_or(only_if(mode == FROM_ABOVE, e->above[i]), same);
		left[i] = only_if(mode == FROM_LEFT, e->left[i]);
	}
	fill(at, n, base, left);
}

/* 8 times the brightness for 8 samples of a color. If colors are halved, each of them belongs to 2 x 2 pixels. */
INLINE vec
luma_beside(const uint8_t *at, int halved)
{
	if (!halved)
		return wasm_i16x8_shl(load_low16(at), 3);
	const vec sum = wasm_i16x8_add(wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(at)), wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(at + PITCH)));
	return wasm_i16x8_add(sum, sum);
}

/* Section 7.11.5: a flat value and the differences of the brightness from its
 * mean, with a factor in 1 / 8 for each color. Returns 0 and changes nothing if
 * a pixel would leave its range: then it can't be calculated with waves. n is the
 * side of the block of colors. */
INLINE int
fill_from(uint8_t *const at[PLANES], int n, int halved, const int flat[2], const int factors[2])
{
	vec sum = wasm_i32x4_const_splat(0), least = wasm_i16x8_const_splat(0x7fff), most = wasm_i16x8_const_splat(0);
	const vec used = n == 4 ? wasm_i64x2_const(-1, 0) : wasm_i64x2_const(-1, -1);
	const int rows = n < 8 ? n : 8;
#define BESIDE(x, y) luma_beside(at[LUMA] + ((y) * PITCH + (x)) * (1 + halved), halved)
	for (int y = 0; y < n; y += 8) {
		for (int x = 0; x < n; x += 8) {
			for (int i = rows - 1; i >= 0; i--) {
				vec row = BESIDE(x, y + i);
				if (n == 4)
					row = low_halves(row, row);
				sum = wasm_i32x4_add(sum, wasm_u32x4_extadd_pairwise_u16x8(wasm_v128_and(row, used)));
				least = wasm_i16x8_min(least, row);
				most = wasm_i16x8_max(most, row);
			}
		}
	}
	const vec mean = wasm_i16x8_splat((total(sum) + n * n / 2) / (n * n));
	const vec size[2] = { wasm_i16x8_splat(abs(factors[0]) << 9), wasm_i16x8_splat(abs(factors[1]) << 9) };
	const vec sign[2] = { wasm_i16x8_splat(factors[0] >> 31), wasm_i16x8_splat(factors[1] >> 31) };
	const vec base[2] = { wasm_i16x8_splat(flat[0]), wasm_i16x8_splat(flat[1]) };
#define FROM_PIXELS(luma, k) ({ \
	const vec x_ = wasm_i16x8_sub(luma, mean), turned_ = wasm_v128_xor(wasm_i16x8_shr(x_, 15), sign[k]); \
	wasm_i16x8_add(base[k], wasm_i16x8_sub(wasm_v128_xor(times(wasm_i16x8_abs(x_), size[k]), turned_), turned_)); \
})
	const vec ends = wasm_v128_or(wasm_v128_or(FROM_PIXELS(least, 0), FROM_PIXELS(most, 0)),
		wasm_v128_or(FROM_PIXELS(least, 1), FROM_PIXELS(most, 1)));
	if (wasm_v128_any_true(wasm_v128_and(ends, SPLAT16(-256))))
		return 0;
	for (int y = 0; y < n; y += 8) {
		for (int x = 0; x < n; x += 8) {
			const int from = y * PITCH + x;
			for (int i = rows - 1; i >= 0; i--) {
				const vec luma = BESIDE(x, y + i), u = FROM_PIXELS(luma, 0), v = FROM_PIXELS(luma, 1);
				const vec both = wasm_u8x16_narrow_i16x8(u, v);
				if (n == 4) {
					wasm_v128_store32_lane(at[BLUE] + from + i * PITCH, both, 0);
					wasm_v128_store32_lane(at[RED] + from + i * PITCH, both, 2);
				}
				else {
					wasm_v128_store64_lane(at[BLUE] + from + i * PITCH, both, 0);
					wasm_v128_store64_lane(at[RED] + from + i * PITCH, both, 1);
				}
			}
		}
	}
#undef FROM_PIXELS
#undef BESIDE
	return 1;
}

STEP int
fill_from_luma(uint8_t *const at[PLANES], int n, const int flat[2], const int factors[2])
{
	return fill_from(at, n, 0, flat, factors);
}

STEP int
fill_from_more_luma(uint8_t *const at[PLANES], int n, const int flat[2], const int factors[2])
{
	return n == 4 ? fill_from(at, 4, 1, flat, factors) : fill_from(at, n, 1, flat, factors);
}

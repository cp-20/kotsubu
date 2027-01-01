/* Turns levels into differences to the prediction, and adds these: ITU-T H.265,
 * sections 8.6.2 to 8.6.6.
 *
 * Levels are in squares of 4 x 4. The first half of a square has pairs from rows 0 and
 * 2, the second one from rows 1 and 3, for the columns 0, 2, 1 and 3. So the first
 * step can multiply and add pairs at once, and its results are pairs for the second
 * step. */
#pragma once
#include "samples.h"

/* The same pair of factors four times */
INLINE vec
pair_at(const int16_t *p)
{
	/* See kept(). */
	return wasm_i32x4_splat(*(const volatile int32_t *) p);
}

#define add32 wasm_i32x4_add
#define dot16 wasm_i32x4_dot_i16x8

/* The first step for 8 columns, which are in two squares side by side. `h` squares
 * from the top have levels, and rows of squares are `next` apart. Half of the waves are
 * symmetric, and the others have the opposite sign on the other side. */
INLINE void
first_step(int n, const int16_t *waves, int h, const int16_t *levels, int next, int16_t *out)
{
	vec even[8][2], odd[8][2];
	for (int i = 0; i < h; i++)
		for (int j = 0; j < 2; j++) {
			even[i][j] = wasm_v128_load(levels + i * next + 16 * j);
			odd[i][j] = wasm_v128_load(levels + i * next + 16 * j + 8);
		}
	for (int y = 0; y < n / 2; y++) {
		const vec one = pair_at(waves + 2 * y), two = pair_at(waves + n * n / 4 + 2 * y), half = SPLAT32(64);
		vec a = add32(dot16(even[0][0], one), half), b = add32(dot16(even[0][1], one), half);
		vec c = dot16(odd[0][0], two), d = dot16(odd[0][1], two);
		for (int i = 1; i < h; i++) {
			const vec three = pair_at(waves + i * n + 2 * y), four = pair_at(waves + n * n / 4 + i * n + 2 * y);
			a = add32(a, dot16(even[i][0], three));
			b = add32(b, dot16(even[i][1], three));
			c = add32(c, dot16(odd[i][0], four));
			d = add32(d, dot16(odd[i][1], four));
		}
		wasm_v128_store(out + y * n, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(add32(a, c), 7), wasm_i32x4_shr(add32(b, d), 7)));
		wasm_v128_store(out + (n - 1 - y) * n, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_sub(a, c), 7), wasm_i32x4_shr(wasm_i32x4_sub(b, d), 7)));
	}
}

/* The second step for a row, where `w` squares have frequencies */
INLINE void
second_step(int n, const int16_t *waves, int w, const int16_t *in, vec half, int shift, vec out[4])
{
	vec even[4], odd[4];
	for (int i = 0; i < w; i += 2) {
		const vec v = wasm_v128_load(in + 4 * i);
		const vec one = wasm_i32x4_shuffle(v, v, 0, 0, 0, 0), two = wasm_i32x4_shuffle(v, v, 1, 1, 1, 1);
		const vec three = wasm_i32x4_shuffle(v, v, 2, 2, 2, 2), four = wasm_i32x4_shuffle(v, v, 3, 3, 3, 3);
		for (int j = 0; j < n / 8; j++) {
			const int16_t *const first = waves + i * n + 8 * j, *const second = first + n * n / 4;
			const vec a = dot16(one, kept(first)), b = dot16(two, kept(second));
			even[j] = add32(a, i ? even[j] : half);
			odd[j] = i ? add32(b, odd[j]) : b;
			if (i + 1 < w) {
				even[j] = add32(even[j], dot16(three, kept(first + n)));
				odd[j] = add32(odd[j], dot16(four, kept(second + n)));
			}
		}
	}
	vec near[4], far[4];
	for (int j = 0; j < n / 8; j++) {
		const vec v = wasm_i32x4_shr(wasm_i32x4_sub(even[j], odd[j]), shift);
		near[j] = wasm_i32x4_shr(add32(even[j], odd[j]), shift);
		far[n / 8 - 1 - j] = wasm_i32x4_shuffle(v, v, 3, 2, 1, 0);
	}
	if (n == 8) {
		out[0] = wasm_i16x8_narrow_i32x4(near[0], far[0]);
		return;
	}
	for (int j = 0; j < n / 8; j += 2) {
		out[j / 2] = wasm_i16x8_narrow_i32x4(near[j], near[j + 1]);
		out[n / 16 + j / 2] = wasm_i16x8_narrow_i32x4(far[j], far[j + 1]);
	}
}

/* Adds differences to n samples. */
INLINE void
NAME(add_row)(Sample *p, const vec *v, int n, vec most)
{
	if (n == 8) {
		NAME(put)(p, NAME(limits)(wasm_i16x8_add_sat(NAME(wide)(p), v[0]), most), 8);
		return;
	}
	for (int x = 0; x < n; x += 16) {
		vec a, b;
		if (BYTES) {
			const vec both = wasm_v128_load(p + x);
			a = wasm_u16x8_extend_low_u8x16(both);
			b = wasm_u16x8_extend_high_u8x16(both);
		} else {
			a = NAME(wide)(p + x);
			b = NAME(wide)(p + x + 8);
		}
		a = NAME(limits)(wasm_i16x8_add_sat(a, v[x >> 3]), most);
		b = NAME(limits)(wasm_i16x8_add_sat(b, v[(x >> 3) + 1]), most);
		NAME(put_two)(p + x, a, b);
	}
}

/* The second step for all rows */
INLINE void
NAME(second_steps)(int n, const int16_t *waves, int w, const int16_t *in, int bits, Sample *p, int stride)
{
	const vec half = wasm_i32x4_splat(1 << (19 - bits)), most = wasm_i16x8_splat((1 << bits) - 1);
	for (int y = 0; y < n; y++) {
		vec out[4];
		second_step(n, waves, w, in + y * n, half, BYTES ? 12 : 20 - bits, out);
		NAME(add_row)(p + y * stride, out, n, most);
	}
}

INLINE void
clear_levels(int16_t *levels, int w, int h, int next)
{
	const vec zero = wasm_i16x8_const_splat(0);
	for (int i = 0; i < h; i++)
		for (int j = 0; j < w; j++) {
			wasm_v128_store(levels + i * next + 16 * j, zero);
			wasm_v128_store(levels + i * next + 16 * j + 8, zero);
		}
}

/* All of it for a block of n x n. The squares with levels are in the first w columns
 * and h rows of squares. */
INLINE void
NAME(transform)(int n, const int16_t *waves, int w, int h, int16_t *levels, int bits, Sample *p, int stride)
{
	int16_t rows[32 * 32] ALIGNED;
	const int next = 4 * n, columns = w <= 2 ? w : w <= 4 ? 4 : 8;
	for (int i = 0; i < columns; i += 2) {
		const int16_t *const from = levels + 16 * i;
		int16_t *const to = rows + 4 * i;
		if (h == 1)
			first_step(n, waves, 1, from, next, to);
		else if (h == 2)
			first_step(n, waves, 2, from, next, to);
		else if (n == 16 || (n == 32 && h <= 4))
			first_step(n, waves, 4, from, next, to);
		else if (n == 32)
			first_step(n, waves, 8, from, next, to);
	}
	clear_levels(levels, w, h, next);
	if (columns == 1)
		NAME(second_steps)(n, waves, 1, rows, bits, p, stride);
	else if (columns == 2)
		NAME(second_steps)(n, waves, 2, rows, bits, p, stride);
	else if (n > 8 && columns == 4)
		NAME(second_steps)(n, waves, 4, rows, bits, p, stride);
	else if (n == 32)
		NAME(second_steps)(n, waves, 8, rows, bits, p, stride);
}

/* The same number is added to all samples. */
INLINE void
NAME(add_same)(int value, int n, int bits, Sample *p, int stride)
{
	if (BYTES) {
		const vec more = wasm_u8x16_narrow_i16x8(wasm_i16x8_splat(value), wasm_i16x8_splat(value));
		const vec less = wasm_u8x16_narrow_i16x8(wasm_i16x8_splat(-value), wasm_i16x8_splat(-value));
		for (int y = 0; y < n; y++)
			for (int x = 0; x < n; x += 16) {
				Sample *const at = p + y * stride + x;
				const vec v = wasm_u8x16_sub_sat(wasm_u8x16_add_sat(n == 8 ? wasm_v128_load64_zero(at) : wasm_v128_load(at), more), less);
				if (n == 8)
					wasm_v128_store64_lane(at, v, 0);
				else
					wasm_v128_store(at, v);
			}
		return;
	}
	const vec v = wasm_i16x8_splat(value), most = wasm_i16x8_splat((1 << bits) - 1);
	for (int y = 0; y < n; y++)
		for (int x = 0; x < n; x += 8)
			NAME(put)(p + y * stride + x, NAME(limits)(wasm_i16x8_add_sat(NAME(wide)(p + y * stride + x), v), most), 8);
}

/* A transform of 4 x 4, for which `waves` has the factors for all samples. Returns two
 * rows in each vector. */
INLINE void
small_transform(const int16_t *waves, vec even, vec odd, vec half, int shift, vec out[2])
{
	vec v[4];
	for (int y = 0; y < 4; y++) {
		const vec sum = add32(dot16(even, pair_at(waves + 2 * y)), dot16(odd, pair_at(waves + 8 + 2 * y)));
		v[y] = wasm_i32x4_shr(add32(sum, SPLAT32(64)), 7);
	}
	for (int i = 0; i < 2; i++) {
		const vec rows = wasm_i16x8_narrow_i32x4(v[2 * i], v[2 * i + 1]), first = kept(waves), second = kept(waves + 8);
		const vec a = add32(dot16(wasm_i32x4_shuffle(rows, rows, 0, 0, 0, 0), first), dot16(wasm_i32x4_shuffle(rows, rows, 1, 1, 1, 1), second));
		const vec b = add32(dot16(wasm_i32x4_shuffle(rows, rows, 2, 2, 2, 2), first), dot16(wasm_i32x4_shuffle(rows, rows, 3, 3, 3, 3), second));
		out[i] = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(add32(a, half), shift), wasm_i32x4_shr(add32(b, half), shift));
	}
}

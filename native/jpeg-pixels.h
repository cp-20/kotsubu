/* From JPEG coefficients to BGRA pixels. */
#pragma once
#include <stdint.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"

/* n rounded up to a power of two. All functions for a row work on groups of 8
 * samples or more, so they also read and write what is behind the last one. */
#define UP(n, by) (((n) + (by) - 1) & -(by))
/* A loop which passes such groups */
#define GROUPS(x, n, by, ...) LOOP( \
	writes(x, __VA_ARGS__) \
	keeps((x) >= 0 && (x) < (n) + (by) && !((x) & ((by) - 1))) \
	lessens((n) - (x)) \
)
/* Blocks and samples from a row to the next */
enum { MOST_BLOCKS = 1 << 14, LONGEST_ROW = 1 << 18 };

/* ---- Inverse transforms ----
 *
 * A block becomes n x n samples for n = 1, 2, 4 or 8. For less than 8, only
 * the n x n lowest frequencies are used. Together with the later reduction
 * this is closer to a reduction of the whole picture than averages of its
 * samples, and the other coefficients need not be decoded.
 *
 * The rows of a block are its horizontal frequencies: the first pass then needs
 * no transposition. */

/* Eight 16-bit values to samples in the lower half */
INLINE vec
samples(vec v)
{
	return wasm_i8x16_add(wasm_i8x16_narrow_i16x8(v, v), SPLAT8(-128));
}

INLINE void
store_half(uint8_t *p, vec v)
{
	wasm_v128_store64_lane(p, v, 0);
}

/* The averages are the first coefficients times 1/8. */
STEP void
inverse_1(const int16_t *in, const int16_t *quant, int blocks, uint8_t *out)
PROMISE(
	needs(blocks >= 0 && blocks <= MOST_BLOCKS && object(quant, 128))
	needs(object(in, sizeof(*in) * UP(blocks, 8)) && object(out, UP(blocks, 8)))
	writes(whole(out))
)
{
	const vec q = wasm_i16x8_splat(quant[0]), half = SPLAT16(4);
	for (int x = 0; x < blocks; x += 8)
	GROUPS(x, blocks, 8, whole(out))
		store_half(out + x, samples(wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_mul(wasm_v128_load(in + x), q), half), 3)));
}

STEP void
inverse_2(const int16_t *in, const int16_t *quant, int blocks, uint8_t *out, size_t stride)
PROMISE(
	needs(blocks >= 0 && blocks <= MOST_BLOCKS && stride <= LONGEST_ROW && object(quant, 128))
	needs(object(in, 4 * sizeof(*in) * UP(blocks, 4)) && object(out, stride + 2 * UP(blocks, 4)))
	writes(whole(out))
)
{
	const vec q0 = wasm_i32x4_splat((uint16_t) quant[0] | (uint32_t) quant[1] << 16);
	const vec q1 = wasm_i32x4_splat((uint16_t) quant[8] | (uint32_t) quant[9] << 16);
	const vec half = PAIR16(4, 0);
	for (int x = 0; x < blocks; x += 4)
	GROUPS(x, blocks, 4, whole(out))
	{
		/* The first and the second rows of four blocks */
		const vec two = wasm_v128_load(in + 4 * x), more = wasm_v128_load(in + 4 * x + 8);
		const vec even = wasm_i32x4_shuffle(two, more, 0, 2, 4, 6), odd = wasm_i32x4_shuffle(two, more, 1, 3, 5, 7);
		const vec a = wasm_i16x8_add(wasm_i16x8_mul(even, q0), half), b = wasm_i16x8_mul(odd, q1);
		const vec left = wasm_i16x8_add(a, b), right = wasm_i16x8_sub(a, b);
		/* The average of both rows, and half of their difference */
		const vec mean = wasm_i16x8_shuffle(left, wasm_i32x4_shl(right, 16), 0, 9, 2, 11, 4, 13, 6, 15);
		const vec change = wasm_i16x8_shuffle(wasm_u32x4_shr(left, 16), right, 0, 9, 2, 11, 4, 13, 6, 15);
		store_half(out + 2 * x, samples(wasm_i16x8_shr(wasm_i16x8_add(mean, change), 3)));
		store_half(out + 2 * x + stride, samples(wasm_i16x8_shr(wasm_i16x8_sub(mean, change), 3)));
	}
}

/* sqrt(2) * cos(pi / 8) and sqrt(2) * sin(pi / 8), with 13 bits */
enum { C1 = 10703, C3 = 4433 };

/* 32-bit sums of a pair of inputs for all eight columns, back to 16 bits */
#define COMBINE(low, high, c, round, shift) \
	wasm_i16x8_narrow_i32x4( \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(low, c), round), shift), \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(high, c), round), shift))

/* Twice the transform of four values. The input has `more` bits less behind
 * the point than the output. */
INLINE void
pass_4(vec *v, int more)
{
	const vec even = PAIR16(C1, C3), odd = PAIR16(C3, -C1), round = more ? SPLAT32(1 << 9) : SPLAT32(1 << 12);
	const vec low = zip_low16(v[1], v[3]), high = zip_high16(v[1], v[3]);
	const vec p = COMBINE(low, high, even, round, 13 - more), q = COMBINE(low, high, odd, round, 13 - more);
	const vec a = wasm_i16x8_shl(wasm_i16x8_add(v[0], v[2]), more), b = wasm_i16x8_shl(wasm_i16x8_sub(v[0], v[2]), more);
	v[0] = wasm_i16x8_add(a, p);
	v[1] = wasm_i16x8_add(b, q);
	v[2] = wasm_i16x8_sub(b, q);
	v[3] = wasm_i16x8_sub(a, p);
}

STEP void
inverse_4(const int16_t *in, const int16_t *quant, int blocks, uint8_t *out, size_t stride)
PROMISE(
	needs(blocks >= 0 && blocks <= MOST_BLOCKS && stride <= LONGEST_ROW && object(quant, 128))
	needs(object(in, 16 * sizeof(*in) * UP(blocks, 2)) && object(out, 3 * stride + 4 * UP(blocks, 2)))
	writes(whole(out))
)
{
	const vec q0 = low_halves(wasm_v128_load(quant), wasm_v128_load(quant + 8));
	const vec q1 = low_halves(wasm_v128_load(quant + 16), wasm_v128_load(quant + 24));
	for (int x = 0; x < blocks; x += 2)
	GROUPS(x, blocks, 2, whole(out))
	{
		/* Two rows of each block */
		const int16_t *const two = in + 16 * x;
		const vec e = wasm_i16x8_mul(wasm_v128_load(two), q0), f = wasm_i16x8_mul(wasm_v128_load(two + 8), q1);
		const vec g = wasm_i16x8_mul(wasm_v128_load(two + 16), q0), h = wasm_i16x8_mul(wasm_v128_load(two + 24), q1);
		vec v[4] = { low_halves(e, g), high_halves(e, g), low_halves(f, h), high_halves(f, h) };
		pass_4(v, 3);
		/* Transpose both blocks. */
		const vec a = zip_low16(v[0], v[1]), b = zip_low16(v[2], v[3]);
		const vec c = zip_high16(v[0], v[1]), d = zip_high16(v[2], v[3]);
		const vec a0 = zip_low32(a, b), a1 = zip_high32(a, b), b0 = zip_low32(c, d), b1 = zip_high32(c, d);
		v[0] = wasm_i16x8_add(low_halves(a0, b0), SPLAT16(32));
		v[1] = high_halves(a0, b0);
		v[2] = low_halves(a1, b1);
		v[3] = high_halves(a1, b1);
		pass_4(v, 0);
		for (int i = 0; i < 4; i++)
		COUNTS(i, 4, whole(out))
			store_half(out + 4 * x + i * stride, samples(wasm_i16x8_shr(v[i], 6)));
	}
}

/* The usual transform by Loeffler, Ligtenberg and Moschytz, written as sums
 * of products: with the same constants and shifts, the result is the same as
 * from libjpeg if the passes are in the other order. */
INLINE void
half_8(const vec *pairs, vec *sums, vec round, int shift)
{
	const vec a = wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[0], PAIR16(8192, 8192)), round);
	const vec b = wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[0], PAIR16(8192, -8192)), round);
	const vec c = wasm_i32x4_dot_i16x8(pairs[1], PAIR16(10703, 4433));
	const vec d = wasm_i32x4_dot_i16x8(pairs[1], PAIR16(4433, -10704));
	const vec even[4] = { wasm_i32x4_add(a, c), wasm_i32x4_add(b, d), wasm_i32x4_sub(b, d), wasm_i32x4_sub(a, c) };
	const vec odd[4] = {
		wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[2], PAIR16(11363, 9633)), wasm_i32x4_dot_i16x8(pairs[3], PAIR16(6437, 2260))),
		wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[2], PAIR16(9633, -2259)), wasm_i32x4_dot_i16x8(pairs[3], PAIR16(-11362, -6436))),
		wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[2], PAIR16(6437, -11362)), wasm_i32x4_dot_i16x8(pairs[3], PAIR16(2261, 9633))),
		wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs[2], PAIR16(2260, -6436)), wasm_i32x4_dot_i16x8(pairs[3], PAIR16(9633, -11363))),
	};
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(sums))
	{
		sums[i] = wasm_i32x4_shr(wasm_i32x4_add(even[i], odd[i]), shift);
		sums[7 - i] = wasm_i32x4_shr(wasm_i32x4_sub(even[i], odd[i]), shift);
	}
}

INLINE void
pass_8(vec *v, vec round, int shift)
{
	const vec low[4] = { zip_low16(v[0], v[4]), zip_low16(v[2], v[6]), zip_low16(v[1], v[3]), zip_low16(v[5], v[7]) };
	const vec high[4] = { zip_high16(v[0], v[4]), zip_high16(v[2], v[6]), zip_high16(v[1], v[3]), zip_high16(v[5], v[7]) };
	vec a[8], b[8];
	half_8(low, a, round, shift);
	half_8(high, b, round, shift);
	for (int i = 0; i < 8; i++)
	COUNTS(i, 8, whole(v))
		v[i] = wasm_i16x8_narrow_i32x4(a[i], b[i]);
}

INLINE void
transpose_8(vec *v)
{
	vec a[8], b[8];
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(a))
	{
		a[2 * i] = zip_low16(v[2 * i], v[2 * i + 1]);
		a[2 * i + 1] = zip_high16(v[2 * i], v[2 * i + 1]);
	}
	for (int i = 0; i < 2; i++)
	COUNTS(i, 2, whole(b))
	{
		b[4 * i] = zip_low32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 1] = zip_high32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 2] = zip_low32(a[4 * i + 1], a[4 * i + 3]);
		b[4 * i + 3] = zip_high32(a[4 * i + 1], a[4 * i + 3]);
	}
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(v))
	{
		v[2 * i] = low_halves(b[i], b[i + 4]);
		v[2 * i + 1] = high_halves(b[i], b[i + 4]);
	}
}

INLINE void
inverse_8(const int16_t *in, const int16_t *quant, uint8_t *out, size_t stride)
PROMISE(
	needs(object(in, 128) && object(quant, 128) && stride <= LONGEST_ROW && object(out, 7 * stride + 8))
	writes(whole(out))
)
{
	vec v[8];
	for (int i = 0; i < 8; i++)
	COUNTS(i, 8, whole(v))
		v[i] = wasm_i16x8_mul(wasm_v128_load(in + 8 * i), wasm_v128_load(quant + 8 * i));
	pass_8(v, SPLAT32(1 << 10), 11);
	transpose_8(v);
	pass_8(v, SPLAT32(1 << 17), 18);
	for (int i = 0; i < 8; i++)
	COUNTS(i, 8, whole(out))
		store_half(out + i * stride, samples(v[i]));
}

/* ---- Rows ----
 *
 * These have no promises. Two of the rows that they read can be the same one, so
 * they are a part of the proof of their caller. */

/* Interpolate reduced samples like libjpeg: the nearest one counts three
 * times as much as the next, in each reduced direction. The result has twice
 * the width if wide is set. far is the next row, or NULL. below: whether it
 * is the one below. sums has room for n + 24 values. */
STEP void
enlarge(uint8_t *out, const uint8_t *near, const uint8_t *far, int n, int wide, int below, int16_t *sums)
{
	const vec three = SPLAT16(3);
	if (!wide) {
		const vec bias = wasm_i16x8_splat(1 + below);
		for (int x = 0; x < n; x += 8)
		GROUPS(x, n, 8, whole(out))
		{
			const vec a = wasm_u16x8_load8x8(near + x), b = wasm_u16x8_load8x8(far + x);
			const vec v = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(a, three), b), bias), 2);
			store_half(out + x, wasm_u8x16_narrow_i16x8(v, v));
		}
		return;
	}
	int16_t *const row = sums + 1;
	for (int x = 0; x < n; x += 8)
	GROUPS(x, n, 8, whole(sums))
	{
		vec v = wasm_u16x8_load8x8(near + x);
		if (far)
			v = wasm_i16x8_add(wasm_i16x8_mul(v, three), wasm_u16x8_load8x8(far + x));
		wasm_v128_store(row + x, v);
	}
	row[-1] = row[0];
	row[n] = row[n - 1];
	const int shift = far ? 4 : 2;
	const vec first = wasm_i16x8_splat(far ? 8 : 1), second = wasm_i16x8_splat(far ? 7 : 2);
	for (int x = 0; x < n; x += 8)
	GROUPS(x, n, 8, whole(out))
	{
		const vec v = wasm_i16x8_mul(wasm_v128_load(row + x), three);
		const vec a = wasm_i16x8_add(wasm_i16x8_add(v, wasm_v128_load(row + x - 1)), first);
		const vec b = wasm_i16x8_add(wasm_i16x8_add(v, wasm_v128_load(row + x + 1)), second);
		/* Each result has eight bits, so both fit into one lane. */
		wasm_v128_store(out + 2 * x, wasm_v128_or(wasm_u16x8_shr(a, shift), wasm_i16x8_shl(wasm_u16x8_shr(b, shift), 8)));
	}
}

INLINE vec
green(vec pairs)
{
	return wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(pairs, PAIR16(-11277, 9367)), SPLAT32(16384)), 15);
}

/* Eight pixels to four vectors of 16-bit samples: blue, green, red, and
 * nothing for alpha. The results are those of libjpeg. */
INLINE void
to_bgra(uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v)
{
	const vec bias = SPLAT16(128), luma = wasm_u16x8_load8x8(y);
	const vec cb = wasm_i16x8_sub(wasm_u16x8_load8x8(u), bias), cr = wasm_i16x8_sub(wasm_u16x8_load8x8(v), bias);
	/* The factors are 1.772, 1.402, -0.34414 and -0.71414. Only what is
	 * beyond an integer goes through a rounded product. */
	const vec b = wasm_i16x8_add(wasm_i16x8_add(luma, wasm_i16x8_shl(cb, 1)), wasm_i16x8_q15mulr_sat(cb, SPLAT16(-7471)));
	const vec r = wasm_i16x8_add(wasm_i16x8_add(luma, cr), wasm_i16x8_q15mulr_sat(cr, SPLAT16(13173)));
	const vec g = wasm_i16x8_add(wasm_i16x8_sub(luma, cr),
		wasm_i16x8_narrow_i32x4(green(zip_low16(cb, cr)), green(zip_high16(cb, cr))));
	const vec br = wasm_u8x16_narrow_i16x8(b, r), ga = wasm_u8x16_narrow_i16x8(g, SPLAT16(255));
	const vec bg = zip_low8(br, ga), ra = zip_high8(br, ga);
	wasm_v128_store(out, zip_low16(bg, ra));
	wasm_v128_store(out + 16, zip_high16(bg, ra));
}

INLINE void
gray_to_bgra(uint8_t *out, const uint8_t *y)
{
	const vec v = wasm_v128_load64_zero(y), pairs = zip_low8(v, v), ends = zip_low8(v, SPLAT8(-1));
	wasm_v128_store(out, zip_low16(pairs, ends));
	wasm_v128_store(out + 16, zip_high16(pairs, ends));
}

/* u is NULL for gray. This writes nothing behind the row, but reads up to
 * seven samples more. */
STEP void
color_row(uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v, int n)
{
	int x = 0;
	if (u)
		for (; x + 8 <= n; x += 8)
		LOOP(writes(x, whole(out)) keeps(x >= 0 && x <= n && !(x & 7)) lessens(n - x))
			to_bgra(out + 4 * x, y + x, u + x, v + x);
	else
		for (; x + 8 <= n; x += 8)
		LOOP(writes(x, whole(out)) keeps(x >= 0 && x <= n && !(x & 7)) lessens(n - x))
			gray_to_bgra(out + 4 * x, y + x);
	if (x < n) {
		uint8_t rest[32];
		if (u)
			to_bgra(rest, y + x, u + x, v + x);
		else
			gray_to_bgra(rest, y + x);
		memcpy(out + 4 * x, rest, 4 * (n - x));
	}
}

/* The same for samples which are red, green and blue already */
STEP void
interleave_row(uint8_t *out, const uint8_t *r, const uint8_t *g, const uint8_t *b, int n)
{
	uint8_t rest[64];
	for (int x = 0; x < n; x += 16)
	GROUPS(x, n, 16, whole(rest), whole(out))
	{
		const vec blue = wasm_v128_load(b + x), green = wasm_v128_load(g + x), red = wasm_v128_load(r + x), ones = SPLAT8(-1);
		const vec low = zip_low8(blue, green), high = zip_high8(blue, green);
		const vec low_red = zip_low8(red, ones), high_red = zip_high8(red, ones);
		uint8_t *const to = x + 16 <= n ? out + 4 * x : rest;
		wasm_v128_store(to, zip_low16(low, low_red));
		wasm_v128_store(to + 16, zip_high16(low, low_red));
		wasm_v128_store(to + 32, zip_low16(high, high_red));
		wasm_v128_store(to + 48, zip_high16(high, high_red));
	}
	memcpy(out + (n & ~15) * 4, rest, (n & 15) * 4);
}

/* Print on paper: scale the colors by the light that black ink leaves. Before,
 * exchange the bits which are set in the masks, because most files have light
 * instead of ink. */
STEP void
ink_row(uint8_t *out, const uint8_t *black, int n, int colors, int blacks)
{
	const vec opaque = SPLAT32(0xff000000u), flip = wasm_v128_or(wasm_i8x16_splat(colors), opaque);
	const vec half = SPLAT16(127), one = SPLAT16(1);
	for (int x = 0; x < n; x += 4)
	GROUPS(x, n, 4, whole(out))
	{
		uint32_t four;
		uint8_t rest[16] = { 0 };
		uint8_t *const at = x + 4 <= n ? out + 4 * x : memcpy(rest, out + 4 * x, 4 * (n - x));
		memcpy(&four, black + x, 4);
		/* The alpha becomes zero, then opaque. */
		const vec v = wasm_v128_xor(wasm_v128_load(at), flip);
		const vec twice = wasm_i32x4_splat(four ^ (blacks & 255) * 0x01010101u);
		const vec pairs = zip_low8(twice, twice), light = zip_low16(pairs, pairs);
		vec low = wasm_i16x8_add(wasm_u16x8_extmul_low_u8x16(v, light), half);
		vec high = wasm_i16x8_add(wasm_u16x8_extmul_high_u8x16(v, light), half);
		/* This is a division by 255. */
		low = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(low, one), wasm_u16x8_shr(low, 8)), 8);
		high = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(high, one), wasm_u16x8_shr(high, 8)), 8);
		wasm_v128_store(at, wasm_v128_or(wasm_u8x16_narrow_i16x8(low, high), opaque));
		if (x + 4 > n)
			memcpy(out + 4 * x, rest, 4 * (n - x));
	}
}

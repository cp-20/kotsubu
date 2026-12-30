/* Inverse transforms in one dimension, section 7.13.2 of the specification, for 8 rows or columns at once. Each vector has
 * the same place of all of them.
 *
 * Only the first `known` inputs can be different from 0. `known` and all indexes are constants after inlining. The inputs
 * are `step` vectors apart. */
#pragma once
#include "lanes.h"

/* Pairs times two factors in units of 1 / 4096 */
INLINE vec
add_products(vec low, vec high, vec factors)
{
	const vec half = SPLAT32(2048);
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(low, factors), half), 12),
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(high, factors), half), 12));
}

/* a * c in units of 1 / 4096, for -4096 < c < 4096 */
#define SCALE(a, c) wasm_i16x8_q15mulr_sat(a, SPLAT16((c) * 8))
/* p = a * c - b * s and q = a * s + b * c in these units */
#define TURN(p, q, a, b, c, s) do { \
		const vec one_ = a, two_ = b; \
		if ((c) == (s)) { \
			p = SCALE(wasm_i16x8_sub(one_, two_), c); \
			q = SCALE(wasm_i16x8_add(one_, two_), c); \
		} else { \
			const vec low_ = zip_low16(one_, two_), high_ = zip_high16(one_, two_); \
			p = add_products(low_, high_, PAIR16(c, -(s))); \
			q = add_products(low_, high_, PAIR16(s, c)); \
		} \
	} while (0)

/* A rotation of the inputs i and j */
#define TURN_INPUTS(p, q, i, j, c, s) do { \
		if ((i) < known && (j) < known) { \
			TURN(p, q, in[(i) * step], in[(j) * step], c, s); \
		} else if ((i) < known) { \
			const vec input_ = in[(i) * step]; \
			p = SCALE(input_, c); \
			q = SCALE(input_, s); \
		} else if ((j) < known) { \
			const vec input_ = in[(j) * step]; \
			p = SCALE(input_, -(s)); \
			q = SCALE(input_, c); \
		} else { \
			p = q = SPLAT16(0); \
		} \
	} while (0)

/* a + b and a - b */
#define CROSS(p, q, a, b) do { const vec a_ = a, b_ = b; p = wasm_i16x8_add(a_, b_); q = wasm_i16x8_sub(a_, b_); } while (0)

/* A cosine transform of twice the length: `even` is the one of the even
 * inputs, and `odd` the rest. */
INLINE void
join(vec *out, const vec *even, const vec *odd, int n)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < n; i++)
		CROSS(out[i], out[2 * n - 1 - i], even[i], odd[n - 1 - i]);
}

INLINE void
cosine4(vec *out, const vec *in, int step, int known)
{
	vec a, b, c, d;
	TURN_INPUTS(b, a, 0, 2, 2896, 2896);
	TURN_INPUTS(c, d, 1, 3, 1567, 3784);
	CROSS(out[0], out[3], a, d);
	CROSS(out[1], out[2], b, c);
}

INLINE void
odd4(vec *out, const vec *in, int step, int known)
{
	vec a, b, c, d;
	TURN_INPUTS(a, d, 0, 3, 799, 4017);
	TURN_INPUTS(b, c, 2, 1, 3406, 2276);
	CROSS(out[0], b, a, b);
	CROSS(out[3], c, d, c);
	TURN(out[1], out[2], c, b, 2896, 2896);
}

INLINE void
cosine8(vec *out, const vec *in, int step, int known)
{
	vec even[4], odd[4];
	cosine4(even, in, 2 * step, (known + 1) / 2);
	odd4(odd, in + step, 2 * step, known / 2);
	join(out, even, odd, 4);
}

INLINE void
odd8(vec *out, const vec *in, int step, int known)
{
	vec t[8];
	TURN_INPUTS(t[0], t[7], 0, 7, 401, 4076);
	TURN_INPUTS(t[1], t[6], 4, 3, 3166, 2598);
	TURN_INPUTS(t[2], t[5], 2, 5, 1931, 3612);
	TURN_INPUTS(t[3], t[4], 6, 1, 3920, 1189);
	CROSS(t[0], t[1], t[0], t[1]);
	CROSS(t[3], t[2], t[3], t[2]);
	CROSS(t[4], t[5], t[4], t[5]);
	CROSS(t[7], t[6], t[7], t[6]);
	vec a, b, c, d;
	TURN(a, d, t[6], t[1], 1567, 3784);
	TURN(b, c, t[5], t[2], -3784, 1567);
	CROSS(out[0], t[3], t[0], t[3]);
	CROSS(out[1], b, a, b);
	CROSS(out[7], t[4], t[7], t[4]);
	CROSS(out[6], c, d, c);
	TURN(out[2], out[5], c, b, 2896, 2896);
	TURN(out[3], out[4], t[4], t[3], 2896, 2896);
}

INLINE void
cosine16(vec *out, const vec *in, int step, int known)
{
	vec even[8], odd[8];
	cosine8(even, in, 2 * step, (known + 1) / 2);
	odd8(odd, in + step, 2 * step, known / 2);
	join(out, even, odd, 8);
}

INLINE void
odd16(vec *out, const vec *in, int step, int known)
{
	vec t[16];
	TURN_INPUTS(t[0], t[15], 0, 15, 201, 4091);
	TURN_INPUTS(t[1], t[14], 8, 7, 3035, 2751);
	TURN_INPUTS(t[2], t[13], 4, 11, 1751, 3703);
	TURN_INPUTS(t[3], t[12], 12, 3, 3857, 1380);
	TURN_INPUTS(t[4], t[11], 2, 13, 995, 3973);
	TURN_INPUTS(t[5], t[10], 10, 5, 3513, 2106);
	TURN_INPUTS(t[6], t[9], 6, 9, 2440, 3290);
	TURN_INPUTS(t[7], t[8], 14, 1, 4052, 601);
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 4) {
		CROSS(t[i], t[i + 1], t[i], t[i + 1]);
		CROSS(t[i + 3], t[i + 2], t[i + 3], t[i + 2]);
	}
	TURN(t[1], t[14], t[14], t[1], 799, 4017);
	TURN(t[2], t[13], t[13], t[2], -4017, 799);
	TURN(t[5], t[10], t[10], t[5], 3406, 2276);
	TURN(t[6], t[9], t[9], t[6], -2276, 3406);
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 8) {
		CROSS(t[i], t[i + 3], t[i], t[i + 3]);
		CROSS(t[i + 1], t[i + 2], t[i + 1], t[i + 2]);
		CROSS(t[i + 7], t[i + 4], t[i + 7], t[i + 4]);
		CROSS(t[i + 6], t[i + 5], t[i + 6], t[i + 5]);
	}
	TURN(t[2], t[13], t[13], t[2], 1567, 3784);
	TURN(t[3], t[12], t[12], t[3], 1567, 3784);
	TURN(t[4], t[11], t[11], t[4], -3784, 1567);
	TURN(t[5], t[10], t[10], t[5], -3784, 1567);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		CROSS(out[i], t[7 - i], t[i], t[7 - i]);
		CROSS(out[15 - i], t[8 + i], t[15 - i], t[8 + i]);
	}
#pragma clang loop unroll(full)
	for (int i = 4; i < 8; i++)
		TURN(out[i], out[15 - i], t[15 - i], t[i], 2896, 2896);
}

/* There are never more than 32 inputs, so 16 of the odd ones. */
INLINE void
odd32(vec *out, const vec *in, int step, int known)
{
	vec t[32];
	TURN_INPUTS(t[0], t[31], 0, 16, 101, 4095);
	TURN_INPUTS(t[1], t[30], 16, 15, 2967, 2824);
	TURN_INPUTS(t[2], t[29], 8, 16, 1660, 3745);
	TURN_INPUTS(t[3], t[28], 16, 7, 3822, 1474);
	TURN_INPUTS(t[4], t[27], 4, 16, 897, 3996);
	TURN_INPUTS(t[5], t[26], 16, 11, 3461, 2191);
	TURN_INPUTS(t[6], t[25], 12, 16, 2359, 3349);
	TURN_INPUTS(t[7], t[24], 16, 3, 4036, 700);
	TURN_INPUTS(t[8], t[23], 2, 16, 501, 4065);
	TURN_INPUTS(t[9], t[22], 16, 13, 3229, 2520);
	TURN_INPUTS(t[10], t[21], 10, 16, 2019, 3564);
	TURN_INPUTS(t[11], t[20], 16, 5, 3948, 1092);
	TURN_INPUTS(t[12], t[19], 6, 16, 1285, 3889);
	TURN_INPUTS(t[13], t[18], 16, 9, 3659, 1842);
	TURN_INPUTS(t[14], t[17], 14, 16, 2675, 3102);
	TURN_INPUTS(t[15], t[16], 16, 1, 4085, 301);
#pragma clang loop unroll(full)
	for (int i = 0; i < 32; i += 4) {
		CROSS(t[i], t[i + 1], t[i], t[i + 1]);
		CROSS(t[i + 3], t[i + 2], t[i + 3], t[i + 2]);
	}
	TURN(t[1], t[30], t[30], t[1], 401, 4076);
	TURN(t[2], t[29], t[29], t[2], -4076, 401);
	TURN(t[5], t[26], t[26], t[5], 3166, 2598);
	TURN(t[6], t[25], t[25], t[6], -2598, 3166);
	TURN(t[9], t[22], t[22], t[9], 1931, 3612);
	TURN(t[10], t[21], t[21], t[10], -3612, 1931);
	TURN(t[13], t[18], t[18], t[13], 3920, 1189);
	TURN(t[14], t[17], t[17], t[14], -1189, 3920);
#pragma clang loop unroll(full)
	for (int i = 0; i < 32; i += 8)
#pragma clang loop unroll(full)
		for (int j = 0; j < 2; j++) {
			CROSS(t[i + j], t[i + 3 - j], t[i + j], t[i + 3 - j]);
			CROSS(t[i + 7 - j], t[i + 4 + j], t[i + 7 - j], t[i + 4 + j]);
		}
#pragma clang loop unroll(full)
	for (int j = 0; j < 2; j++) {
		TURN(t[2 + j], t[29 - j], t[29 - j], t[2 + j], 799, 4017);
		TURN(t[4 + j], t[27 - j], t[27 - j], t[4 + j], -4017, 799);
		TURN(t[10 + j], t[21 - j], t[21 - j], t[10 + j], 3406, 2276);
		TURN(t[12 + j], t[19 - j], t[19 - j], t[12 + j], -2276, 3406);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 32; i += 16)
#pragma clang loop unroll(full)
		for (int j = 0; j < 4; j++) {
			CROSS(t[i + j], t[i + 7 - j], t[i + j], t[i + 7 - j]);
			CROSS(t[i + 15 - j], t[i + 8 + j], t[i + 15 - j], t[i + 8 + j]);
		}
#pragma clang loop unroll(full)
	for (int i = 4; i < 8; i++)
		TURN(t[i], t[31 - i], t[31 - i], t[i], 1567, 3784);
#pragma clang loop unroll(full)
	for (int i = 8; i < 12; i++)
		TURN(t[i], t[31 - i], t[31 - i], t[i], -3784, 1567);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++) {
		CROSS(out[i], t[15 - i], t[i], t[15 - i]);
		CROSS(out[31 - i], t[16 + i], t[31 - i], t[16 + i]);
	}
#pragma clang loop unroll(full)
	for (int i = 8; i < 16; i++)
		TURN(out[i], out[31 - i], t[31 - i], t[i], 2896, 2896);
}

INLINE void
sine8(vec *out, const vec *in, int step)
{
	vec t[8];
	TURN(t[1], t[0], in[7 * step], in[0], 401, 4076);
	TURN(t[3], t[2], in[5 * step], in[2 * step], 1931, 3612);
	TURN(t[5], t[4], in[3 * step], in[4 * step], 3166, 2598);
	TURN(t[7], t[6], in[step], in[6 * step], 3920, 1189);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		CROSS(t[i], t[i + 4], t[i], t[i + 4]);
	TURN(t[5], t[4], t[4], t[5], 1567, 3784);
	TURN(t[6], t[7], t[7], t[6], 3784, 1567);
	CROSS(t[0], t[2], t[0], t[2]);
	CROSS(t[1], t[3], t[1], t[3]);
	CROSS(t[4], t[6], t[4], t[6]);
	CROSS(t[5], t[7], t[5], t[7]);
	TURN(t[3], t[2], t[2], t[3], 2896, 2896);
	TURN(t[7], t[6], t[6], t[7], 2896, 2896);
	const vec zero = SPLAT16(0);
	out[0] = t[0];
	out[1] = wasm_i16x8_sub(zero, t[4]);
	out[2] = t[6];
	out[3] = wasm_i16x8_sub(zero, t[2]);
	out[4] = t[3];
	out[5] = wasm_i16x8_sub(zero, t[7]);
	out[6] = t[5];
	out[7] = wasm_i16x8_sub(zero, t[1]);
}

INLINE void
sine16(vec *out, const vec *in, int step)
{
	vec t[16];
	TURN(t[1], t[0], in[15 * step], in[0], 201, 4091);
	TURN(t[3], t[2], in[13 * step], in[2 * step], 995, 3973);
	TURN(t[5], t[4], in[11 * step], in[4 * step], 1751, 3703);
	TURN(t[7], t[6], in[9 * step], in[6 * step], 2440, 3290);
	TURN(t[9], t[8], in[7 * step], in[8 * step], 3035, 2751);
	TURN(t[11], t[10], in[5 * step], in[10 * step], 3513, 2106);
	TURN(t[13], t[12], in[3 * step], in[12 * step], 3857, 1380);
	TURN(t[15], t[14], in[step], in[14 * step], 4052, 601);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		CROSS(t[i], t[i + 8], t[i], t[i + 8]);
	TURN(t[9], t[8], t[8], t[9], 799, 4017);
	TURN(t[11], t[10], t[10], t[11], 3406, 2276);
	TURN(t[12], t[13], t[13], t[12], 4017, 799);
	TURN(t[14], t[15], t[15], t[14], 2276, 3406);
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 8)
#pragma clang loop unroll(full)
		for (int j = 0; j < 4; j++)
			CROSS(t[i + j], t[i + j + 4], t[i + j], t[i + j + 4]);
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 8) {
		TURN(t[i + 5], t[i + 4], t[i + 4], t[i + 5], 1567, 3784);
		TURN(t[i + 6], t[i + 7], t[i + 7], t[i + 6], 3784, 1567);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 4) {
		CROSS(t[i], t[i + 2], t[i], t[i + 2]);
		CROSS(t[i + 1], t[i + 3], t[i + 1], t[i + 3]);
		TURN(t[i + 3], t[i + 2], t[i + 2], t[i + 3], 2896, 2896);
	}
	static const uint8_t from[16] = { 0, 8, 12, 4, 6, 14, 10, 2, 3, 11, 15, 7, 5, 13, 9, 1 };
	const vec zero = SPLAT16(0);
#pragma clang loop unroll(full)
	for (int i = 0; i < 16; i += 2) {
		out[i] = t[from[i]];
		out[i + 1] = wasm_i16x8_sub(zero, t[from[i + 1]]);
	}
}

INLINE vec
add_four_products(vec a, vec b, vec c, vec d, vec first, vec second)
{
	const vec half = SPLAT32(2048);
	const vec low = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, first), wasm_i32x4_dot_i16x8(c, second));
	const vec high = wasm_i32x4_add(wasm_i32x4_dot_i16x8(b, first), wasm_i32x4_dot_i16x8(d, second));
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(low, half), 12), wasm_i32x4_shr(wasm_i32x4_add(high, half), 12));
}

INLINE void
sine4(vec *out, const vec *in, int step)
{
	const vec a = in[0], b = in[step], c = in[2 * step], d = in[3 * step];
	const vec low = zip_low16(a, b), high = zip_high16(a, b), more_low = zip_low16(c, d), more_high = zip_high16(c, d);
	out[0] = add_four_products(low, high, more_low, more_high, PAIR16(1321, 3344), PAIR16(3803, 2482));
	out[1] = add_four_products(low, high, more_low, more_high, PAIR16(2482, 3344), PAIR16(-1321, -3803));
	out[2] = SCALE(wasm_i16x8_add(wasm_i16x8_sub(a, c), d), 3344);
	out[3] = add_four_products(low, high, more_low, more_high, PAIR16(3803, -3344), PAIR16(2482, -1321));
}

/* All functions with the same parameters. A large transform calls a smaller one, which makes the module much smaller. No
 * coefficients come after the first 32, but dct64() reads all of them. */
#define TRANSFORM(name, ...) \
	STEP void \
	name(vec *out, const vec *in, int step) \
	{ \
		__VA_ARGS__; \
	}
TRANSFORM(dct4, cosine4(out, in, step, 4))
TRANSFORM(dct8, cosine8(out, in, step, 8))
TRANSFORM(dct8_4, cosine8(out, in, step, 4))
TRANSFORM(dct16, cosine16(out, in, step, 16))
TRANSFORM(dct16_8, cosine16(out, in, step, 8))
TRANSFORM(dct16_4, cosine16(out, in, step, 4))
TRANSFORM(dct32, vec even[16], odd[16]; dct16(even, in, 2 * step); odd16(odd, in + step, 2 * step, 16); join(out, even, odd, 16))
TRANSFORM(dct32_8, vec even[16], odd[16]; dct16_4(even, in, 2 * step); odd16(odd, in + step, 2 * step, 4); join(out, even, odd, 16))
TRANSFORM(dct64, vec even[32], odd[32]; dct32(even, in, 2 * step); odd32(odd, in + step, 2 * step, 16); join(out, even, odd, 32))
TRANSFORM(adst4, sine4(out, in, step))
TRANSFORM(adst8, sine8(out, in, step))
TRANSFORM(adst16, sine16(out, in, step))
#undef TRANSFORM
#undef TURN_INPUTS
#undef CROSS

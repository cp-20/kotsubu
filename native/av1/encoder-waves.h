/* Transforms of AV1 with vectors, section 7.13 of its specification
 *
 * A function works on 8 transforms side by side: t[i] has number i of each one.
 * Waves are stored the other way round than pixels: first those which are
 * constant across, from the slowest one down to the fastest one. Then each
 * direction needs a single transposition. The way back is exact, because the
 * pixels have to be the ones that decoders get. The way there may round
 * differently.
 *
 * Numbers with 16 bits are enough. A difference of pixels has up to 255, and a
 * wave of a block with sides of n up to 8 * 255 * n, or half of it for 32. */
#pragma once
#include "../simd.h"
#include "encoder-angles.h"

/* 4096 * cos(pi / 128 * angle) */
enum {
	COS2 = 4091, COS4 = 4076, COS6 = 4052, COS8 = 4017, COS10 = 3973, COS12 = 3920, COS14 = 3857, COS16 = 3784,
	COS18 = 3703, COS20 = 3612, COS22 = 3513, COS24 = 3406, COS26 = 3290, COS28 = 3166, COS30 = 3035, COS32 = 2896,
	COS34 = 2751, COS36 = 2598, COS38 = 2440, COS40 = 2276, COS42 = 2106, COS44 = 1931, COS46 = 1751, COS48 = 1567,
	COS50 = 1380, COS52 = 1189, COS54 = 995, COS56 = 799, COS58 = 601, COS60 = 401, COS62 = 201,
};

/* A product, rounded to a multiple of 1 / 4096 like in the specification */
#define TIMES(a, x) times(a, SPLAT16((x) * 8))

/* (a, b) becomes (a * p + b * q, a * r + b * s), each rounded once. */
#define TURN(a, b, p, q, r, s) do { \
	const vec low_ = zip_low16(a, b), high_ = zip_high16(a, b), first_ = PAIR16(p, q), second_ = PAIR16(r, s); \
	const vec half_ = SPLAT32(2048); \
	a = wasm_i16x8_narrow_i32x4( \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(low_, first_), half_), 12), \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(high_, first_), half_), 12)); \
	b = wasm_i16x8_narrow_i32x4( \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(low_, second_), half_), 12), \
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(high_, second_), half_), 12)); \
} while (0)
/* The same if only the first one isn't zero, */
#define TURN_FIRST(all, a, b, p, q, r, s) do { \
	if (all) \
		TURN(a, b, p, q, r, s); \
	else { \
		b = TIMES(a, r); \
		a = TIMES(a, p); \
	} \
} while (0)
/* or only the second one. */
#define TURN_SECOND(all, a, b, p, q, r, s) do { \
	if (all) \
		TURN(a, b, p, q, r, s); \
	else { \
		a = TIMES(b, q); \
		b = TIMES(b, s); \
	} \
} while (0)
/* Without exact rounding */
#define TURN_ABOUT(a, b, p, q, r, s) do { \
	const vec first_ = wasm_i16x8_add(TIMES(a, p), TIMES(b, q)); \
	b = wasm_i16x8_add(TIMES(a, r), TIMES(b, s)); \
	a = first_; \
} while (0)
/* (a, b) becomes (a + b, a - b), */
#define BUTTERFLY(a, b) do { \
	const vec sum_ = wasm_i16x8_add(a, b); \
	b = wasm_i16x8_sub(a, b); \
	a = sum_; \
} while (0)
/* and here both are multiplied with cos(pi / 4), which is a TURN(), too. */
#define HALF_TURN(a, b) do { \
	BUTTERFLY(a, b); \
	a = TIMES(a, COS32); \
	b = TIMES(b, COS32); \
} while (0)

/* The way back. `all` is 0 if the second half of the waves is zero. */
INLINE void
inverse_cosine8(vec *t, int all)
{
	vec a = t[0], b = t[4], c = t[2], d = t[6], e = t[1], f = t[5], g = t[3], h = t[7];
	TURN_FIRST(all, e, h, COS56, -COS8, COS8, COS56);
	TURN_SECOND(all, f, g, COS24, -COS40, COS40, COS24);
	TURN_FIRST(all, c, d, COS48, -COS16, COS16, COS48);
	if (all)
		HALF_TURN(a, b);
	else
		a = b = TIMES(a, COS32);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	HALF_TURN(g, f);
	t[0] = wasm_i16x8_add(a, h), t[7] = wasm_i16x8_sub(a, h);
	t[1] = wasm_i16x8_add(b, g), t[6] = wasm_i16x8_sub(b, g);
	t[2] = wasm_i16x8_add(c, f), t[5] = wasm_i16x8_sub(c, f);
	t[3] = wasm_i16x8_add(d, e), t[4] = wasm_i16x8_sub(d, e);
}

/* What the odd ones of 16 waves add to the first 8 numbers, and subtract from
 * the others, from the outside to the center */
INLINE void
inverse_odd16(const vec *odd, vec *out, int all)
{
	vec a = odd[0], b = odd[4], c = odd[2], d = odd[6], e = odd[1], f = odd[5], g = odd[3], h = odd[7];
	TURN_FIRST(all, a, h, COS60, -COS4, COS4, COS60);
	TURN_SECOND(all, b, g, COS28, -COS36, COS36, COS28);
	TURN_FIRST(all, c, f, COS44, -COS20, COS20, COS44);
	TURN_SECOND(all, d, e, COS12, -COS52, COS52, COS12);
	BUTTERFLY(a, b);
	BUTTERFLY(d, c);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	TURN(b, g, -COS16, COS48, COS48, COS16);
	TURN(c, f, -COS48, -COS16, -COS16, COS48);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	BUTTERFLY(h, e);
	BUTTERFLY(g, f);
	HALF_TURN(f, c);
	HALF_TURN(e, d);
	out[0] = h, out[1] = g, out[2] = f, out[3] = e, out[4] = d, out[5] = c, out[6] = b, out[7] = a;
}

INLINE void
mirror(vec *t, const vec *odd, int n)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < n / 2; i++) {
		const vec x = t[i], y = odd[i];
		t[i] = wasm_i16x8_add(x, y);
		t[n - 1 - i] = wasm_i16x8_sub(x, y);
	}
}

INLINE void
inverse_cosine16(vec *t, int all)
{
	const vec odd[8] = { t[1], t[3], t[5], t[7], t[9], t[11], t[13], t[15] };
	vec even[8] = { t[0], t[2], t[4], t[6], t[8], t[10], t[12], t[14] }, out[8];
	inverse_cosine8(even, all);
	inverse_odd16(odd, out, all);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		t[i] = even[i];
	mirror(t, out, 16);
}

/* 32 numbers from the first 16 waves */
STEP void
inverse_cosine32(vec *t)
{
	/* Number 16 to 31 of the specification */
	vec a = TIMES(t[1], COS62), b = TIMES(t[15], -COS34), c = TIMES(t[9], COS46), d = TIMES(t[7], -COS50);
	vec e = TIMES(t[5], COS54), f = TIMES(t[11], -COS42), g = TIMES(t[13], COS38), h = TIMES(t[3], -COS58);
	vec i = TIMES(t[3], COS6), j = TIMES(t[13], COS26), k = TIMES(t[11], COS22), l = TIMES(t[5], COS10);
	vec m = TIMES(t[7], COS14), n = TIMES(t[9], COS18), o = TIMES(t[15], COS30), p = TIMES(t[1], COS2);
	vec first[16] = { t[0], t[2], t[4], t[6], t[8], t[10], t[12], t[14] };
	BUTTERFLY(a, b);
	BUTTERFLY(d, c);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	BUTTERFLY(i, j);
	BUTTERFLY(l, k);
	BUTTERFLY(m, n);
	BUTTERFLY(p, o);
	TURN(b, o, -COS8, COS56, COS56, COS8);
	TURN(c, n, -COS56, -COS8, -COS8, COS56);
	TURN(f, k, -COS40, COS24, COS24, COS40);
	TURN(g, j, -COS24, -COS40, -COS40, COS24);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	BUTTERFLY(h, e);
	BUTTERFLY(g, f);
	BUTTERFLY(i, l);
	BUTTERFLY(j, k);
	BUTTERFLY(p, m);
	BUTTERFLY(o, n);
	TURN(c, n, -COS16, COS48, COS48, COS16);
	TURN(d, m, -COS16, COS48, COS48, COS16);
	TURN(e, l, -COS48, -COS16, -COS16, COS48);
	TURN(f, k, -COS48, -COS16, -COS16, COS48);
	BUTTERFLY(a, h);
	BUTTERFLY(b, g);
	BUTTERFLY(c, f);
	BUTTERFLY(d, e);
	BUTTERFLY(p, i);
	BUTTERFLY(o, j);
	BUTTERFLY(n, k);
	BUTTERFLY(m, l);
	HALF_TURN(l, e);
	HALF_TURN(k, f);
	HALF_TURN(j, g);
	HALF_TURN(i, h);
	const vec odd[16] = { p, o, n, m, l, k, j, i, h, g, f, e, d, c, b, a };
	inverse_cosine16(first, 0);
#pragma clang loop unroll(full)
	for (int x = 0; x < 16; x++)
		t[x] = first[x];
	mirror(t, odd, 32);
}

/* The way there: the same steps the other way round */
INLINE void
fold(const vec *t, vec *even, vec *odd, int n)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < n / 2; i++) {
		even[i] = wasm_i16x8_add(t[i], t[n - 1 - i]);
		odd[i] = wasm_i16x8_sub(t[i], t[n - 1 - i]);
	}
}

INLINE void
forward_cosine8(vec *t)
{
	vec x[4], y[4];
	fold(t, x, y, 8);
	vec a = x[0], b = x[1], c = x[2], d = x[3], h = y[0], g = y[1], f = y[2], e = y[3];
	HALF_TURN(g, f);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	a = TIMES(a, COS32);
	b = TIMES(b, COS32);
	TURN_ABOUT(c, d, COS48, COS16, -COS16, COS48);
	TURN_ABOUT(e, h, COS56, COS8, -COS8, COS56);
	TURN_ABOUT(f, g, COS24, COS40, -COS40, COS24);
	t[0] = wasm_i16x8_add(a, b), t[4] = wasm_i16x8_sub(a, b);
	t[2] = c, t[6] = d, t[1] = e, t[7] = h, t[5] = f, t[3] = g;
}

INLINE void
forward_odd16(const vec *in, vec *odd)
{
	vec h = in[0], g = in[1], f = in[2], e = in[3], d = in[4], c = in[5], b = in[6], a = in[7];
	HALF_TURN(f, c);
	HALF_TURN(e, d);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	BUTTERFLY(h, e);
	BUTTERFLY(g, f);
	TURN_ABOUT(b, g, -COS16, COS48, COS48, COS16);
	TURN_ABOUT(c, f, -COS48, -COS16, -COS16, COS48);
	BUTTERFLY(a, b);
	BUTTERFLY(d, c);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	TURN_ABOUT(a, h, COS60, COS4, -COS4, COS60);
	TURN_ABOUT(b, g, COS28, COS36, -COS36, COS28);
	TURN_ABOUT(c, f, COS44, COS20, -COS20, COS44);
	TURN_ABOUT(d, e, COS12, COS52, -COS52, COS12);
	odd[0] = a, odd[4] = b, odd[2] = c, odd[6] = d, odd[1] = e, odd[5] = f, odd[3] = g, odd[7] = h;
}

INLINE void
forward_cosine16(vec *t)
{
	vec even[8], in[8], odd[8];
	fold(t, even, in, 16);
	forward_cosine8(even);
	forward_odd16(in, odd);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++) {
		t[2 * i] = even[i];
		t[2 * i + 1] = odd[i];
	}
}

/* Only the first 16 waves */
STEP void
forward_cosine32(vec *t)
{
	vec even[16], in[16];
	fold(t, even, in, 32);
	forward_cosine16(even);
	vec p = in[0], o = in[1], n = in[2], m = in[3], l = in[4], k = in[5], j = in[6], i = in[7];
	vec h = in[8], g = in[9], f = in[10], e = in[11], d = in[12], c = in[13], b = in[14], a = in[15];
	HALF_TURN(l, e);
	HALF_TURN(k, f);
	HALF_TURN(j, g);
	HALF_TURN(i, h);
	BUTTERFLY(a, h);
	BUTTERFLY(b, g);
	BUTTERFLY(c, f);
	BUTTERFLY(d, e);
	BUTTERFLY(p, i);
	BUTTERFLY(o, j);
	BUTTERFLY(n, k);
	BUTTERFLY(m, l);
	TURN_ABOUT(c, n, -COS16, COS48, COS48, COS16);
	TURN_ABOUT(d, m, -COS16, COS48, COS48, COS16);
	TURN_ABOUT(e, l, -COS48, -COS16, -COS16, COS48);
	TURN_ABOUT(f, k, -COS48, -COS16, -COS16, COS48);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	BUTTERFLY(h, e);
	BUTTERFLY(g, f);
	BUTTERFLY(i, l);
	BUTTERFLY(j, k);
	BUTTERFLY(p, m);
	BUTTERFLY(o, n);
	TURN_ABOUT(b, o, -COS8, COS56, COS56, COS8);
	TURN_ABOUT(c, n, -COS56, -COS8, -COS8, COS56);
	TURN_ABOUT(f, k, -COS40, COS24, COS24, COS40);
	TURN_ABOUT(g, j, -COS24, -COS40, -COS40, COS24);
	BUTTERFLY(a, b);
	BUTTERFLY(d, c);
	BUTTERFLY(e, f);
	BUTTERFLY(h, g);
	BUTTERFLY(i, j);
	BUTTERFLY(l, k);
	BUTTERFLY(m, n);
	BUTTERFLY(p, o);
#pragma clang loop unroll(full)
	for (int x = 0; x < 8; x++)
		t[2 * x] = even[x];
	t[1] = wasm_i16x8_add(TIMES(a, COS62), TIMES(p, COS2));
	t[15] = wasm_i16x8_add(TIMES(b, -COS34), TIMES(o, COS30));
	t[9] = wasm_i16x8_add(TIMES(c, COS46), TIMES(n, COS18));
	t[7] = wasm_i16x8_add(TIMES(d, -COS50), TIMES(m, COS14));
	t[5] = wasm_i16x8_add(TIMES(e, COS54), TIMES(l, COS10));
	t[11] = wasm_i16x8_add(TIMES(f, -COS42), TIMES(k, COS22));
	t[13] = wasm_i16x8_add(TIMES(g, COS38), TIMES(j, COS26));
	t[3] = wasm_i16x8_add(TIMES(h, -COS58), TIMES(i, COS6));
}

INLINE void
transpose8(vec *t)
{
	vec a[8], b[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		a[2 * i] = zip_low16(t[2 * i], t[2 * i + 1]);
		a[2 * i + 1] = zip_high16(t[2 * i], t[2 * i + 1]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 2; i++) {
		b[4 * i] = zip_low32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 1] = zip_high32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 2] = zip_low32(a[4 * i + 1], a[4 * i + 3]);
		b[4 * i + 3] = zip_high32(a[4 * i + 1], a[4 * i + 3]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		t[2 * i] = low_halves(b[i], b[i + 4]);
		t[2 * i + 1] = high_halves(b[i], b[i + 4]);
	}
}

/* Divided by 2, 4 or 16, and rounded */
#define HALVED(x) times(x, SPLAT16(1 << 14))
#define QUARTERED(x) times(x, SPLAT16(1 << 13))
#define SIXTEENTH(x) times(x, SPLAT16(1 << 11))

INLINE vec
load_low16(const uint8_t *p)
{
	return wasm_u16x8_load8x8(p);
}

/* The waves of two blocks with 4 x 4 pixels side by side. Each one has two
 * vectors. */
INLINE void
waves_of_rows4(vec a, vec b, vec c, vec d, vec *out)
{
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
#pragma clang loop unroll(full)
	for (int pass = 0; pass < 2; pass++) {
		if (!pass) {
			a = wasm_i16x8_shl(a, 2), b = wasm_i16x8_shl(b, 2), c = wasm_i16x8_shl(c, 2), d = wasm_i16x8_shl(d, 2);
		}
		HALF_TURN(a, b);
		TURN_ABOUT(d, c, COS16, COS48, COS48, -COS16);
		/* a d b c are the waves 0 1 2 3. */
		if (pass)
			break;
		const vec e = zip_low16(a, d), f = zip_high16(a, d), g = zip_low16(b, c), h = zip_high16(b, c);
		const vec i = zip_low32(e, g), j = zip_high32(e, g), k = zip_low32(f, h), l = zip_high32(f, h);
		a = low_halves(i, k), b = high_halves(i, k), c = low_halves(j, l), d = high_halves(j, l);
		BUTTERFLY(a, d);
		BUTTERFLY(b, c);
	}
	out[0] = low_halves(a, d), out[1] = low_halves(b, c);
	out[2] = high_halves(a, d), out[3] = high_halves(b, c);
}

INLINE void
forward4(const uint8_t *p, vec *out)
{
	waves_of_rows4(load_low16(p), load_low16(p + PITCH), load_low16(p + 2 * PITCH), load_low16(p + 3 * PITCH), out);
}

STEP void
waves_of_rows8(const vec *rows, vec *out)
{
	vec t[8];
#pragma clang loop unroll(full)
	for (int i = 7; i >= 0; i--)
		t[i] = wasm_i16x8_shl(rows[i], 1);
	forward_cosine8(t);
	transpose8(t);
	forward_cosine8(t);
#pragma clang loop unroll(full)
	for (int i = 7; i >= 0; i--)
		out[i] = t[i];
}

INLINE void
forward8(const uint8_t *p, vec *out)
{
	vec rows[8];
#pragma clang loop unroll(full)
	for (int i = 7; i >= 0; i--)
		rows[i] = load_low16(p + i * PITCH);
	waves_of_rows8(rows, out);
}

/* Each wave across has 16 of them down, in two vectors. */
STEP void
forward16(const uint8_t *p, vec *out)
{
	vec t[2][16], u[16];
	for (int k = 0; k < 2; k++) {
#pragma clang loop unroll(full)
		for (int i = 15; i >= 0; i--)
			t[k][i] = load_low16(p + i * PITCH + 8 * k);
		forward_cosine16(t[k]);
		transpose8(t[k]);
		transpose8(t[k] + 8);
	}
	for (int k = 0; k < 2; k++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++) {
			u[i] = t[0][8 * k + i];
			u[8 + i] = t[1][8 * k + i];
		}
		forward_cosine16(u);
#pragma clang loop unroll(full)
		for (int i = 15; i >= 0; i--)
			out[2 * i + k] = u[i];
	}
}

/* The first 16 x 16 waves of 32 x 32 pixels, half as large as the others */
STEP void
forward32(const uint8_t *p, vec *out)
{
	vec t[4][32], u[32];
	for (int k = 0; k < 4; k++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 32; i++)
			t[k][i] = load_low16(p + i * PITCH + 8 * k);
		forward_cosine32(t[k]);
#pragma clang loop unroll(full)
		for (int i = 0; i < 16; i++)
			t[k][i] = QUARTERED(t[k][i]);
		transpose8(t[k]);
		transpose8(t[k] + 8);
	}
	for (int k = 0; k < 2; k++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++) {
#pragma clang loop unroll(full)
			for (int j = 0; j < 4; j++)
				u[8 * j + i] = t[j][8 * k + i];
		}
		forward_cosine32(u);
#pragma clang loop unroll(full)
		for (int i = 0; i < 16; i++)
			out[2 * i + k] = u[i];
	}
}

INLINE void
add_row8(uint8_t *at, vec difference)
{
	const vec value = wasm_i16x8_add_sat(load_low16(at), difference);
	wasm_v128_store64_lane(at, wasm_u8x16_narrow_i16x8(value, value), 0);
}

/* What the waves of a block add to its pixels, exactly like a decoder: here two rows in each vector. They are in the order of forward4()
 * and so on. */
INLINE void
rest_of_waves4(const vec *in, vec *first, vec *last)
{
	const vec even = PAIR16(COS32, COS32), odd = PAIR16(COS32, -COS32);
	const vec cosine = PAIR16(COS16, COS48), sine = PAIR16(COS48, -COS16), half = SPLAT32(2048);
	/* Pairs of the waves 0 and 2, and of 1 and 3 */
	vec a = zip_low16(in[0], in[1]), b = zip_high16(in[0], in[1]);
#define SUMS(x, y, first, second) wasm_i16x8_narrow_i32x4( \
	wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(x, first), half), 12), \
	wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(y, second), half), 12))
	vec c = SUMS(a, a, even, odd), d = SUMS(b, b, cosine, sine);
	const vec e = wasm_i16x8_add(c, d), f = swap_halves(wasm_i16x8_sub(c, d));
	/* Now the numbers in each half belong to a column. */
	a = wasm_i16x8_shuffle(e, f, 0, 2, 4, 6, 8, 10, 12, 14);
	b = wasm_i16x8_shuffle(e, f, 1, 3, 5, 7, 9, 11, 13, 15);
	c = SUMS(a, a, even, odd), d = SUMS(b, b, cosine, sine);
#undef SUMS
	*first = SIXTEENTH(wasm_i16x8_add(c, d));
	*last = swap_halves(SIXTEENTH(wasm_i16x8_sub(c, d)));
}

INLINE void
add_rows4(uint8_t *at, vec first, vec last)
{
	vec rows = wasm_v128_load32_splat(at + 3 * PITCH);
	rows = wasm_v128_load32_lane(at + 2 * PITCH, rows, 2);
	rows = wasm_v128_load32_lane(at + PITCH, rows, 1);
	rows = wasm_v128_load32_lane(at, rows, 0);
	rows = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(rows), first),
		wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(rows), last));
	wasm_v128_store32_lane(at + 3 * PITCH, rows, 3);
	wasm_v128_store32_lane(at + 2 * PITCH, rows, 2);
	wasm_v128_store32_lane(at + PITCH, rows, 1);
	wasm_v128_store32_lane(at, rows, 0);
}

INLINE void
inverse4(const vec *in, uint8_t *at)
{
	vec first, last;
	rest_of_waves4(in, &first, &last);
	add_rows4(at, first, last);
}

/* `all` is 0 if only the first half of the waves in both directions isn't zero. */
INLINE void
inverse_first8(const vec *in, uint8_t *at, int all)
{
	vec t[8];
#pragma clang loop unroll(full)
	for (int i = all ? 7 : 3; i >= 0; i--)
		t[i] = in[i];
	inverse_cosine8(t, all);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		t[i] = HALVED(t[i]);
	transpose8(t);
	inverse_cosine8(t, all);
#pragma clang loop unroll(full)
	for (int i = 7; i >= 0; i--)
		add_row8(at + i * PITCH, SIXTEENTH(t[i]));
}

STEP void
inverse_all8(const vec *in, uint8_t *at)
{
	inverse_first8(in, at, 1);
}

STEP void
inverse_few8(const vec *in, uint8_t *at)
{
	inverse_first8(in, at, 0);
}

INLINE void
inverse_first16(const vec *in, uint8_t *at, int all)
{
	vec t[2][16], u[16];
	for (int k = 0; k <= all; k++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < (all ? 16 : 8); i++)
			t[k][i] = in[2 * i + k];
		inverse_cosine16(t[k], all);
#pragma clang loop unroll(full)
		for (int i = 0; i < 16; i++)
			t[k][i] = QUARTERED(t[k][i]);
		transpose8(t[k]);
		transpose8(t[k] + 8);
	}
	for (int k = 0; k < 2; k++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++) {
			u[i] = t[0][8 * k + i];
			if (all)
				u[8 + i] = t[1][8 * k + i];
		}
		inverse_cosine16(u, all);
#pragma clang loop unroll(full)
		for (int i = 15; i >= 0; i--)
			add_row8(at + i * PITCH + 8 * k, SIXTEENTH(u[i]));
	}
}

STEP void
inverse_all16(const vec *in, uint8_t *at)
{
	inverse_first16(in, at, 1);
}

STEP void
inverse_few16(const vec *in, uint8_t *at)
{
	inverse_first16(in, at, 0);
}

STEP void
inverse32(const vec *in, uint8_t *at)
{
	vec t[2][32], u[32];
	for (int k = 0; k < 2; k++) {
		for (int i = 0; i < 16; i++)
			t[k][i] = in[2 * i + k];
		inverse_cosine32(t[k]);
		for (int i = 0; i < 32; i++)
			t[k][i] = QUARTERED(t[k][i]);
		for (int i = 0; i < 32; i += 8)
			transpose8(t[k] + i);
	}
	for (int k = 0; k < 4; k++) {
		for (int i = 0; i < 8; i++) {
			u[i] = t[0][8 * k + i];
			u[8 + i] = t[1][8 * k + i];
		}
		inverse_cosine32(u);
		for (int i = 0; i < 32; i++)
			add_row8(at + i * PITCH + 8 * k, SIXTEENTH(u[i]));
	}
}

/* Add the waves of a block with 2^log pixels in both directions, of which number
 * `end` in a file is the first of those which are all zero. */
INLINE void
inverse(const vec *in, uint8_t *at, int log, int end)
{
	if (log == 2)
		inverse4(in, at);
	else if (log == 3) {
		if (end > 10)
			inverse_all8(in, at);
		else
			inverse_few8(in, at);
	}
	else if (log == 4) {
		if (end > 36)
			inverse_all16(in, at);
		else
			inverse_few16(in, at);
	}
	else
		inverse32(in, at);
}

/* The same if only the first wave isn't zero */
INLINE void
inverse_flat(int wave, uint8_t *at, int log)
{
	const int n = 1 << log;
	vec x = TIMES(wasm_i16x8_splat(wave), COS32);
	x = n == 4 ? x : n == 8 ? HALVED(x) : QUARTERED(x);
	x = SIXTEENTH(TIMES(x, COS32));
	const vec more = wasm_u8x16_narrow_i16x8(x, x), zero = wasm_i16x8_const_splat(0);
	const vec less = wasm_i16x8_sub(zero, x), fewer = wasm_u8x16_narrow_i16x8(less, less);
	for (int y = n - 1; y >= 0; y--) {
		uint8_t *const row = at + y * PITCH;
		if (n == 4)
			wasm_v128_store32_lane(row, wasm_u8x16_sub_sat(wasm_u8x16_add_sat(wasm_v128_load32_zero(row), more), fewer), 0);
		else if (n == 8)
			wasm_v128_store64_lane(row, wasm_u8x16_sub_sat(wasm_u8x16_add_sat(wasm_v128_load64_zero(row), more), fewer), 0);
		else for (int i = 0; i < n; i += 16)
			wasm_v128_store(row + i, wasm_u8x16_sub_sat(wasm_u8x16_add_sat(wasm_v128_load(row + i), more), fewer));
	}
}

/* Transforms of the brightness besides two cosines, for blocks with sides of 4 and 8
 *
 * Letters, thin lines and edges change at once in one direction or in both. Cosines need many waves for that, but the pixels
 * themselves are few numbers. So these transforms leave out the cosine of one direction, or both. Where there is only one, the
 * waves are always stored with its direction down: then lines that go on down and those that go on across are coded in the same
 * way. */
#pragma once
#include "encoder-modes.h"

/* What happens to the pixels: a cosine in both directions, sines instead of both or one of them, nothing, or a cosine in one direction.
 * Sines start small: the pixels next to those that a prediction comes from are the most like it. */
enum Transform { COSINES, SINES, SINE_DOWN, SINE_ACROSS, PLAIN, COSINE_DOWN, COSINE_ACROSS, TRANSFORMS };

INLINE int
is_lines(enum Transform kind)
{
	return kind > PLAIN;
}

INLINE int
quantizer_of(enum Transform kind)
{
	return kind < PLAIN ? OF_LUMA : OF_OTHERS;
}

/* The one with sines for a prediction in this mode: only in directions in which it gets worse */
INLINE enum Transform
sines_of(int mode)
{
	return mode == FROM_ABOVE ? SINE_DOWN : mode == FROM_LEFT ? SINE_ACROSS : SINES;
}

/* The one that decoders expect for colors in this mode */
INLINE enum Transform
transform_of_colors(int mode)
{
	static const uint8_t transforms[MODES] = { COSINES, SINE_DOWN, SINE_ACROSS, COSINES, SINES, SINE_DOWN, SINE_ACROSS, SINE_ACROSS, SINE_DOWN,
		SINES, SINE_DOWN, SINE_ACROSS, SINES };
	return transforms[mode];
}

/* Their numbers in a file */
static const uint8_t numbers_of_transforms[TRANSFORMS] = { [COSINES] = 1, [SINES] = 4, [SINE_DOWN] = 5, [SINE_ACROSS] = 6, [PLAIN] = 0, [COSINE_DOWN] = 2, [COSINE_ACROSS] = 3 };

/* sqrt(2) times a number, rounded like in the specification */
INLINE vec
times_root(vec x)
{
	return wasm_i16x8_add(x, TIMES(x, 5793 - 4096));
}

/* For 4 numbers, of 8 transforms side by side */
INLINE void
forward_cosine4(vec *t)
{
	vec a = t[0], b = t[1], c = t[2], d = t[3];
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	HALF_TURN(a, b);
	TURN_ABOUT(d, c, COS16, COS48, COS48, -COS16);
	t[0] = a, t[1] = d, t[2] = b, t[3] = c;
}

INLINE void
inverse_cosine4(vec *t)
{
	vec a = t[0], b = t[2], c = t[1], d = t[3];
	TURN(c, d, COS48, -COS16, COS16, COS48);
	HALF_TURN(a, b);
	BUTTERFLY(a, d);
	BUTTERFLY(b, c);
	t[0] = a, t[1] = b, t[2] = c, t[3] = d;
}

/* 4096 * sqrt(8) / 3 * sin(pi / 9 * i) */
enum { SIN1 = 1321, SIN2 = 2482, SIN3 = 3344, SIN4 = 3803 };

INLINE void
forward_sine4(vec *t)
{
	const vec a = wasm_i16x8_add(t[0], t[3]), b = wasm_i16x8_add(t[1], t[3]), c = wasm_i16x8_sub(t[0], t[1]), d = TIMES(t[2], SIN3);
	const vec e = wasm_i16x8_sub(wasm_i16x8_add(t[0], t[1]), t[3]);
	t[0] = wasm_i16x8_add(wasm_i16x8_add(TIMES(a, SIN1), TIMES(b, SIN2)), d);
	t[1] = TIMES(e, SIN3);
	t[2] = wasm_i16x8_sub(wasm_i16x8_add(TIMES(c, SIN1), TIMES(a, SIN2)), d);
	t[3] = wasm_i16x8_add(wasm_i16x8_sub(TIMES(c, SIN2), TIMES(b, SIN1)), d);
}

/* For the first 4 lanes only, rounded once like in the specification */
INLINE void
inverse_sine4(vec *t)
{
	const vec first = zip_low16(t[0], t[1]), last = zip_low16(t[2], t[3]), half = SPLAT32(2048);
#define SUM(a, b, c, d) wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_dot_i16x8(first, PAIR16(a, b)), wasm_i32x4_dot_i16x8(last, PAIR16(c, d))), half), 12)
	const vec a = wasm_i16x8_narrow_i32x4(SUM(SIN1, SIN3, SIN4, SIN2), SUM(SIN2, SIN3, -SIN1, -SIN4));
	const vec b = wasm_i16x8_narrow_i32x4(SUM(SIN3, 0, -SIN3, SIN3), SUM(SIN4, -SIN3, SIN2, -SIN1));
#undef SUM
	t[0] = a, t[1] = swap_halves(a), t[2] = b, t[3] = swap_halves(b);
}

/* The steps of 8 sines are the same in both directions, only their order is not. */
INLINE void
forward_sine8(vec *t)
{
	const vec zero = wasm_i16x8_const_splat(0);
	vec a = t[0], b = wasm_i16x8_sub(zero, t[7]), c = wasm_i16x8_sub(zero, t[3]), d = t[4];
	vec e = wasm_i16x8_sub(zero, t[1]), f = t[6], g = t[2], h = wasm_i16x8_sub(zero, t[5]);
	HALF_TURN(c, d);
	HALF_TURN(g, h);
	BUTTERFLY(a, c);
	BUTTERFLY(b, d);
	BUTTERFLY(e, g);
	BUTTERFLY(f, h);
	TURN_ABOUT(e, f, COS16, COS48, COS48, -COS16);
	TURN_ABOUT(g, h, -COS48, COS16, COS16, COS48);
	BUTTERFLY(a, e);
	BUTTERFLY(b, f);
	BUTTERFLY(c, g);
	BUTTERFLY(d, h);
	TURN_ABOUT(a, b, COS4, COS60, COS60, -COS4);
	TURN_ABOUT(c, d, COS20, COS44, COS44, -COS20);
	TURN_ABOUT(e, f, COS36, COS28, COS28, -COS36);
	TURN_ABOUT(g, h, COS52, COS12, COS12, -COS52);
	t[0] = b, t[1] = g, t[2] = d, t[3] = e, t[4] = f, t[5] = c, t[6] = h, t[7] = a;
}

INLINE void
inverse_sine8(vec *t)
{
	const vec zero = wasm_i16x8_const_splat(0);
	vec a = t[7], b = t[0], c = t[5], d = t[2], e = t[3], f = t[4], g = t[1], h = t[6];
	TURN(a, b, COS4, COS60, COS60, -COS4);
	TURN(c, d, COS20, COS44, COS44, -COS20);
	TURN(e, f, COS36, COS28, COS28, -COS36);
	TURN(g, h, COS52, COS12, COS12, -COS52);
	BUTTERFLY(a, e);
	BUTTERFLY(b, f);
	BUTTERFLY(c, g);
	BUTTERFLY(d, h);
	TURN(e, f, COS16, COS48, COS48, -COS16);
	TURN(g, h, -COS48, COS16, COS16, COS48);
	BUTTERFLY(a, c);
	BUTTERFLY(b, d);
	BUTTERFLY(e, g);
	BUTTERFLY(f, h);
	HALF_TURN(c, d);
	HALF_TURN(g, h);
	t[0] = a, t[1] = wasm_i16x8_sub(zero, e), t[2] = g, t[3] = wasm_i16x8_sub(zero, c);
	t[4] = d, t[5] = wasm_i16x8_sub(zero, h), t[6] = f, t[7] = wasm_i16x8_sub(zero, b);
}

/* Exchange rows and columns of two blocks of 4 x 4 numbers side by side. */
INLINE void
transpose4(vec *t)
{
	const vec a = zip_low16(t[0], t[2]), b = zip_low16(t[1], t[3]), c = zip_high16(t[0], t[2]), d = zip_high16(t[1], t[3]);
	const vec e = zip_low16(a, b), f = zip_high16(a, b), g = zip_low16(c, d), h = zip_high16(c, d);
	t[0] = low_halves(e, g), t[1] = high_halves(e, g), t[2] = low_halves(f, h), t[3] = high_halves(f, h);
}

/* The waves of 8 numbers in each lane, then rows become columns. */
STEP void
forward_rows8(vec *t, int sines)
{
	if (sines)
		forward_sine8(t);
	else
		forward_cosine8(t);
	transpose8(t);
}

/* The waves of 8 rows with sines */
STEP void
waves_with_sines8(const vec *rows, vec *t, enum Transform kind)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		t[i] = wasm_i16x8_shl(rows[i], 1);
	forward_rows8(t, kind != SINE_ACROSS);
	forward_rows8(t, kind != SINE_DOWN);
	transpose8(t);
}

/* The same for rows of two blocks with 4 x 4 pixels side by side */
INLINE void
waves_with_sines4(const vec *rows, vec *out, enum Transform kind)
{
	vec t[4];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		t[i] = wasm_i16x8_shl(rows[i], 2);
	if (kind == SINE_ACROSS)
		forward_cosine4(t);
	else
		forward_sine4(t);
	transpose4(t);
	if (kind == SINE_DOWN)
		forward_cosine4(t);
	else
		forward_sine4(t);
	out[0] = low_halves(t[0], t[1]), out[1] = low_halves(t[2], t[3]);
	out[2] = high_halves(t[0], t[1]), out[3] = high_halves(t[2], t[3]);
}

/* The numbers in each lane from their 8 waves */
STEP void
inverse_rows8(vec *t, int sines)
{
	if (sines)
		inverse_sine8(t);
	else
		inverse_cosine8(t, 1);
}

/* Add the transform of these waves to the pixels, exactly like a decoder, section 7.13.3. Without a cosine, 8 numbers are doubled,
 * and 4 are multiplied with the root of 2. Between both directions, 8 x 8 numbers are halved. */
STEP void
inverse_other8(const vec *in, uint8_t *at, enum Transform kind)
{
	vec t[8];
	memcpy(t, in, sizeof(t));
	if (kind < PLAIN) {
		inverse_rows8(t, kind != SINE_DOWN);
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			t[i] = HALVED(t[i]);
	}
	transpose8(t);
	if (kind != PLAIN)
		inverse_rows8(t, kind == SINES || kind == SINE_DOWN);
	if (kind == COSINE_ACROSS) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			t[i] = HALVED(t[i]);
		transpose8(t);
	}
	/* An 8th of the numbers that were not doubled is a 16th. */
	const vec factor = wasm_i16x8_splat(kind < PLAIN || kind == COSINE_DOWN ? 1 << 11 : 1 << 12);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		add_row8(at + i * PITCH, times(t[i], factor));
}

/* One block, in two vectors: what is added to its rows */
INLINE void
rest_of_others4(const vec *in, vec *first, vec *last, enum Transform kind)
{
	vec t[4] = { in[0], swap_halves(in[0]), in[1], swap_halves(in[1]) };
	if (kind < PLAIN) {
		if (kind == SINE_DOWN)
			inverse_cosine4(t);
		else
			inverse_sine4(t);
		transpose4(t);
		if (kind == SINE_ACROSS)
			inverse_cosine4(t);
		else
			inverse_sine4(t);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			t[i] = SIXTEENTH(t[i]);
		*first = low_halves(t[0], t[1]);
		*last = low_halves(t[2], t[3]);
		return;
	}
	transpose4(t);
	/* Rows come first, but here the order only matters for the rounding. */
	if (kind == COSINE_ACROSS) {
		inverse_cosine4(t);
		transpose4(t);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		t[i] = times_root(t[i]);
	if (kind == COSINE_DOWN)
		inverse_cosine4(t);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		t[i] = SIXTEENTH(kind == PLAIN ? times_root(t[i]) : t[i]);
	*first = low_halves(t[0], t[1]);
	*last = low_halves(t[2], t[3]);
}

/* The waves without a cosine, with one down and one across for these rows of two blocks with 4 x 4 pixels side by side */
INLINE void
waves_of_others4(const vec *rows, vec waves[3][4])
{
	enum { NONE, DOWN, ACROSS };
	vec t[3][4];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		t[NONE][i] = rows[i];
		t[DOWN][i] = wasm_i16x8_shl(rows[i], 2);
	}
	transpose4(t[NONE]);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		t[ACROSS][i] = wasm_i16x8_shl(t[NONE][i], 2);
		t[NONE][i] = wasm_i16x8_shl(t[NONE][i], 3);
	}
#pragma clang loop unroll(full)
	for (int k = DOWN; k <= ACROSS; k++) {
		forward_cosine4(t[k]);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			t[k][i] = times_root(t[k][i]);
		transpose4(t[k]);
	}
#pragma clang loop unroll(full)
	for (int k = NONE; k <= ACROSS; k++) {
		waves[k][0] = low_halves(t[k][0], t[k][1]), waves[k][1] = low_halves(t[k][2], t[k][3]);
		waves[k][2] = high_halves(t[k][0], t[k][1]), waves[k][3] = high_halves(t[k][2], t[k][3]);
	}
}

/* The same for 8 rows */
STEP void
waves_of_others8(const vec *rows, vec waves[3][8])
{
	vec *const none = waves[0], *const down = waves[1], *const across = waves[2];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		down[i] = across[i] = wasm_i16x8_shl(rows[i], 2);
	transpose8(across);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		none[i] = wasm_i16x8_add(across[i], across[i]);
	forward_rows8(down, 0);
	forward_rows8(across, 0);
}

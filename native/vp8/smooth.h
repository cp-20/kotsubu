/* Puts macroblocks into the rows of a picture, and smooths their edges and those
 * of the blocks in them: the loop filter of VP8 (RFC 6386, 15) */
#pragma once
#include <stdint.h>
#include "../simd.h"
#include "state.h"

/* 15.2 to 15.4, for key frames. The simple filter does the same as the other one
 * for edges that are always rough, and has no limit on the same side.
 * Meaning: values */
static Smoothing
smoothing_of(int level, int sharpness, int simple)
PROMISE(
	needs(level >= 0 && level <= 63 && sharpness >= 0 && sharpness <= 7)
	writes()
	VP8_FRAME_MEANS(gives(returned.level == level && every(k, 16, VP8_LANE(returned, level, sharpness, simple, k))))
)
{
	int interior = level >> (sharpness > 4 ? 2 : sharpness > 0);
	if (sharpness && interior > 9 - sharpness)
		interior = 9 - sharpness;
	interior = interior ? interior : 1;
	return (Smoothing) {
		.outer = wasm_u8x16_splat(2 * level + interior + 4), .inner = wasm_u8x16_splat(2 * level + interior),
		.interior = wasm_u8x16_splat(simple ? 255 : interior), .rough = wasm_u8x16_splat(simple ? 0 : level >= 40 ? 3 : level >= 15 ? 2 : 1),
		.level = level,
	};
}

INLINE vec
difference(vec a, vec b)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a));
}

/* The larger one of the differences between b and both others. One of these is the furthest one above b or below it. */
INLINE vec
largest_step(vec a, vec b, vec c)
{
	const vec up = wasm_u8x16_sub_sat(wasm_u8x16_max(a, c), b);
	const vec down = wasm_u8x16_sub_sat(b, wasm_u8x16_min(a, c));
	return wasm_u8x16_max(up, down);
}

/* The edge between p[3] and p[4] */
typedef struct {
	vec used, rough;             /* masks */
	vec change;                  /* the number that says how much to change, or 0 */
	vec p1, p0, q0, q1;          /* the samples next to the edge, which count from 128 in the filter */
} Seam;

INLINE Seam
look_at_seam(const vec p[8], const Smoothing *s, vec limit, int outer)
{
	const vec near = wasm_u8x16_max(difference(p[2], p[3]), difference(p[5], p[4]));
	const vec before = largest_step(p[0], p[1], p[2]);
	const vec behind = largest_step(p[7], p[6], p[5]);
	const vec most = wasm_u8x16_max(near, wasm_u8x16_max(before, behind));
	const vec one = difference(p[3], p[4]);
	/* Half of the difference, rounded down: a mean is rounded up. */
	const vec half = wasm_i8x16_sub(wasm_u8x16_max(p[2], p[5]), wasm_u8x16_avgr(p[2], p[5]));
	const vec all = wasm_u8x16_add_sat(wasm_u8x16_add_sat(one, one), half);
	const vec above = wasm_v128_or(wasm_u8x16_sub_sat(most, s->interior), wasm_u8x16_sub_sat(all, limit));
	const vec sign = SPLAT8(-128);
	Seam e = { .used = wasm_i8x16_eq(above, wasm_i8x16_const_splat(0)), .rough = wasm_u8x16_ge(near, s->rough),
		.p1 = wasm_v128_xor(p[2], sign), .p0 = wasm_v128_xor(p[3], sign), .q0 = wasm_v128_xor(p[4], sign), .q1 = wasm_v128_xor(p[5], sign) };
	const vec step = wasm_i8x16_sub_sat(e.q0, e.p0);
	vec change = wasm_i8x16_sub_sat(e.p1, e.q1);
	change = wasm_i8x16_add_sat(outer ? change : wasm_v128_and(change, e.rough), step);
	change = wasm_i8x16_add_sat(wasm_i8x16_add_sat(change, step), step);
	e.change = wasm_v128_and(change, e.used);
	return e;
}

/* An eighth of a signed number, rounded down, plus 16. It counts from 128 here. */
INLINE vec
eighth(vec v)
{
	return wasm_v128_and(wasm_u16x8_shr(v, 3), SPLAT8(31));
}

/* The proofs of the compiled code can only tell which edges a macroblock has, and in which
 * order, if these are functions of their own. */
#ifndef EDGE
#define EDGE INLINE
#endif

/* Smooth an edge inside of a macroblock. */
EDGE void
smooth_inner(vec p[8], const Smoothing *s)
{
	const Seam e = look_at_seam(p, s, s->inner, 0);
	const vec sign = SPLAT8(-128), change = wasm_v128_xor(e.change, sign);
	const vec down = eighth(wasm_u8x16_add_sat(change, SPLAT8(4))), up = eighth(wasm_u8x16_add_sat(change, SPLAT8(3)));
	const vec half = wasm_i8x16_sub(wasm_u8x16_avgr(down, wasm_i8x16_const_splat(0)), SPLAT8(8));
	const vec more = wasm_v128_andnot(half, e.rough), sixteen = SPLAT8(16);
	p[2] = wasm_v128_xor(wasm_i8x16_add_sat(e.p1, more), sign);
	p[3] = wasm_v128_xor(wasm_i8x16_add_sat(e.p0, wasm_i8x16_sub(up, sixteen)), sign);
	p[4] = wasm_v128_xor(wasm_i8x16_sub_sat(e.q0, wasm_i8x16_sub(down, sixteen)), sign);
	p[5] = wasm_v128_xor(wasm_i8x16_sub_sat(e.q1, more), sign);
}

/* Smooth the edge between two macroblocks. */
EDGE void
smooth_outer(vec p[8], const Smoothing *s)
{
	const Seam e = look_at_seam(p, s, s->outer, 1);
	const vec sign = SPLAT8(-128), sixteen = SPLAT8(16);
	/* Where it's rough, the same as inside */
	const vec change = wasm_v128_xor(wasm_v128_and(e.change, e.rough), sign);
	const vec down = wasm_i8x16_sub(eighth(wasm_u8x16_add_sat(change, SPLAT8(4))), sixteen);
	const vec up = wasm_i8x16_sub(eighth(wasm_u8x16_add_sat(change, SPLAT8(3))), sixteen);
	/* Everywhere else, 27, 18 and 9 of 128 parts */
	const vec smooth = wasm_v128_andnot(e.change, e.rough), nine = SPLAT16(9), round = SPLAT16(63);
	const vec low = wasm_i16x8_mul(wasm_i16x8_extend_low_i8x16(smooth), nine), high = wasm_i16x8_mul(wasm_i16x8_extend_high_i8x16(smooth), nine);
	const vec low1 = wasm_i16x8_add(low, round), high1 = wasm_i16x8_add(high, round);
	const vec low2 = wasm_i16x8_add(low1, low), high2 = wasm_i16x8_add(high1, high);
	const vec low3 = wasm_i16x8_add(low2, low), high3 = wasm_i16x8_add(high2, high);
#define SHARES(low, high) wasm_i8x16_narrow_i16x8(wasm_i16x8_shr(low, 7), wasm_i16x8_shr(high, 7))
	const vec first = SHARES(low1, high1), second = SHARES(low2, high2), third = SHARES(low3, high3);
#undef SHARES
	p[1] = wasm_v128_xor(wasm_i8x16_add_sat(wasm_v128_xor(p[1], sign), first), sign);
	p[2] = wasm_v128_xor(wasm_i8x16_add_sat(e.p1, second), sign);
	p[3] = wasm_v128_xor(wasm_i8x16_add_sat(e.p0, wasm_i8x16_add(third, up)), sign);
	p[4] = wasm_v128_xor(wasm_i8x16_sub_sat(e.q0, wasm_i8x16_add(third, down)), sign);
	p[5] = wasm_v128_xor(wasm_i8x16_sub_sat(e.q1, second), sign);
	p[6] = wasm_v128_xor(wasm_i8x16_sub_sat(wasm_v128_xor(p[6], sign), first), sign);
}

/* The edges between blocks, in rows or columns of samples: 20 for brightness, and 12 for the colors. The
 * first four are from the macroblock before this one. */
typedef struct {
	vec y[20], color[12];
} Lines;

/* Which edges of a macroblock are smoothed: those to its neighbours, and those of the blocks in it */
typedef struct {
	int left, above, inside;
	int colors;                  /* or only those of brightness */
} Seams;

/* Smooth the edge behind the first four lines if `outer` is set, and those four lines apart in the
 * macroblock if `inside` is set. Each edge has to wait for the one before, but colors don't wait for
 * brightness. So they are next to each other here, and the processor works on both at once. */
INLINE void
smooth_lines(Lines *lines, int outer, int inside, int colors, const Smoothing *s)
PROMISE(
	needs(object(lines, sizeof(*lines)) && object(s, sizeof(*s)))
	writes(bytes(lines, sizeof(*lines)))
)
{
	vec *const y = lines->y, *const color = lines->color;
	if (outer) {
		smooth_outer(y, s);
		if (colors)
			smooth_outer(color, s);
	}
	if (!inside)
		return;
	smooth_inner(y + 4, s);
	if (colors)
		smooth_inner(color + 4, s);
	smooth_inner(y + 8, s);
	smooth_inner(y + 12, s);
}

/* ---- Rows and columns ---- */

/* Exchange the rows and columns of 4x4 numbers with 32 bits. */
INLINE void
turn(vec a, vec b, vec c, vec d, vec out[4])
{
	const vec ab = zip_low32(a, b), cd = zip_low32(c, d), ab2 = zip_high32(a, b), cd2 = zip_high32(c, d);
	out[0] = low_halves(ab, cd);
	out[1] = high_halves(ab, cd);
	out[2] = low_halves(ab2, cd2);
	out[3] = high_halves(ab2, cd2);
}

/* The same for the samples of a block */
INLINE vec
turn_block(vec v)
{
	return pick8(v, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
}

/* Exchange the rows and columns of 16x16 samples. Four times, the first half of
 * all samples gets mixed with the second one. The halves of the result need
 * different vectors after the first time, so that the registers are enough. */
INLINE void
turn_half(const vec in[8], vec out[8])
{
	vec a[8], b[8];
	for (int i = 0; i < 4; i++) {
		a[2 * i] = zip_low8(in[i], in[i + 4]);
		a[2 * i + 1] = zip_high8(in[i], in[i + 4]);
	}
	for (int i = 0; i < 4; i++) {
		b[2 * i] = zip_low8(a[i], a[i + 4]);
		b[2 * i + 1] = zip_high8(a[i], a[i + 4]);
	}
	for (int i = 0; i < 4; i++) {
		out[2 * i] = zip_low8(b[i], b[i + 4]);
		out[2 * i + 1] = zip_high8(b[i], b[i + 4]);
	}
}

INLINE void
turn_brightness(vec v[16])
{
	vec low[8], high[8];
	for (int i = 0; i < 8; i++) {
		low[i] = zip_low8(v[i], v[i + 8]);
		high[i] = zip_high8(v[i], v[i + 8]);
	}
	turn_half(low, v);
	turn_half(high, v + 8);
}

/* Each of eight columns has eight samples of u and eight of v. The rows of the
 * result, too. */
INLINE void
turn_colors(vec v[8])
{
	vec u[4], w[4];
	for (int color = 0; color < 2; color++) {
		vec a[4], b[4], *const out = color ? w : u;
		for (int i = 0; i < 4; i++)
			a[i] = color ? zip_high8(v[i], v[i + 4]) : zip_low8(v[i], v[i + 4]);
		for (int i = 0; i < 2; i++) {
			b[2 * i] = zip_low8(a[i], a[i + 2]);
			b[2 * i + 1] = zip_high8(a[i], a[i + 2]);
		}
		for (int i = 0; i < 2; i++) {
			out[2 * i] = zip_low8(b[i], b[i + 2]);
			out[2 * i + 1] = zip_high8(b[i], b[i + 2]);
		}
	}
	for (int i = 0; i < 4; i++) {
		v[2 * i] = low_halves(u[i], w[i]);
		v[2 * i + 1] = high_halves(u[i], w[i]);
	}
}

/* ---- Rows of the picture ---- */

/* In promises: four columns of a plane with eight rows from `place` on, and eight more
 * `apart` from there */
#define COLUMNS_SIZE(place, apart, stride) ((place) + (apart) + 7 * (stride) + 4)
#define COLUMNS(plane, place, apart, stride) ((stride) >= 16 && (stride) <= 1 << 15 && (place) <= 1u << 30 && \
	(apart) <= 1u << 30 && object(plane, COLUMNS_SIZE(place, apart, stride)))

INLINE void
load_columns(vec out[4], const uint8_t *plane, uint32_t place, uint32_t apart, int stride)
PROMISE(needs(COLUMNS(plane, place, apart, stride) && object(out, 4 * sizeof(vec))) writes(bytes(out, 4 * sizeof(vec))))
{
	const uint8_t *const a = plane + place, *const b = a + apart;
	vec v[4];
	for (int i = 0; i < 4; i++) {
		const uint8_t *const p = (i < 2 ? a : b) + (i & 1) * 4 * stride;
		vec rows = wasm_v128_load32_zero(p);
		rows = wasm_v128_load32_lane(p + stride, rows, 1);
		rows = wasm_v128_load32_lane(p + 2 * stride, rows, 2);
		rows = wasm_v128_load32_lane(p + 3 * stride, rows, 3);
		v[i] = turn_block(rows);
	}
	turn(v[0], v[1], v[2], v[3], out);
}

INLINE void
store_columns(const vec in[4], uint8_t *plane, uint32_t place, uint32_t apart, int stride)
PROMISE(
	needs(COLUMNS(plane, place, apart, stride) && object(in, 4 * sizeof(vec)))
	writes(bytes(plane + place, 7 * stride + 4), bytes(plane + place + apart, 7 * stride + 4))
)
{
	uint8_t *const a = plane + place, *const b = a + apart;
	vec v[4];
	turn(in[0], in[1], in[2], in[3], v);
	for (int i = 0; i < 4; i++) {
		uint8_t *const p = (i < 2 ? a : b) + (i & 1) * 4 * stride;
		const vec rows = turn_block(v[i]);
		wasm_v128_store32_lane(p, rows, 0);
		wasm_v128_store32_lane(p + stride, rows, 1);
		wasm_v128_store32_lane(p + 2 * stride, rows, 2);
		wasm_v128_store32_lane(p + 3 * stride, rows, 3);
	}
}

/* What has to be there next to samples that begin here */
#define PLACE_OF(place, stride, at) ((stride) >= 16 && (stride) <= 1 << 15 && (place) <= 1u << 30 && \
	(!(at).left || (place) >= 4) && (!(at).above || (place) >= 4 * (uint32_t) (stride)))

/* What can change if n rows of n samples begin there: the three rows above them, or the four samples on their left, and
 * all rows up to the last one. Finished rows are in front of that, and stay. */
#define REACH(at, stride) (3 * (stride) * !!(at).above + 4 * (!(at).above && (at).left))
#define CHANGED_ROWS(plane, place, n, stride, at) bytes((plane) + ((place) - REACH(at, stride)), REACH(at, stride) + ((n) - 1) * (stride) + (n))

/* Put a macroblock into the rows as it is. */
INLINE void
put_plain(const Blocks *blocks, uint8_t *to, uint8_t *u, uint8_t *v, int stride)
{
	const vec *const y = blocks->y, *const c = blocks->color;
	const int half = stride / 2;
	vec rows[4];
	for (int k = 0; k < 4; k++) {
		turn(turn_block(y[4 * k]), turn_block(y[4 * k + 1]), turn_block(y[4 * k + 2]), turn_block(y[4 * k + 3]), rows);
		for (int i = 0; i < 4; i++)
			wasm_v128_store(to + (4 * k + i) * stride, rows[i]);
	}
	for (int k = 0; k < 2; k++) {
		turn(turn_block(c[2 * k]), turn_block(c[2 * k + 1]), turn_block(c[2 * k + 4]), turn_block(c[2 * k + 5]), rows);
		for (int i = 0; i < 4; i++) {
			wasm_v128_store64_lane(u + (4 * k + i) * half, rows[i], 0);
			wasm_v128_store64_lane(v + (4 * k + i) * half, rows[i], 1);
		}
	}
}

/* Smooth the edges of a macroblock, and those next to it in the picture. Then put it there. Its brightness
 * begins at `place`, u at `color`, and v `apart` behind that. Colors have half the stride.
 * Proof: any-loads; parts 3
 * Meaning: any-loads; parts 3 */
STEP void
put_smoothed(const Blocks *blocks, uint8_t *planes, uint32_t place, uint32_t color, uint32_t apart, int stride, const Smoothing *s, Seams at)
PROMISE(
	needs(PLACE_OF(place, stride, at) && stride >= 32 && stride % 2 == 0 && PLACE_OF(color, stride / 2, at) && apart <= 1u << 30)
	needs(place + 15 * stride + 16 <= color && object(blocks, sizeof(Blocks)) && object(s, sizeof(*s)) && object(planes, color + apart + 7 * (stride / 2) + 8))
	writes(CHANGED_ROWS(planes, place, 16, stride, at), CHANGED_ROWS(planes, color, 8, stride / 2, at), CHANGED_ROWS(planes, color + apart, 8, stride / 2, at))
	VP8_SAMPLES_MEANS(
		needs(VP8_GETS_BLOCKS(blocks))
		needs(VP8_GETS_PLACE(place, color, apart, stride))
		needs(s == said_put.smoothing)
		needs(VP8_GETS_SEAMS(at) && VP8_GETS_NEXT)
	)
)
{
	Lines lines;
	const int half = stride / 2;
	uint8_t *const to = planes + place, *const u = planes + color, *const v = u + apart;
	const vec *const y = blocks->y, *const c = blocks->color;
	vec *const rows = lines.y + 4, *const color_rows = lines.color + 4;
	if (!at.left && !at.above && !at.inside) {
		put_plain(blocks, to, u, v, stride);
		return;
	}
	/* Columns of samples. There are four blocks of each color, first those of u. */
	for (int x = 0; x < 4; x++)
		turn(y[x], y[4 + x], y[8 + x], y[12 + x], rows + 4 * x);
	for (int x = 0; x < 2; x++)
		turn(c[x], c[2 + x], c[4 + x], c[6 + x], color_rows + 4 * x);
	if (at.left) {
		load_columns(lines.y, planes, place - 4, 8 * stride, stride);
		load_columns(lines.color, planes, color - 4, apart, half);
	}
	smooth_lines(&lines, at.left, at.inside, at.colors, s);
	if (at.left) {
		store_columns(lines.y, planes, place - 4, 8 * stride, stride);
		store_columns(lines.color, planes, color - 4, apart, half);
	}
	turn_brightness(rows);
	turn_colors(color_rows);
	for (int i = 0; at.above && i < 4; i++) {
		lines.y[i] = wasm_v128_load(to - (4 - i) * stride);
		lines.color[i] = wasm_v128_load64_lane(v - (4 - i) * half, wasm_v128_load64_zero(u - (4 - i) * half), 1);
	}
	smooth_lines(&lines, at.above, at.inside, at.colors, s);
	/* The first of the four never changes. */
	for (int i = 1; at.above && i < 4; i++) {
		wasm_v128_store(to - (4 - i) * stride, lines.y[i]);
		wasm_v128_store64_lane(u - (4 - i) * half, lines.color[i], 0);
		wasm_v128_store64_lane(v - (4 - i) * half, lines.color[i], 1);
	}
	for (int i = 0; i < 16; i++)
		wasm_v128_store(to + i * stride, rows[i]);
	for (int i = 0; i < 8; i++) {
		wasm_v128_store64_lane(u + i * half, color_rows[i], 0);
		wasm_v128_store64_lane(v + i * half, color_rows[i], 1);
	}
}

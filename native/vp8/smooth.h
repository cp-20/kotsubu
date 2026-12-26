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
	const vec before = wasm_u8x16_max(difference(p[0], p[1]), difference(p[1], p[2]));
	const vec behind = wasm_u8x16_max(difference(p[7], p[6]), difference(p[6], p[5]));
	const vec most = wasm_u8x16_max(near, wasm_u8x16_max(before, behind));
	const vec one = difference(p[3], p[4]), three = difference(p[2], p[5]);
	const vec all = wasm_u8x16_add_sat(wasm_u8x16_add_sat(one, one), wasm_v128_and(wasm_u16x8_shr(three, 1), SPLAT8(127)));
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

/* Smooth an edge inside of a macroblock. */
INLINE void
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
INLINE void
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

#define LINES(inner) (8 + 4 * (inner))

/* The lines are 16 rows or columns of samples. The first four are from the
 * macroblock before this one. Smooth the edge behind them if `outer` is set, and
 * then `inner` edges, which are four lines apart. */
/* Proof: unwind smooth_lines.0:4 */
STEP void
smooth_lines(vec *lines, int outer, int inner, const Smoothing *s)
PROMISE(
	needs(inner >= 0 && inner <= 3 && object(lines, sizeof(vec) * LINES(inner)) && object(s, sizeof(*s)))
	writes(bytes(lines, sizeof(vec) * LINES(inner)))
)
{
	if (outer)
		smooth_outer(lines, s);
	for (; inner; inner--)
		smooth_inner(lines += 4, s);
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

/* The rows of four blocks next to each other */
INLINE void
rows_of_blocks(vec a, vec b, vec c, vec d, vec out[4])
{
	turn(turn_block(a), turn_block(b), turn_block(c), turn_block(d), out);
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
	writes(bytes(plane, COLUMNS_SIZE(place, apart, stride)))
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

/* Which edges of a macroblock are smoothed: those to its neighbours, and those of
 * the blocks in it */
typedef struct {
	int left, above, inside;
} Seams;

/* Smooth the vertical edges of n columns of blocks, and make rows of samples behind
 * the first four lines. There are four blocks in each column. The picture has the
 * macroblock before this one in front of `place` with eight rows, and eight more
 * `apart` from there. */
INLINE void
smooth_vertical(const vec *blocks, vec *lines, int n, uint8_t *plane, uint32_t place, uint32_t apart, int stride, const Smoothing *s, Seams at)
{
	vec *const rows = lines + 4;
	vec first[4] = { blocks[0], blocks[n], blocks[2 * n], blocks[3 * n] };
	if (at.inside || at.left) {
		turn(first[0], first[1], first[2], first[3], rows);
		for (int x = 1; at.inside && x < n; x++)
			turn(blocks[x], blocks[n + x], blocks[2 * n + x], blocks[3 * n + x], rows + 4 * x);
		if (at.left)
			load_columns(lines, plane, place - 4, apart, stride);
		smooth_lines(lines, at.left, at.inside ? n - 1 : 0, s);
		if (at.left)
			store_columns(lines, plane, place - 4, apart, stride);
		if (at.inside) {
			if (n == 4)
				turn_brightness(rows);
			else
				turn_colors(rows);
			return;
		}
		turn(rows[0], rows[1], rows[2], rows[3], first);
	}
	/* Of the colors, the first two blocks and the last two belong together. */
	if (n == 4)
		for (int y = 0; y < 4; y++)
			rows_of_blocks(first[y], blocks[4 * y + 1], blocks[4 * y + 2], blocks[4 * y + 3], rows + 4 * y);
	else
		for (int y = 0; y < 2; y++)
			rows_of_blocks(first[y], blocks[2 * y + 1], first[2 + y], blocks[2 * y + 5], rows + 4 * y);
}

/* What has to be there next to a macroblock */
#define PLACE_OF(place, stride, at) ((stride) >= 16 && (stride) <= 1 << 15 && (place) <= 1u << 30 && \
	(!(at).left || (place) >= 4) && (!(at).above || (place) >= 4 * (uint32_t) (stride)))

/* Smooth the edges of a macroblock, and those next to it in the picture. Then put
 * its brightness there. Proof: any-loads */
STEP void
put_brightness(const vec blocks[16], uint8_t *plane, uint32_t place, int stride, const Smoothing *s, Seams at)
PROMISE(
	needs(PLACE_OF(place, stride, at) && object(blocks, 16 * sizeof(vec)) && object(s, sizeof(*s)) && object(plane, place + 15 * stride + 16))
	writes(bytes(plane, place + 15 * stride + 16))
)
{
	vec lines[4 + 16];
	smooth_vertical(blocks, lines, 4, plane, place, 8 * stride, stride, s, at);
	uint8_t *const to = plane + place;
	for (int i = 0; at.above && i < 4; i++)
		lines[i] = wasm_v128_load(to - (4 - i) * stride);
	smooth_lines(lines, at.above, at.inside ? 3 : 0, s);
	for (int i = 1; at.above && i < 4; i++)
		wasm_v128_store(to - (4 - i) * stride, lines[i]);
	for (int i = 0; i < 16; i++)
		wasm_v128_store(to + i * stride, lines[4 + i]);
}

/* The same for both colors. The plane of v begins `apart` behind the one of u.
 * Proof: any-loads */
STEP void
put_colors(const vec blocks[8], uint8_t *plane, uint32_t place, uint32_t apart, int stride, const Smoothing *s, Seams at)
PROMISE(
	needs(PLACE_OF(place, stride, at) && apart <= 1u << 30 && object(blocks, 8 * sizeof(vec)) && object(s, sizeof(*s)))
	needs(object(plane, place + apart + 7 * stride + 8))
	writes(bytes(plane, place + apart + 7 * stride + 8))
)
{
	vec lines[4 + 8];
	smooth_vertical(blocks, lines, 2, plane, place, apart, stride, s, at);
	uint8_t *const u = plane + place, *const v = u + apart;
	for (int i = 0; at.above && i < 4; i++)
		lines[i] = wasm_v128_load64_lane(v - (4 - i) * stride, wasm_v128_load64_zero(u - (4 - i) * stride), 1);
	smooth_lines(lines, at.above, at.inside != 0, s);
	for (int i = 1; at.above && i < 4; i++) {
		wasm_v128_store64_lane(u - (4 - i) * stride, lines[i], 0);
		wasm_v128_store64_lane(v - (4 - i) * stride, lines[i], 1);
	}
	for (int i = 0; i < 8; i++) {
		wasm_v128_store64_lane(u + i * stride, lines[4 + i], 0);
		wasm_v128_store64_lane(v + i * stride, lines[4 + i], 1);
	}
}

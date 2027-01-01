/* Drawing the frames of an animation on a canvas with marks for the pixels that change, see marks.h. The transparent pixels of such a
 * canvas are zero. */
#pragma once
#include <stdint.h>
#include <string.h>
#include "animation.h"
#include "contracts.h"
#include "mark-words.h"
#include "over.h"
#include "simd.h"

/* In promises: the marks of a row with so many columns, and one more word */
#define MARKS_OF(marks, w) object(marks, 2 * MARK_WORDS(w) + 2)

/* Add marks for these of 16 columns from x on. */
INLINE void
mark_columns(uint16_t *marks, int x, unsigned columns)
PROMISE(
	needs(x >= 0 && x < MOST_SAMPLES && columns <= 0xffff && object(marks, 2 * (x >> 4) + 4))
	writes(marks[x >> 4], marks[(x >> 4) + 1])
)
{
	const unsigned both = columns << (x & 15);
	marks[x >> 4] |= both;
	marks[(x >> 4) + 1] |= both >> 16;
}

/* Draw pixels one after another, see draw_marked(). */
static int
draw_each(uint32_t *out, const uint32_t *in, int from, int end, int blend, uint16_t *marks, int column)
PROMISE(
	needs(from >= 0 && from <= end && column >= 0 && end <= MOST_SAMPLES - column && object(out, 4 * end) && object(in, 4 * end))
	needs(MARKS_OF(marks, column + end))
	writes(bytes(out, 4 * end), whole(marks))
	gives(returned == 0 || returned == 1)
)
{
	unsigned faint = 0;
	for (int x = from; x < end; x++)
	LOOP(writes(x, faint, bytes(out, 4 * end), whole(marks)) keeps(x >= from && x <= end) lessens(end - x))
	{
		const uint32_t p = in[x], now = blend ? over(p, out[x]) : p >> 24 ? p : 0;
		faint |= ((now >> 24) + 1) & 254;
		if (now != out[x])
			mark_columns(marks, column + x, 1);
		out[x] = now;
	}
	return faint != 0;
}

/* Draw w pixels of a frame, which begin in this column of the canvas, and add a mark for each one that changes. Returns whether any of the
 * new pixels is neither opaque nor transparent. */
static int
draw_marked(uint32_t *out, const uint32_t *in, int w, int blend, uint16_t *marks, int column)
PROMISE(
	needs(w >= 0 && column >= 0 && w <= MOST_SAMPLES - column && object(out, 4 * w) && object(in, 4 * w) && MARKS_OF(marks, column + w))
	writes(bytes(out, 4 * w), whole(marks))
	gives(returned == 0 || returned == 1)
)
{
	int x = 0, faint = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(
		writes(x, faint, bytes(out, 4 * w), whole(marks))
		keeps(x >= 0 && x % 16 == 0 && x <= w && (faint == 0 || faint == 1))
		lessens(w - x)
	)
	{
		const vec p[4] = { wasm_v128_load(in + x), wasm_v128_load(in + x + 4), wasm_v128_load(in + x + 8), wasm_v128_load(in + x + 12) };
		if (blend && !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(p[0], p[1]), wasm_v128_or(p[2], p[3]))))
			continue;
		/* Where alpha is zero or 255, its sign bit selects the whole pixel. */
		const vec mask[4] = { wasm_i32x4_shr(p[0], 31), wasm_i32x4_shr(p[1], 31), wasm_i32x4_shr(p[2], 31), wasm_i32x4_shr(p[3], 31) };
		const vec left = wasm_v128_or(wasm_v128_xor(p[0], mask[0]), wasm_v128_xor(p[1], mask[1]));
		const vec right = wasm_v128_or(wasm_v128_xor(p[2], mask[2]), wasm_v128_xor(p[3], mask[3]));
		const int other = wasm_v128_any_true(wasm_u32x4_shr(wasm_v128_or(left, right), 24));
		if (!blend)
			faint |= other;
		vec now[4], same[4];
		for (int i = 0; i < 4; i++)
		LOOP(writes(i, faint, now, same) keeps(i >= 0 && i <= 4 && (faint == 0 || faint == 1)) lessens(4 - i))
		{
			const vec old = wasm_v128_load(out + x + 4 * i);
			if (other && blend) {
				now[i] = over_four(p[i], old);
				/* An alpha of 255 or zero is below 2 if one is added to it. */
				faint |= !wasm_i32x4_all_true(wasm_u32x4_gt(SPLAT32(2 << 24), wasm_i32x4_add(now[i], SPLAT32(1 << 24))));
			}
			else
				now[i] = blend ? wasm_v128_bitselect(p[i], old, mask[i]) : wasm_v128_and(p[i], wasm_u32x4_gt(p[i], SPLAT32(0xffffff)));
			same[i] = wasm_i32x4_eq(now[i], old);
		}
		const vec upper = wasm_i16x8_narrow_i32x4(same[0], same[1]), lower = wasm_i16x8_narrow_i32x4(same[2], same[3]);
		const unsigned changed = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(upper, lower)) ^ 0xffff;
		if (!changed)
			continue;
		for (int i = 0; i < 4; i++)
		COUNTS(i, 4, bytes(out, 4 * w))
			wasm_v128_store(out + x + 4 * i, now[i]);
		mark_columns(marks, column + x, changed);
	}
	return faint | draw_each(out, in, x, w, blend, marks, column);
}

/* Make w pixels transparent, which begin in this column of the canvas, and add a mark for each one that changes. */
static void
clear_marked(uint32_t *out, int w, uint16_t *marks, int column)
PROMISE(
	needs(w >= 0 && column >= 0 && w <= MOST_SAMPLES - column && object(out, 4 * w) && MARKS_OF(marks, column + w))
	writes(bytes(out, 4 * w), whole(marks))
)
{
	const vec zero = SPLAT32(0);
	int x = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x, whole(marks)) keeps(x >= 0 && x % 16 == 0 && x <= w) lessens(w - x))
	{
		const vec left = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(wasm_v128_load(out + x), zero), wasm_i32x4_eq(wasm_v128_load(out + x + 4), zero));
		const vec right = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(wasm_v128_load(out + x + 8), zero), wasm_i32x4_eq(wasm_v128_load(out + x + 12), zero));
		mark_columns(marks, column + x, wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(left, right)) ^ 0xffff);
	}
	for (; x < w; x++)
	LOOP(writes(x, whole(marks)) keeps(x >= 0 && x <= w) lessens(w - x))
		if (out[x])
			mark_columns(marks, column + x, 1);
	memset(out, 0, 4 * w);
}

/* The marks of a row of the canvas */
static inline uint16_t *
marks_of(const Animation *a, int y)
{
	return a->marks + line_start(y, a->h, MARK_WORDS(a->w));
}

/* A fact for proofs. Proof: products */
static inline void
in_words(int rows, int words)
PROMISE(needs(rows >= 0 && rows <= 1 << 13 && words >= 0 && words <= 1 << 9) writes() gives((uint32_t) (2 * words * rows) == 2 * PRODUCT(rows, words)))
{
	(void) rows, (void) words;
}

/* Remove the marks from the rows of this rectangle, and from the ones next to it, because others look at pairs of rows. */
static inline void
clear_marks(Animation *a, Rect r)
{
	const int first = r.y & ~1, rows = between(0, (r.y + r.h + 1) & ~1, a->h) - first;
	if (rows > 0) {
		in_words(rows, MARK_WORDS(a->w));
		(void) lines_start(first, rows, a->h, MARK_WORDS(a->w));
		memset(marks_of(a, first), 0, 2 * MARK_WORDS(a->w) * rows);
	}
}

/* Make w pixels of this row transparent. The canvas has marks. */
static inline void
clear_pixels(Animation *a, int y, int x, int w)
{
	clear_marked(a->canvas + line_start(y, a->h, a->w) + x, w, marks_of(a, y), x);
}

/* The same for a canvas on which red comes first. In the frame, that's blue. */
static int
draw_turned(uint32_t *out, const uint32_t *in, int w, int blend, uint16_t *marks, int column)
PROMISE(
	needs(w >= 0 && column >= 0 && w <= MOST_SAMPLES - column && object(out, 4 * w) && object(in, 4 * w) && MARKS_OF(marks, column + w))
	writes(bytes(out, 4 * w), whole(marks))
	gives(returned == 0 || returned == 1)
)
{
	enum { PART = 256 };
	uint32_t turned[PART];
	int faint = 0;
	for (int x = 0; x < w; x += PART)
	LOOP(
		writes(x, faint, turned, bytes(out, 4 * w), whole(marks))
		keeps(x >= 0 && x % PART == 0 && (x <= w || x - w < PART) && (faint == 0 || faint == 1))
		lessens(w - x + PART)
	)
	{
		const int n = w - x < PART ? w - x : PART;
		WIDE_LOOP
		for (int i = 0; i < n; i++)
		COUNTS(i, n, turned)
			turned[i] = (in[x + i] & 0xff00ff00) | (in[x + i] >> 16 & 255) | (in[x + i] & 255) << 16;
		faint |= draw_marked(out + x, turned, n, blend, marks, column + x);
	}
	return faint;
}

/* draw_marked() for a canvas with red or blue first */
static int
draw_changes(int rgba, uint32_t *out, const uint32_t *in, int w, int blend, uint16_t *marks, int column)
{
	return rgba ? draw_turned(out, in, w, blend, marks, column) : draw_marked(out, in, w, blend, marks, column);
}

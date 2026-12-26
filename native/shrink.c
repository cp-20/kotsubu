#include "shrink.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
#include "geometry.h"
#include "marks.h"
#include "simd.h"

/* The same as in resize.c. All pixels are opaque or zero. */
enum { COLUMNS_MOST = 1 << 14, ROWS_MOST = 257 };

/* ---- Changed pixels ---- */

typedef struct {
	vec first, last;           /* columns */
	int top, bottom;
} Changes;
/* None of the changed rows is behind this one. */
#define CHANGES(c, end) ((c)->top == -1 || ((c)->top >= 0 && (c)->top < (c)->bottom && (c)->bottom <= (end)))
/* The promise of a function which writes row y of a canvas from pixel x to
 * `end` */
#define WRITES_ROW(dst, x, end, y, c) \
	needs((x) >= 0 && (x) <= (end) && (end) <= MOST_SAMPLES && object(dst, 4 * (end)) && (y) >= 0 && (y) < MOST_SAMPLES) \
	needs(object(c, sizeof(*(c))) && CHANGES(c, y)) \
	writes(whole(dst), *(c)) \
	gives(CHANGES(c, (y) + 1))

static Changes
no_changes(void)
{
	return (Changes) { wasm_i32x4_splat(-1), wasm_i32x4_splat(0), -1, 0 };
}

/* Store four pixels. same becomes zero in lanes which changed. */
INLINE vec
put(uint32_t *dst, vec pixels, vec x, vec same, Changes *c)
{
	const vec equal = wasm_i32x4_eq(pixels, wasm_v128_load(dst));
	wasm_v128_store(dst, pixels);
	c->first = wasm_u32x4_min(c->first, wasm_v128_or(x, equal));
	c->last = wasm_i32x4_max(c->last, wasm_v128_andnot(x, equal));
	return wasm_v128_and(same, equal);
}

INLINE void
end_row(Changes *c, vec same, int y)
{
	if (wasm_i32x4_all_true(same))
		return;
	if (c->top < 0)
		c->top = y;
	c->bottom = y + 1;
}

/* The rectangle of all changes in a canvas of this size */
static Rect
bounds(const Changes *c, int w, int h)
PROMISE(
	needs(object(c, sizeof(*c)) && w >= 1 && w <= MOST_SAMPLES && h >= 0 && h <= MOST_SAMPLES && CHANGES(c, h))
	writes()
	gives(IN_CANVAS(returned, w, h))
)
{
	(void) h;                  /* only for the promise */
	if (c->top < 0)
		return (Rect) { 0 };
	uint32_t first[4], last[4];
	wasm_v128_store(first, c->first);
	wasm_v128_store(last, c->last);
	uint32_t x0 = first[0], x1 = last[0];
	for (int i = 1; i < 4; i++)
	COUNTS(i, 4, x0, x1)
	{
		if (first[i] < x0)
			x0 = first[i];
		if (last[i] > x1)
			x1 = last[i];
	}
	/* They are inside of the canvas anyway. But the proofs don't look at the
	 * numbers in vectors. */
	const int right = x1 < (uint32_t) w ? x1 + 1 : w, left = x0 < (uint32_t) right ? x0 : right - 1;
	return (Rect) { left, c->top, right - left, c->bottom - c->top };
}

#define COLUMNS(x) wasm_i32x4_add(wasm_i32x4_splat(x), wasm_i32x4_const(0, 1, 2, 3))

/* ---- Same size ---- */

static void
copy_canvas_row(const uint32_t *src, uint32_t *dst, int x, int end, int y, Changes *c)
PROMISE(WRITES_ROW(dst, x, end, y, c) needs(object(src, 4 * end)))
{
	const vec four = wasm_i32x4_const_splat(4);
	vec at = COLUMNS(x), same = wasm_i32x4_splat(-1);
	for (; x + 4 <= end; x += 4)
	COUNTS(x, end, at, same, c->first, c->last, whole(dst))
	{
		same = put(dst + x, wasm_v128_load(src + x), at, same, c);
		at = wasm_i32x4_add(at, four);
	}
	if (x < end) {
		uint32_t new[4] = { 0 }, old[4] = { 0 };
		memcpy(new, src + x, 4 * (end - x));
		memcpy(old, dst + x, 4 * (end - x));
		same = put(old, wasm_v128_load(new), at, same, c);
		memcpy(dst + x, old, 4 * (end - x));
	}
	end_row(c, same, y);
}

Rect
copy_update(const uint8_t *src, int w, Rect r, uint8_t *canvas)
{
	const uint32_t *const from = (const uint32_t *) src;
	uint32_t *const to = (uint32_t *) canvas;
	const int end = r.y + r.h;
	Changes c = no_changes();
	for (int y = r.y; y < end; y++)
	LOOP(writes(y, c, whole(canvas)) keeps(y >= r.y && y <= end && CHANGES(&c, y)) lessens(end - y))
	{
		const uint32_t row = line_start(y, end, w);
		copy_canvas_row(from + row, to + row, r.x, r.x + r.w, y, &c);
	}
	return bounds(&c, w, end);
}

/* ---- Marks ---- */

/* The promise of a function which writes row y of a canvas from pixel x to
 * `end`, and marks what changed. x is a multiple of four. */
#define MARKS_ROW(dst, x, end, marks) \
	needs((x) >= 0 && (x) % 4 == 0 && (x) <= (end) && (end) <= MOST_SAMPLES && object(dst, 4 * (end)) && object(marks, 2 * MARK_WORDS(end))) \
	writes(whole(dst), whole(marks))

/* Store four pixels from column x on. */
INLINE void
put_marked(uint32_t *dst, vec pixels, uint16_t *marks, int x)
{
	const vec equal = wasm_i32x4_eq(pixels, wasm_v128_load(dst));
	wasm_v128_store(dst, pixels);
	marks[x >> 4] |= (wasm_i32x4_bitmask(equal) ^ 15) << (x & 12);
}

/* The last pixels of a row, up to `end` */
static void
put_last(uint32_t *row, vec pixels, uint16_t *marks, int x, int end)
PROMISE(MARKS_ROW(row, x, end, marks) needs(x < end && end - x < 4))
{
	uint32_t old[4] = { 0 }, new[4] = { 0 };
	wasm_v128_store(new, pixels);
	memset(new + (end - x), 0, 4 * (4 - (end - x)));
	memcpy(old, row + x, 4 * (end - x));
	put_marked(old, wasm_v128_load(new), marks, x);
	memcpy(row + x, old, 4 * (end - x));
}

/* Zero for transparent pixels */
INLINE vec
seen_color(vec pixels)
{
	return wasm_v128_and(pixels, wasm_u32x4_gt(pixels, SPLAT32(0xffffff)));
}

/* The brightness or a color in the range of video, for four differences of pixels. These have 16 bits,
 * and the result is in units of 1 / 8192. */
enum { VIDEO_ONE = 1 << 13 };
INLINE vec
video_of(vec low, vec high, vec weights)
{
	const vec a = wasm_i32x4_dot_i16x8(low, weights), b = wasm_i32x4_dot_i16x8(high, weights);
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

INLINE vec
sum_lanes(vec v)
{
	const vec two = wasm_i32x4_add(v, wasm_i64x2_shuffle(v, v, 1, 0));
	return wasm_i32x4_add(two, wasm_i32x4_shuffle(two, two, 1, 0, 3, 2));
}

INLINE vec
is_beyond(vec v, int most)
{
	return wasm_i32x4_lt(wasm_i32x4_splat(most), wasm_i32x4_abs(v));
}

/* One for each group of 2 × 2 pixels in the picture, and zero for those behind it */
INLINE vec
inside_colors(const Slack *s)
{
	return wasm_i32x4_add(pick8(wasm_v128_load(s->outside), 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3), SPLAT32(1));
}

/* The sums of 2 × 2 pixels, for 8 × 2 ones. low and high have two pixels of each four. */
INLINE void
share_colors(const vec low[4], const vec high[4], vec sums[2])
{
	for (int i = 0; i < 2; i++) {
		const vec a = wasm_i16x8_add(low[i], low[i + 2]), b = wasm_i16x8_add(high[i], high[i + 2]);
		sums[i] = wasm_i16x8_add(wasm_i64x2_shuffle(a, b, 0, 2), wasm_i64x2_shuffle(a, b, 1, 3));
	}
}

/* The alpha in these sums */
INLINE vec
shared_alpha(const vec sums[2])
{
	return wasm_u32x4_shr(wasm_i32x4_shuffle(sums[0], sums[1], 1, 3, 5, 7), 16);
}

/* Are 8 × 2 pixels so close to the old ones that nobody sees a difference? If they aren't whole, some
 * of them are behind the picture, and s knows whose colors don't count. If the result is no, `tints` gets ones
 * for each 2 × 2 pixels with another alpha, or whose U or V is another one of 16 levels. */
INLINE int
pixels_look_same(const Slack *s, const vec now[4], const vec old[4], int whole, vec *tints)
PROMISE(
	needs(SLACK(s) && object(now, 4 * sizeof(vec)) && object(old, 4 * sizeof(vec)) && object(tints, sizeof(vec)))
	writes(*tints)
)
{
	const vec blue_red[2] = { KEPT16(3598, -2384, -1214, 0, 3598, -2384, -1214, 0), KEPT16(-585, -3013, 3598, 0, -585, -3013, 3598, 0) };
	vec far = SPLAT32(0), light = SPLAT32(0), low[4], high[4], old_low[4], old_high[4];
	for (int i = 0; i < 4; i++) {
		const vec a = seen_color(now[i]), b = seen_color(old[i]);
		old_low[i] = wasm_u16x8_extend_low_u8x16(b);
		old_high[i] = wasm_u16x8_extend_high_u8x16(b);
		low[i] = wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(a), old_low[i]);
		high[i] = wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(a), old_high[i]);
		const vec four = video_of(low[i], high[i], KEPT16(802, 4130, 2104, 0, 802, 4130, 2104, 0));
		const vec alpha = wasm_u32x4_gt(wasm_v128_xor(a, b), SPLAT32(0xffffff));
		far = wasm_v128_or(far, wasm_v128_or(alpha, is_beyond(four, s->each * VIDEO_ONE)));
		light = wasm_i32x4_add(light, four);
	}
	vec sums[2], change[2];
	share_colors(low, high, sums);
	for (int i = 0; i < 2; i++)
		change[i] = video_of(sums[0], sums[1], blue_red[i]);
	const int lighter = wasm_v128_any_true(wasm_v128_or(far, is_beyond(sum_lanes(light), s->sums[0] * VIDEO_ONE)));
	if (!lighter) {
		for (int i = 0; i < 2; i++) {
			const vec tint = whole ? change[i] : wasm_i32x4_mul(change[i], inside_colors(s));
			far = wasm_v128_or(far, wasm_v128_or(is_beyond(tint, s->color * 4 * VIDEO_ONE), is_beyond(sum_lanes(tint), s->sums[2] * 4 * VIDEO_ONE)));
		}
		if (!wasm_v128_any_true(far))
			return 1;
	}
	*tints = wasm_i32x4_ne(shared_alpha(sums), SPLAT32(0));
	/* Often, only grays change. */
	const vec other[2] = { wasm_i32x4_ne(change[0], SPLAT32(0)), wasm_i32x4_ne(change[1], SPLAT32(0)) };
	if (lighter && !wasm_v128_any_true(wasm_v128_or(*tints, wasm_v128_or(other[0], other[1]))))
		return 0;
	share_colors(old_low, old_high, sums);
	for (int i = 0; i < 2; i++) {
		const vec before = wasm_i32x4_add(video_of(sums[0], sums[1], blue_red[i]), SPLAT32(8 * 4 * VIDEO_ONE)), after = wasm_i32x4_add(before, change[i]);
		/* It's only another level if it changes at all, but the prover needs long to see that. */
		*tints = wasm_v128_or(*tints, wasm_v128_and(other[i], wasm_i32x4_ne(wasm_i32x4_shr(before, 19), wasm_i32x4_shr(after, 19))));
	}
	return 0;
}

/* Update 8 × 2 pixels on the screen, if somebody sees the difference. Returns the marks of both rows,
 * eight bits each, behind them the same for the columns whose color changes visibly, and then a bit that is
 * one if the new pixels aren't all opaque. */
INLINE unsigned
update_group(const uint32_t *now, uint32_t *old, int stride, const Slack *s, int whole)
PROMISE(
	needs(stride >= 8 && stride <= MOST_SAMPLES && SLACK(s) && object(now, 4 * (stride + 8)) && object(old, 4 * (stride + 8)))
	writes(whole(old))
)
{
	const vec a[4] = { wasm_v128_load(now), wasm_v128_load(now + 4), wasm_v128_load(now + stride), wasm_v128_load(now + stride + 4) };
	const vec b[4] = { wasm_v128_load(old), wasm_v128_load(old + 4), wasm_v128_load(old + stride), wasm_v128_load(old + stride + 4) };
	const vec upper = wasm_i16x8_narrow_i32x4(wasm_i32x4_ne(a[0], b[0]), wasm_i32x4_ne(a[1], b[1]));
	const vec lower = wasm_i16x8_narrow_i32x4(wasm_i32x4_ne(a[2], b[2]), wasm_i32x4_ne(a[3], b[3]));
	const unsigned changed = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(upper, lower));
	vec tints;
	if (!changed || pixels_look_same(s, a, b, whole, &tints))
		return 0;
	wasm_v128_store(old, a[0]);
	wasm_v128_store(old + 4, a[1]);
	wasm_v128_store(old + stride, a[2]);
	wasm_v128_store(old + stride + 4, a[3]);
	const vec opaque = wasm_u32x4_gt(wasm_v128_and(wasm_v128_and(a[0], a[1]), wasm_v128_and(a[2], a[3])), SPLAT32(0xfeffffff));
	return changed | (unsigned) wasm_i16x8_bitmask(tints) << 16 | (unsigned) !wasm_i32x4_all_true(opaque) << 24;
}

/* The same for a group at the end of a row, or in a last single row. The last pixels go on behind it. */
static unsigned
update_rest(const uint32_t *now, uint32_t *old, uint32_t stride, int columns, int rows, const Slack *s)
PROMISE(
	needs(columns >= 1 && columns <= 8 && rows >= 1 && rows <= 2 && stride <= MOST_SAMPLES && SLACK(s))
	needs(object(now, 4 * ((rows - 1) * stride + columns)) && object(old, 4 * ((rows - 1) * stride + columns)))
	writes(whole(old))
)
{
	uint32_t a[16], b[16];
	for (int i = 0; i < 16; i++)
	COUNTS(i, 16, a, b)
	{
		const uint32_t at = (i >= 8 && rows == 2 ? stride : 0) + (i % 8 < columns ? i % 8 : columns - 1);
		a[i] = now[at];
		b[i] = old[at];
	}
	const unsigned changed = update_group(a, b, 8, s, 0), inside = (1 << columns) - 1;
	for (int i = 0; i < rows; i++)
	COUNTS(i, rows, whole(old))
		memcpy(old + i * stride, b + 8 * i, 4 * columns);
	return changed & (1u << 24 | inside << 16 | (rows == 2 ? inside * 0x101 : inside));
}

/* A changed color reaches one more pixel on each side of its group. Add marks for that around the rows
 * from y on. `tints` has the columns of the pixels in it. `above` is the same for the rows above, and then for these. */
static void
spread_tints(uint16_t *marks, int w, int h, int y, const uint16_t *tints, uint16_t *above)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && y >= 0 && y < h && y % 2 == 0)
	needs(PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(object(tints, 2 * MARK_WORDS(w)) && object(above, 2 * MARK_WORDS(w)))
	writes(whole(marks), whole(above))
)
{
	const int words = MARK_WORDS(w);
	uint16_t *const before = y ? marks + line_start(y - 1, h, words) : NULL;
	uint16_t *const upper = marks + line_start(y, h, words), *const lower = y + 1 < h ? marks + line_start(y + 1, h, words) : NULL;
	unsigned left = 0;
	for (int i = 0; i < words; i++)
	COUNTS(i, words, left, whole(marks), whole(above))
	{
		const unsigned here = tints[i], right = i + 1 < words ? tints[i + 1] : 0;
		const uint16_t across = (here | here >> 1 | here << 1 | left >> 15 | right << 15) & (i + 1 < words ? 0xffff : (2u << ((w - 1) & 15)) - 1);
		left = here;
		if (before)
			before[i] |= across;
		upper[i] |= across | above[i];
		if (lower)
			lower[i] |= across;
		above[i] = across;
	}
}

Rect
mark_update(const uint8_t *canvas, const uint16_t *differs, int w, int h, Rect r, int step, uint8_t *screen, uint16_t *marks, int *clear)
{
	const int words = MARK_WORDS(w), start = r.x & ~7, end = r.x + r.w, first = r.y & ~1;
	/* The columns of the colors that change in a pair of rows, and of what they reach in the pair above */
	uint8_t tints[2 * MARK_WORDS(MOST_SAMPLES)];
	uint16_t above[MARK_WORDS(MOST_SAMPLES)];
	memset(tints, 0, 2 * words);
	memset(above, 0, 2 * words);
	if (first)
		memset(marks + line_start(first - 1, h, words), 0, 2 * words);
	const Slack slack = slack_of(step, 4), partial = slack_of(step, (w % 8 + 1) / 2);
	/* The rows between which there are marks */
	int y = first, top = h, bottom = 0;
	unsigned reached = 0, unlike = 0;
	for (; y < r.y + r.h; y += 2)
	LOOP(
		writes(y, top, bottom, reached, unlike, whole(screen), whole(marks), whole(tints), whole(above))
		keeps(y >= 0 && y % 2 == 0 && y <= r.y + r.h + 1 && top >= 0 && top <= h && bottom >= 0 && bottom <= h && (top == h || (top < bottom && top <= y)))
		lessens(r.y + r.h + 1 - y)
	)
	{
		const int rows = y + 1 < h ? 2 : 1;
		const uint32_t row = lines_start(y, rows, h, w);
		const uint32_t *const now = (const uint32_t *) canvas + row;
		uint32_t *const old = (uint32_t *) screen + row;
		const uint32_t word = lines_start(y, rows, h, words);
		uint8_t *const line = (uint8_t *) (marks + word);
		const uint8_t *const given = differs ? (const uint8_t *) (differs + word) : NULL;
		unsigned any = 0;            /* what update_group() says about any of these groups */
		memset(line, 0, 2 * words * rows);
		for (int x = start; x < end; x += 8)
		LOOP(writes(x, any, whole(screen), whole(marks), whole(tints)) keeps(x >= 0 && x % 8 == 0 && x <= end + 7) lessens(end + 7 - x))
		{
			/* It was already decided for the same pixels whether somebody sees a difference. */
			if (given && !(given[x >> 3] | given[(rows - 1) * 2 * words + (x >> 3)])) {
				tints[x >> 3] = 0;
				continue;
			}
			const unsigned changed = rows == 2 && x + 8 <= w ? update_group(now + x, old + x, w, &slack, 1)
				: x + 8 <= w ? update_rest(now + x, old + x, w, 8, rows, &slack)
				: update_rest(now + x, old + x, w, w - x, rows, &partial);
			line[x >> 3] = changed;
			if (rows == 2)
				line[2 * words + (x >> 3)] = changed >> 8;
			tints[x >> 3] = changed >> 16;
			any |= changed;
		}
		if (any) {
			if (top == h)
				top = y ? y - 1 : 0;
			bottom = between(0, y + 3, h);
		}
		unlike |= any;
		any = any >> 16 & 255;
		if (any | reached)
			spread_tints(marks, w, h, y, (const uint16_t *) tints, above);
		reached = any;
	}
	if (y < h)
		memcpy(marks + line_start(y, h, words), above, 2 * words);
	*clear = unlike >> 24 & 1;
	if (top >= bottom)
		return (Rect) { 0 };
	inside(top, bottom - top, h, words);
	return marked_rect(marks, words, (Rect) { 0, top, w, bottom - top });
}

/* ---- Half size ---- */

typedef struct {
	vec low, alpha, twice, table, quarter;
} HalfConstants;

/* Four pixels from two rows of eight. */
INLINE vec
half4(const uint32_t *a, const uint32_t *b, const HalfConstants *k)
{
	const vec a0 = wasm_v128_load(a), a1 = wasm_v128_load(a + 4);
	const vec b0 = wasm_v128_load(b), b1 = wasm_v128_load(b + 4);
	/* Sums of blue and red, then of green and alpha. */
	const vec e0 = wasm_i16x8_add(wasm_v128_and(a0, k->low), wasm_v128_and(b0, k->low));
	const vec e1 = wasm_i16x8_add(wasm_v128_and(a1, k->low), wasm_v128_and(b1, k->low));
	const vec o0 = wasm_i16x8_add(wasm_u16x8_shr(a0, 8), wasm_u16x8_shr(b0, 8));
	const vec o1 = wasm_i16x8_add(wasm_u16x8_shr(a1, 8), wasm_u16x8_shr(b1, 8));
	vec even = wasm_i16x8_add(wasm_i32x4_shuffle(e0, e1, 0, 2, 4, 6), wasm_i32x4_shuffle(e0, e1, 1, 3, 5, 7));
	vec odd = wasm_i16x8_add(wasm_i32x4_shuffle(o0, o1, 0, 2, 4, 6), wasm_i32x4_shuffle(o0, o1, 1, 3, 5, 7));
	/* The sum of the alphas is 255n for n opaque pixels, so its low byte is
	 * -n. Multiply the colors by 1/n, rounded. */
	vec n = pick(odd, k->alpha);
	n = wasm_i8x16_add(wasm_i8x16_add(n, n), k->twice);
	const vec factor = pick(k->table, n);
	even = times(even, factor);
	odd = times(odd, wasm_i16x8_shuffle(factor, k->quarter, 0, 9, 2, 11, 4, 13, 6, 15));
	return wasm_v128_or(even, wasm_i16x8_shl(odd, 8));
}

/* From two rows of w pixels */
static void
halve_canvas_row(const uint32_t *rows, int w, uint32_t *dst, int x, int end, uint16_t *marks)
PROMISE(MARKS_ROW(dst, x, end, marks) needs(w <= MOST_SAMPLES && 2 * end <= w && object(rows, 8 * w)))
{
	const HalfConstants k = {
		.low = SPLAT16(0xff),
		.alpha = KEPT8(2, 2, 2, 2, 6, 6, 6, 6, 10, 10, 10, 10, 14, 14, 14, 14),
		.twice = KEPT8(8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9),
		.table = KEPT16(8192, 10923, 16384, 32767, 0, 0, 0, 0),
		.quarter = SPLAT16(8192),
	};
	const uint32_t *const a = rows, *const b = rows + w;
	for (; x + 4 <= end; x += 4)
	LOOP(writes(x, whole(dst), whole(marks)) keeps(x >= entered(x) && x % 4 == 0 && x <= end) lessens(end - x))
		put_marked(dst + x, half4(a + 2 * x, b + 2 * x, &k), marks, x);
	if (x < end) {
		uint32_t top[8] = { 0 }, bottom[8] = { 0 };
		memcpy(top, a + 2 * x, 8 * (end - x));
		memcpy(bottom, b + 2 * x, 8 * (end - x));
		put_last(dst, half4(top, bottom, &k), marks, x, end);
	}
}

/* ---- Other sizes ---- */

/* Add n pixels of two weighted rows, of which the second one begins `next`
 * pixels behind the first one. The sums need all 16 bits, but canvas_column()
 * multiplies signed numbers. So they start at -32768. */
static void
add_canvas_rows(const uint32_t *a, int next, const int16_t weight[2], int16_t *sums, int n, int first)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && next >= 0 && next <= MOST_SAMPLES && object(a, 4 * (next + PADDED(n))))
	needs(object(weight, 2 * sizeof(*weight)) && object(sums, 8 * PADDED(n)))
	writes(bytes(sums, 8 * PADDED(n)))
)
{
	const uint32_t *const b = a + next;
	const vec wa = wasm_i16x8_splat(weight[0]), wb = wasm_i16x8_splat(weight[1]), start = SPLAT16(-32768);
	for (int i = 0; i < n; i += 4)
	LOOP(
		writes(i, bytes(sums, 8 * PADDED(n)))
		keeps(i >= 0 && i % 4 == 0 && i <= PADDED(n))
		lessens(PADDED(n) - i)
	)
	{
		const vec pa = wasm_v128_load(a + i), pb = wasm_v128_load(b + i);
		vec low = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(pa), wa),
			wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(pb), wb));
		vec high = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(pa), wa),
			wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(pb), wb));
		low = wasm_i16x8_add(low, first ? start : wasm_v128_load(sums + 4 * i));
		high = wasm_i16x8_add(high, first ? start : wasm_v128_load(sums + 4 * i + 8));
		wasm_v128_store(sums + 4 * i, low);
		wasm_v128_store(sums + 4 * i + 8, high);
	}
}

typedef struct {
	vec start, full, scale, round, low;
} AreaConstants;

/* One pixel as four integers, from the sums for a row of w pixels. Its pairs
 * are the next ones at *at, in a table with `all` of them. */
INLINE vec
canvas_column(const int16_t *sums, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, const AreaConstants *k)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, 8 * w + 64) && all <= 1 << 25 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, pairs, table, all) && object(k, sizeof(*k)))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const Pair *p = *at;
	vec total = k->start;
	(void) w, (void) table, (void) all; /* only for the promise */
	WALKS(p);
	for (int i = 0; i < pairs; i++, p++)
	LOOP(
		writes(i, p, total)
		keeps(i >= 0 && i <= pairs && WALKED(p, sizeof(Pair) * i))
		lessens(pairs - i)
	)
	{
		AGAIN(p);
		const vec both = any_of(p, wasm_v128_load((const char *) sums + p->offset));
		const vec channels = zip_low16(both, wasm_i64x2_shuffle(both, both, 1, 1));
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, wasm_v128_load32_splat(p->weight)));
	}
	*at = p;
	/* The colors are divided by the share of opaque pixels. Without any, the
	 * product is not a number, and its low byte is zero. */
	const vec f = wasm_f32x4_convert_i32x4(total);
	const vec inverse = wasm_f32x4_div(k->full, wasm_i32x4_shuffle(f, f, 3, 3, 3, 3));
	const vec factor = wasm_i32x4_shuffle(inverse, k->scale, 0, 1, 2, 7);
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_mul(f, factor), k->round), k->low);
}

/* A transparent pixel has no color. */
INLINE vec
clean(vec pixels)
{
	const vec zero = wasm_i32x4_const_splat(0);
	return wasm_v128_andnot(pixels, wasm_i32x4_eq(wasm_u32x4_shr(pixels, 24), zero));
}

/* Reduce the columns of the sums, of rows whose weights have the sum `down`. */
static void
average_canvas_row(const Shrink *s, int down, uint32_t *dst, int x, int end, uint16_t *marks)
PROMISE(
	MARKS_ROW(dst, x, end, marks)
	needs(object(s, sizeof(Shrink)) && SHRINK_SIZES(s) && !s->half && SHRINK_COLUMNS(s) && SHRINK_SUMS(s))
	needs(end <= s->out_w && down >= 0 && down <= ROWS_MOST)
)
{
	const int16_t *const sums = s->sums;
	const Pair *const table = s->columns;
	const int pairs = s->column_pairs, columns = PADDED(s->out_w), across = s->across;
	const uint32_t all = product(columns, pairs);
	const AreaConstants k = {
		.start = wasm_i32x4_splat(32768 * across),
		.full = SPLATF(255),
		.scale = wasm_f32x4_splat(1.f / (across * down)),
		/* Adding this leaves the rounded number in the low bits. */
		.round = SPLATF(3 << 22),
		.low = SPLAT32(0xff),
	};
	const Pair *pair = table;
	WALKS(pair);
	if (x < end)
		pair += line_start(x, columns, pairs);
#define COLUMN canvas_column(sums, s->w, table, all, &pair, pairs, &k)
	for (; x + 4 <= end; x += 4)
	LOOP(
		writes(x, pair, whole(dst), whole(marks))
		keeps(x >= entered(x) && x % 4 == 0 && x <= end && WALKED(pair, sizeof(Pair) * PRODUCT(x, pairs)))
		lessens(end - x)
	)
	{
		inside(x, 4, columns, pairs);
		AGAIN(pair);
		const vec v0 = COLUMN, v1 = COLUMN, v2 = COLUMN, v3 = COLUMN;
		const vec low = wasm_i16x8_narrow_i32x4(v0, v1), high = wasm_i16x8_narrow_i32x4(v2, v3);
		put_marked(dst + x, clean(wasm_u8x16_narrow_i16x8(low, high)), marks, x);
	}
	if (x < end) {
		uint32_t new[4] = { 0 };
		for (int i = 0; i < end - x; i++)
		LOOP(
			writes(i, pair, whole(new))
			keeps(i >= 0 && i <= end - x && WALKED(pair, sizeof(Pair) * PRODUCT(x + i, pairs)))
			lessens(end - x - i)
		)
		{
			inside(x + i, 1, columns, pairs);
			AGAIN(pair);
			const vec v = COLUMN, half = wasm_i16x8_narrow_i32x4(v, v);
			wasm_v128_store32_lane(new + i, wasm_u8x16_narrow_i16x8(half, half), 0);
		}
		put_last(dst, clean(wasm_v128_load(new)), marks, x, end);
	}
#undef COLUMN
}

/* Add up the source rows below new row y, from one column to another. Returns
 * the sum of their weights. */
static int
sum_canvas_rows(const Shrink *s, const uint32_t *pixels, int y, int from, int to)
PROMISE(
	needs(object(s, sizeof(Shrink)) && SHRINK_SIZES(s) && !s->half && SHRINK_ROWS(s) && SHRINK_SUMS(s) && SHRINK_SOURCE(s, pixels))
	needs(y >= 0 && y < s->out_h && from >= 0 && from % 4 == 0 && from < to && to <= s->w)
	writes(whole(s->sums))
	gives(returned >= 0 && returned <= ROWS_MOST)
)
{
	const int w = s->w, h = s->h;
	const Pair *const rows = s->rows + line_start(y, PADDED(s->out_h), s->row_pairs);
	int down = 0;
	exchanged(w, h);
	for (int i = 0; i < s->row_pairs; i++)
	LOOP(
		writes(i, down, whole(s->sums))
		keeps(i >= 0 && i <= s->row_pairs && down >= 0 && down <= ROWS_MOST)
		lessens(s->row_pairs - i)
	)
	{
		const Pair *const p = rows + i;
		if (i && !p->weight[0] && !p->weight[1])
			continue;
		/* None of these limits is ever reached. The safety of memory relies
		 * on them, because nothing is proven about the rows in the table. */
		const int row = between(0, p->offset, h - 1), two = p->weight[1] && row + 1 < h;
		down = between(0, down + p->weight[0] + p->weight[1], ROWS_MOST);
		add_canvas_rows(pixels + lines_start(row, 1 + two, h, w) + from, two ? w : 0, p->weight, s->sums + 4 * from, to - from, !i);
	}
	return down;
}

Shrink *
shrink_new(int w, int h, int out_w, int out_h, int grid)
{
	/* This is true for all canvases that the reader accepts, as in resize_new(). */
	if (!resizable(w, h, out_w, out_h, 1, 0, 0))
		return NULL;
	Shrink *const s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	*s = (Shrink) { .w = w, .h = h, .out_w = out_w, .out_h = out_h,
		.half = w == 2 * out_w && h == 2 * out_h };
	s->marks = calloc(product(out_h, MARK_WORDS(out_w)) + 1, sizeof(*s->marks));
	if (!s->marks) {
		shrink_free(s);
		return NULL;
	}
	if (s->half)
		return s;
	grid |= !areas_fit(h, out_h);
	const Areas x = areas_axis(w, out_w, grid, COLUMNS_MOST), y = areas_axis(h, out_h, grid, ROWS_MOST);
	Pair *rows, *columns;
	s->across = areas_sum(&x);
	s->row_pairs = areas_table(&y, &rows);
	s->rows = rows;
	s->column_pairs = areas_table(&x, &columns);
	s->columns = columns;
	s->sums = calloc(4 * w + 32, sizeof(*s->sums));
	if (!s->rows || !s->columns || !s->sums) {
		shrink_free(s);
		return NULL;
	}
	place_pairs(columns, product(PADDED(out_w), s->column_pairs), w, 4 * sizeof(*s->sums));
	return s;
}

void
shrink_free(Shrink *s)
{
	if (!s)
		return;
	free(s->rows);
	free(s->columns);
	free(s->sums);
	free(s->marks);
	free(s);
}

/* Reduce the parts of a new row which are above words with marks. */
static void
update_row(const Shrink *s, const uint32_t *pixels, int y, const uint16_t *marks, Words words, uint32_t *row)
PROMISE(
	needs(SHRINK(s))
	needs(SHRINK_SOURCE(s, pixels))
	needs(y >= 0 && y < s->out_h && object(row, 4 * s->out_w))
	needs(words.start >= 0 && words.start <= words.end && words.end <= MARK_WORDS(s->w) && object(marks, 2 * MARK_WORDS(MOST_SAMPLES)))
	writes(whole(row), whole(s->marks); IF_ANY(s->sums))
)
{
	const int w = s->w, h = s->h, out_w = s->out_w;
	uint16_t *const changed = s->marks + line_start(y, s->out_h, MARK_WORDS(out_w));
	int done = 0;
	exchanged(w, h);
	for (Words r = { .end = words.start }; (r = marked_words(marks, r.end, words.end)).start < r.end;)
	LOOP(
		writes(r, done, whole(row), whole(s->marks); IF_ANY(s->sums))
		keeps(r.end >= 0 && r.end <= words.end && done >= 0 && done <= out_w && (done % 4 == 0 || done == out_w))
		lessens(words.end - r.end)
	)
	{
		const Window columns = samples_above(16 * r.start, between(0, 16 * r.end, w), w, out_w);
		/* Whole vectors, and not those of the part before */
		const int x = larger(columns.start & ~3, done), end = between(0, PADDED(columns.end), out_w);
		if (x >= end)
			continue;
		const Window below = samples_above(x, end, out_w, w);
		if (s->half)
			halve_canvas_row(pixels + lines_start(2 * y, 2, h, w), w, row, x, end, changed);
		else
			average_canvas_row(s, sum_canvas_rows(s, pixels, y, below.start & ~3, below.end), row, x, end, changed);
		done = end;
	}
}

Rect
shrink_update(const Shrink *s, const uint8_t *src, Rect r, const uint16_t *marks, uint8_t *canvas)
{
	const uint32_t *const pixels = (const uint32_t *) src;
	uint32_t *const out = (uint32_t *) canvas;
	const int w = s->w, h = s->h, out_w = s->out_w, out_h = s->out_h;
	if (rect_empty(r))
		return (Rect) { 0 };
	const Window rows = samples_above(r.y, r.y + r.h, h, out_h);
	const Words words = words_of(r.x, r.x + r.w);
	const int stride = MARK_WORDS(out_w), source = MARK_WORDS(w);
	exchanged(w, h);
	exchanged(out_w, out_h);
	(void) product(1, source);
	for (int y = rows.start; y < rows.end; y++)
	COUNTS(y, rows.end, whole(canvas), whole(s->marks); IF_ANY(s->sums))
	{
		const Window below = samples_above(y, y + 1, out_h, h);
		const int top = larger(below.start, r.y), bottom = between(0, below.end, r.y + r.h), count = bottom - top;
		memset(s->marks + line_start(y, out_h, stride), 0, 2 * stride);
		if (count <= 0)
			continue;
		uint16_t line[MARK_WORDS(MOST_SAMPLES)];
		const uint32_t from = lines_start(top, count, h, source);
		adds_up(count - 1, 1, count, source);
		join_marks(marks + from, source, count, words, line);
		update_row(s, pixels, y, line, words, out + line_start(y, out_h, out_w));
	}
	inside(rows.end, out_h - rows.end, out_h, stride);
	return marked_rect(s->marks, stride, (Rect) { 0, rows.start, out_w, rows.end - rows.start });
}

#define FOLLOWS_MARKS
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

/* Zero for transparent pixels */
INLINE vec
seen_color(vec pixels)
{
	return wasm_v128_and(pixels, wasm_u32x4_gt(pixels, SPLAT32(0xffffff)));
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

/* Nobody sees the colors of transparent pixels, but they would count as changes, and take room in the result. */
static void
copy_canvas_row(const uint32_t *src, uint32_t *dst, int x, int end, int y, Changes *c)
PROMISE(WRITES_ROW(dst, x, end, y, c) needs(object(src, 4 * end)))
{
	const vec four = wasm_i32x4_const_splat(4);
	vec at = COLUMNS(x), same = wasm_i32x4_splat(-1);
	for (; x + 4 <= end; x += 4)
	COUNTS(x, end, at, same, c->first, c->last, whole(dst))
	{
		same = put(dst + x, seen_color(wasm_v128_load(src + x)), at, same, c);
		at = wasm_i32x4_add(at, four);
	}
	if (x < end) {
		uint32_t new[4] = { 0 }, old[4] = { 0 };
		memcpy(new, src + x, 4 * (end - x));
		memcpy(old, dst + x, 4 * (end - x));
		same = put(old, seen_color(wasm_v128_load(new)), at, same, c);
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

/* In promises: a pixel of this row has still its old color, or it has a mark. */
#define ROW_MARKED(row, marks, end) (lane < 0 || lane >= (end) || (row)[lane] == last_pixel || HAS_MARK(marks, lane))
/* The promise of a function which writes row y of a canvas from pixel x to
 * `end`, and marks what changed. x is a multiple of four. */
#define MARKS_ROW(dst, x, end, marks) \
	needs((x) >= 0 && (x) % 4 == 0 && (x) <= (end) && (end) <= MOST_SAMPLES && object(dst, 4 * (end)) && object(marks, 2 * MARK_WORDS(end))) \
	needs(ROW_MARKED(dst, marks, end)) \
	writes(bytes(dst, 4 * (end)), bytes(marks, 2 * MARK_WORDS(end))) \
	gives(ROW_MARKED(dst, marks, end))

/* Store four pixels from column x on. Proof: values */
INLINE void
put_marked(uint32_t *dst, vec pixels, uint16_t *marks, int x)
PROMISE(
	needs(x >= 0 && x % 4 == 0 && x < MOST_SAMPLES && object(dst, 16) && object(marks, 2 * ((x >> 4) + 1)))
	needs(lane < x || lane >= x + 4 || dst[lane - x] == last_pixel || HAS_MARK(marks, lane))
	writes(bytes(dst, 16), marks[x >> 4])
	gives(lane < x || lane >= x + 4 || dst[lane - x] == last_pixel || HAS_MARK(marks, lane))
	/* No mark gets lost. */
	gives((marks[x >> 4] & before(marks[x >> 4])) == before(marks[x >> 4]))
)
{
	/* CBMC takes the bytes of an unknown vector and its words for different numbers. */
	only_proof(pixels = EXACT(4, w, pixels.w[i]);)
	const vec equal = wasm_i32x4_eq(pixels, wasm_v128_load(dst));
	wasm_v128_store(dst, pixels);
	marks[x >> 4] |= (wasm_i32x4_bitmask(equal) ^ 15) << (x & 12);
}

/* Store one pixel. */
INLINE void
put_pixel(uint32_t *row, uint32_t pixel, uint16_t *marks, int x)
{
	marks[x >> 4] |= (row[x] != pixel) << (x & 15);
	row[x] = pixel;
}

/* The last pixels of a row, up to `end` */
static void
put_last(uint32_t *row, vec pixels, uint16_t *marks, int x, int end)
PROMISE(MARKS_ROW(row, x, end, marks) needs(x < end && end - x < 4))
{
	uint32_t new[4];
	wasm_v128_store(new, pixels);
	for (int i = 0; i < end - x; i++)
	LOOP(writes(i, whole(row), whole(marks)) keeps(i >= 0 && i <= end - x && ROW_MARKED(row, marks, end)) lessens(end - x - i))
		put_pixel(row, new[i], marks, x + i);
}

/* Mark which of four pixels from column x on differ, and copy them. Proof: values */
INLINE void
mark_four(const uint32_t *new, uint32_t *old, uint16_t *marks, int x)
PROMISE(
	needs(x >= 0 && x % 4 == 0 && x < MOST_SAMPLES && object(new, 16) && object(old, 16) && object(marks, 2 * ((x >> 4) + 1)))
	needs(lane < x || lane >= x + 4 || old[lane - x] == last_pixel)
	writes(bytes(old, 16), marks[x >> 4])
	gives(lane < x || lane >= x + 4 || (old[lane - x] == new[lane - x] && (new[lane - x] == last_pixel || HAS_MARK(marks, lane))))
	gives((marks[x >> 4] & before(marks[x >> 4])) == before(marks[x >> 4]))
)
{
	const vec pixels = wasm_v128_load(new), equal = wasm_i32x4_eq(pixels, wasm_v128_load(old));
	wasm_v128_store(old, pixels);
	marks[x >> 4] |= (wasm_i32x4_bitmask(equal) ^ 15) << (x & 12);
}

/* Mark what differs from the last row between these columns, and copy it. Four pixels at once can begin before
 * them, where nothing has changed. Proof: z3 */
static void
mark_row(const uint32_t *new, uint32_t *old, uint16_t *marks, int start, int end)
PROMISE(
	needs(start >= 0 && start <= end && end <= MOST_SAMPLES && object(new, 4 * end) && object(old, 4 * end) && object(marks, 2 * MARK_WORDS(end)))
	needs(lane < 0 || lane >= end || (old[lane] == last_pixel && (lane >= start || new[lane] == last_pixel)))
	writes(bytes(old, 4 * end), bytes(marks, 2 * MARK_WORDS(end)))
	gives(lane < 0 || lane >= end || (old[lane] == new[lane] && (new[lane] == last_pixel || HAS_MARK(marks, lane))))
)
{
	int x = start & ~3;
#define UP_TO(x) (ROW_MARKED(old, marks, end) && (lane < 0 || lane >= end || old[lane] == (lane < (x) ? new[lane] : last_pixel)))
	for (; x + 4 <= end; x += 4)
	LOOP(writes(x, whole(old), whole(marks)) keeps(x >= 0 && x % 4 == 0 && x <= end && UP_TO(x)) lessens(end - x))
		mark_four(new + x, old + x, marks, x);
	for (; x < end; x++)
	LOOP(writes(x, whole(old), whole(marks)) keeps(x >= 0 && x <= end && UP_TO(x)) lessens(end - x))
		put_pixel(old, new[x], marks, x);
#undef UP_TO
}

void
mark_changes(const uint8_t *canvas, int w, int h, Rect r, uint8_t *last, uint16_t *marks)
{
	const uint32_t *const from = (const uint32_t *) canvas;
	uint32_t *const to = (uint32_t *) last;
	const int words = MARK_WORDS(w), end = r.x + r.w;
	for (int y = r.y; y < r.y + r.h; y++)
	LOOP(
		writes(y, whole(last), whole(marks) marks_say(, lane))
		keeps(y >= r.y && y <= r.y + r.h)
		keeps(any_row < y ? CHANGE_KNOWN(canvas, last, marks, w, h, r) : PIXEL_IS_OLD(last, w, h))
		lessens(r.y + r.h - y)
	)
	{
		const uint32_t row = line_start(y, h, w), first = line_start(y, h, words);
		marks_say(lane = y == any_row ? any_column : -1; other_rows(y, any_row, h, w); other_rows(y, any_row, h, words);)
		memset(marks + first, 0, 2 * words);
		mark_row(from + row, to + row, marks + first, r.x, end);
	}
}

INLINE vec
sum_lanes(vec v)
{
	const vec two = wasm_i32x4_add(v, wasm_i64x2_shuffle(v, v, 1, 0));
	return wasm_i32x4_add(two, wasm_i32x4_shuffle(two, two, 1, 0, 3, 2));
}

/* A group has 8 × 2 pixels: four from the left and from the right of its upper row, then those of the lower one. Nearly
 * all time for a small animation of a drawing goes to them, so what follows has few loads, and no loops. */

/* All bits that four vectors of pixels have in common */
INLINE vec
common_bits(const vec p[4])
{
	return wasm_v128_and(wasm_v128_and(p[0], p[1]), wasm_v128_and(p[2], p[3]));
}

/* What changes in four pixels, or in sums of them, in 16 bits for each part: blue and red, and green and alpha */
typedef struct {
	vec sides, middle;
} Change;
INLINE Change
change_of(vec now, vec old)
{
	const vec low = SPLAT16(0xff);
	return (Change) { wasm_i16x8_sub(wasm_v128_and(now, low), wasm_v128_and(old, low)), wasm_i16x8_sub(wasm_u16x8_shr(now, 8), wasm_u16x8_shr(old, 8)) };
}

/* The changes of the upper and the lower row of half a group together. Here, `sides` still has 256 times the other parts in it. */
INLINE Change
change_of_rows(vec upper, vec lower, vec old_upper, vec old_lower)
{
	return (Change) {
		wasm_i16x8_sub(wasm_i16x8_add(upper, lower), wasm_i16x8_add(old_upper, old_lower)),
		wasm_i16x8_sub(wasm_i16x8_add(wasm_u16x8_shr(upper, 8), wasm_u16x8_shr(lower, 8)), wasm_i16x8_add(wasm_u16x8_shr(old_upper, 8), wasm_u16x8_shr(old_lower, 8))),
	};
}

INLINE vec
add_neighbors(vec left, vec right)
{
	return wasm_i16x8_add(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
}

/* The changes of each 2 × 2 pixels together. They are below 1024, so 16 bits know them for sure without what is above. */
INLINE Change
change_of_pairs(const vec now[4], const vec old[4])
{
	const Change left = change_of_rows(now[0], now[2], old[0], old[2]), right = change_of_rows(now[1], now[3], old[1], old[3]);
	const vec middle = add_neighbors(left.middle, right.middle);
	return (Change) { wasm_i16x8_sub(add_neighbors(left.sides, right.sides), wasm_i16x8_shl(middle, 8)), middle };
}

/* All of them together, four times */
INLINE vec
sum_changes(vec v)
{
	const vec two = wasm_i16x8_add(v, wasm_i64x2_shuffle(v, v, 1, 0));
	return wasm_i16x8_add(two, wasm_i32x4_shuffle(two, two, 1, 0, 3, 2));
}

/* The brightness or a color in the range of video is in units of 1 / 8192. */
enum { VIDEO_ONE = 1 << 13 };
INLINE vec
video_change(Change c, vec sides, vec middle)
{
	return wasm_i32x4_add(wasm_i32x4_dot_i16x8(c.sides, sides), wasm_i32x4_dot_i16x8(c.middle, middle));
}
INLINE vec
video_of(Change c, vec sides, vec middle)
{
	return wasm_i32x4_abs(video_change(c, sides, middle));
}

/* How far the brightness or a color of four changes goes at most */
INLINE vec
most_video(Change c)
{
	const vec light = video_of(c, PAIR16(802, 2104), PAIR16(4130, 0)), blue = video_of(c, PAIR16(3598, -1214), PAIR16(-2384, 0)), red = video_of(c, PAIR16(-585, 3598), PAIR16(-3013, 0));
	return wasm_i32x4_max(wasm_i32x4_max(light, blue), red);
}

/* How far pixels may be from the old ones, in each of four numbers of 32 bits. See slack.h */
typedef struct {
	vec each;       /* the brightness and colors of a pixel */
	vec pairs;      /* their sums for 2 × 2 pixels */
	vec all;        /* and for 8 × 2 pixels: brightness, blue, red, and something without a limit */
	vec line;       /* the sums of the brightness for four pixels in a row, and for two above each other */
	vec bytes;      /* If no byte differs by more than this, no pixel is too far. */
	vec green;      /* If the green of a mean of 2 × 2 pixels differs by more than this, or that of all four together,
	                 * somebody nearly always sees it. In the other cases it isn't wrong to take the new pixels, either. */
	vec level;      /* the bits of tints_of() that tell which level a color has, and all bits of the alpha */
	vec half;       /* half a level for blue and red */
	vec tiny;       /* and a quarter: a step that isn't larger doesn't count, even if it crosses into another level */
	vec uneven;     /* If blue or red of a pixel is farther from the mean of its 2 × 2 pixels, a color for all of them is wrong for some. */
} Limits;

/* No brightness or color changes by more than 7196 / 8192 of what the parts of a pixel do. */
enum { MOST_VIDEO = 3598 + 2384 + 1214 };
/* Colors have finer levels at a high quality. The step is 8 at quality 95, 14 at 90, 25 at 80 and 39 at 60. */
enum { FINE_STEP = 10, USUAL_STEP = 40 };
static inline Limits
limits_of(const Slack *s)
PROMISE(needs(SLACK(s)) writes())
{
	const int pairs = s->step * (VIDEO_ONE / 2);
	const int level = s->step <= FINE_STEP ? 4 : s->step <= USUAL_STEP ? 8 : 16;
	return (Limits) {
		.each = wasm_i32x4_splat(s->each * VIDEO_ONE),
		.pairs = wasm_i32x4_splat(pairs),
		.all = wasm_i32x4_make(s->sums[0] * VIDEO_ONE, pairs, pairs, INT32_MAX),
		.line = wasm_i32x4_splat(s->sums[0] * VIDEO_ONE),
		.bytes = wasm_i8x16_splat(between(0, s->each * VIDEO_ONE / MOST_VIDEO, 255)),
		.green = wasm_i32x4_splat((s->sums[0] / 3 + 1) << 8),
		.level = wasm_i32x4_splat((int) (0xff000000 | (unsigned) (256 - level) * 0x10001)),
		.half = wasm_i32x4_splat(level / 2 * 0x10001),
		.tiny = wasm_i32x4_splat(level / 4 * 0x10001),
		.uneven = wasm_i32x4_splat((int) (0xff00ff00 | (unsigned) between(0, s->step / 2, 255) * 0x10001)),
	};
}

/* Not zero if the changes of all pixels together are too large, or of 2 × 2 of them */
INLINE vec
sums_too_far(const Limits *l, Change pairs)
{
	const Change all = { sum_changes(pairs.sides), sum_changes(pairs.middle) };
	const vec three = video_of(all, KEPT16(802, 2104, 3598, -1214, -585, 3598, 0, 0), KEPT16(4130, 0, -2384, 0, -3013, 0, 0, 0));
	return wasm_v128_or(wasm_i32x4_gt(three, l->all), wasm_i32x4_gt(most_video(pairs), l->pairs));
}

/* How far each byte is from the old one */
INLINE vec
distance(vec now, vec old)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(now, old), wasm_u8x16_sub_sat(old, now));
}

/* How much the brightness of four pixels changes */
INLINE vec
light_change(vec now, vec old)
{
	return video_change(change_of(now, old), PAIR16(802, 2104), PAIR16(4130, 0));
}
INLINE vec
add_pairs(vec left, vec right)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
}
/* Would old pixels be a line next to the new ones? In the sums of squares, a brighter row makes up for a darker one. Many groups
 * beside each other can have the same two rows, and then somebody sees them where the picture is flat. The proofs of the compiled
 * code have this and is_seen() apart from their callers, see shrink_line() and shrink_seen() in formulas.mjs. */
#ifndef IS_SEEN
#define IS_SEEN INLINE
#endif
IS_SEEN int
has_line(const Limits *l, const vec now[4], const vec old[4])
{
	const vec a = light_change(now[0], old[0]), b = light_change(now[1], old[1]), c = light_change(now[2], old[2]), d = light_change(now[3], old[3]);
	const vec rows = wasm_i32x4_abs(add_pairs(add_pairs(a, b), add_pairs(c, d)));
	const vec columns = wasm_i32x4_max(wasm_i32x4_abs(wasm_i32x4_add(a, c)), wasm_i32x4_abs(wasm_i32x4_add(b, d)));
	return wasm_v128_any_true(wasm_i32x4_gt(wasm_i32x4_max(rows, columns), l->line));
}

/* Is a single pixel too far from the old one? Usually no byte is far enough for that. */
INLINE int
any_too_far(const Limits *l, const vec now[4], const vec old[4])
{
	const vec bytes = wasm_u8x16_max(wasm_u8x16_max(distance(now[0], old[0]), distance(now[1], old[1])), wasm_u8x16_max(distance(now[2], old[2]), distance(now[3], old[3])));
	if (!wasm_v128_any_true(wasm_u8x16_sub_sat(bytes, l->bytes)))
		return 0;
	const vec upper = wasm_i32x4_max(most_video(change_of(now[0], old[0])), most_video(change_of(now[1], old[1])));
	const vec lower = wasm_i32x4_max(most_video(change_of(now[2], old[2])), most_video(change_of(now[3], old[3])));
	return wasm_v128_any_true(wasm_i32x4_gt(wasm_i32x4_max(upper, lower), l->each));
}

/* The means of 2 × 2 pixels */
INLINE vec
means_of(const vec p[4])
{
	const vec left = wasm_u8x16_avgr(p[0], p[2]), right = wasm_u8x16_avgr(p[1], p[3]);
	return wasm_u8x16_avgr(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
}

INLINE vec
means_too_far(const Limits *l, vec now, vec old)
{
	const vec green = SPLAT32(0xff00), change = wasm_i32x4_sub(wasm_v128_and(now, green), wasm_v128_and(old, green));
	return wasm_i32x4_gt(wasm_i32x4_max(wasm_i32x4_abs(change), wasm_i32x4_abs(sum_lanes(change))), l->green);
}

/* Does somebody see a difference between 8 × 2 pixels and the old ones? `bits` are those that differ. Each brightness and color
 * has a limit of its own, so what happens to one pixel can't make up for the change of another one. That also holds for faint
 * pixels, and another alpha always counts. The means have smaller limits: those of 2 × 2 pixels half of that, and the one of all
 * pixels even less. That one is also the limit for the sum of each row of four pixels and of each column. */
IS_SEEN int
is_seen(const Limits *l, const vec now[4], const vec old[4], vec bits, vec means, vec old_means)
{
	if (wasm_v128_any_true(wasm_v128_and(bits, SPLAT32(0xff000000))))
		return 1;
	if (wasm_v128_any_true(means_too_far(l, means, old_means)))
		return 1;
	if (wasm_v128_any_true(sums_too_far(l, change_of_pairs(now, old))))
		return 1;
	return has_line(l, now, old) || any_too_far(l, now, old);
}

/* Half of how far blue and red are from green, plus half a level. So gray isn't next to another level. */
INLINE vec
tints_of(const Limits *l, vec means)
{
	const vec green = pick8(means, 1, 1, 1, -1, 5, 5, 5, -1, 9, 9, 9, -1, 13, 13, 13, -1);
	return wasm_u8x16_add_sat(wasm_u8x16_avgr(means, wasm_v128_not(green)), l->half);
}

/* A bit for both columns of each mean where one of these has another level and isn't just beside it, or whose alpha differs by more than one */
INLINE unsigned
other_tints(const Limits *l, vec now, vec old)
{
	const vec a = tints_of(l, now), b = tints_of(l, old), far = wasm_u8x16_sub_sat(distance(a, b), l->tiny);
	return wasm_i16x8_bitmask(wasm_i32x4_eq(wasm_u8x16_min(wasm_v128_and(wasm_v128_xor(a, b), l->level), far), SPLAT32(0))) ^ 255;
}

/* Ones for each 2 × 2 pixels that aren't all opaque. The encoder's mean of their colors counts each one by its
 * alpha, so means_of() doesn't tell whether that changes. */
INLINE vec
clear_pairs(const vec p[4])
{
	const vec left = wasm_v128_and(p[0], p[2]), right = wasm_v128_and(p[1], p[3]);
	const vec common = wasm_v128_and(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
	return wasm_u32x4_gt(SPLAT32(0xff000000), common);
}

/* Both columns of each pair with a change in one of them */
INLINE unsigned
changed_pairs(unsigned columns)
{
	return ((columns | columns >> 1) & 0x55) * 3;
}

/* A bit for each column with a pixel whose blue or red is far from the mean of its 2 × 2 pixels */
INLINE unsigned
uneven_columns(const Limits *l, const vec p[4], vec means)
{
	const vec tints = tints_of(l, means), left = wasm_i32x4_shuffle(tints, tints, 0, 0, 1, 1), right = wasm_i32x4_shuffle(tints, tints, 2, 2, 3, 3);
	const vec a = wasm_u8x16_max(distance(tints_of(l, p[0]), left), distance(tints_of(l, p[2]), left));
	const vec b = wasm_u8x16_max(distance(tints_of(l, p[1]), right), distance(tints_of(l, p[3]), right));
	const vec far = wasm_i16x8_narrow_i32x4(wasm_u32x4_gt(wasm_u8x16_sub_sat(a, l->uneven), SPLAT32(0)), wasm_u32x4_gt(wasm_u8x16_sub_sat(b, l->uneven), SPLAT32(0)));
	return wasm_i16x8_bitmask(far);
}

/* Update 8 × 2 pixels on the screen, if somebody sees the difference. Returns the marks of both rows,
 * eight bits each, and behind them the same for the columns whose tint changes. Then follow four pairs of bits. The first one
 * of each says that only a part of the group at these columns changes, but it had pixels of different colors: with losses, they share a color that is
 * only right for all of them together. The second one of the first pair is one if the new pixels aren't all opaque. */
enum { NEW_CLEAR = 1 << 25 };
INLINE unsigned
update_group(const uint32_t *now, uint32_t *old, int stride, const Limits *l)
PROMISE(
	needs(stride >= 8 && stride <= MOST_SAMPLES && object(l, sizeof(Limits)) && object(now, 4 * (stride + 8)) && object(old, 4 * (stride + 8)))
	writes(whole(old))
)
{
	const vec a[4] = { wasm_v128_load(now), wasm_v128_load(now + 4), wasm_v128_load(now + stride), wasm_v128_load(now + stride + 4) };
	const vec b[4] = { wasm_v128_load(old), wasm_v128_load(old + 4), wasm_v128_load(old + stride), wasm_v128_load(old + stride + 4) };
	const vec bits = wasm_v128_or(wasm_v128_or(wasm_v128_xor(a[0], b[0]), wasm_v128_xor(a[1], b[1])), wasm_v128_or(wasm_v128_xor(a[2], b[2]), wasm_v128_xor(a[3], b[3])));
	if (!wasm_v128_any_true(bits))
		return 0;
	const vec means = means_of(a), old_means = means_of(b);
	if (!is_seen(l, a, b, bits, means, old_means))
		return 0;
	wasm_v128_store(old, a[0]);
	wasm_v128_store(old + 4, a[1]);
	wasm_v128_store(old + stride, a[2]);
	wasm_v128_store(old + stride + 4, a[3]);
	const vec upper = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(a[0], b[0]), wasm_i32x4_eq(a[1], b[1])), lower = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(a[2], b[2]), wasm_i32x4_eq(a[3], b[3]));
	const unsigned changed = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(upper, lower)) ^ 0xffff, tints = other_tints(l, means, old_means);
	/* The groups of 2 × 2 with a change, and those of them that also keep a pixel */
	const unsigned pairs = changed_pairs((changed | changed >> 8) & 255), partly = pairs & changed_pairs(~(changed & changed >> 8) & 255);
	const unsigned parts = partly ? (partly & changed_pairs(uneven_columns(l, b, old_means)) & 0x55) << 24 : 0;
	if (!wasm_v128_any_true(wasm_v128_andnot(SPLAT32(0xff000000), common_bits(a))))
		return changed | tints << 16 | parts;
	const unsigned clear = wasm_i16x8_bitmask(clear_pairs(a));
	return changed | (tints | (pairs & clear)) << 16 | parts | NEW_CLEAR;
}

/* The same for a group at the end of a row, or in a last single row. The last pixels go on behind it. */
static unsigned
update_rest(const uint32_t *now, uint32_t *old, uint32_t stride, int columns, int rows, const Limits *l)
PROMISE(
	needs(columns >= 1 && columns <= 8 && rows >= 1 && rows <= 2 && stride <= MOST_SAMPLES && object(l, sizeof(Limits)))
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
	const unsigned changed = update_group(a, b, 8, l), inside = (1 << columns) - 1;
	for (int i = 0; i < rows; i++)
	COUNTS(i, rows, whole(old))
		memcpy(old + i * stride, b + 8 * i, 4 * columns);
	return changed & (NEW_CLEAR | (inside & 0x55) << 24 | inside << 16 | (rows == 2 ? inside * 0x101 : inside));
}

/* In promises: words of marks for `rows` rows of w pixels */
#define MARKED_ROWS(marks, w, rows) object(marks, 2 * (rows) * MARK_WORDS(w))

/* The last one of the words without marks in these rows that begin with `word` */
STEP int
last_unmarked(const uint16_t *marks, int w, int rows, int word)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && rows >= 1 && rows <= 2 && word >= 0 && word < MARK_WORDS(w) && MARKED_ROWS(marks, w, rows))
	writes()
	gives(returned >= word && returned < MARK_WORDS(w))
)
{
	const int words = MARK_WORDS(w), lower = (rows - 1) * words;
	int next = word + 1;
	for (; next + 8 <= words && !wasm_v128_any_true(wasm_v128_or(wasm_v128_load(marks + next), wasm_v128_load(marks + lower + next))); next += 8)
	LOOP(writes(next) keeps(next > word && next <= words) lessens(words - next))
		;
	while (next < words && !(marks[next] | marks[lower + next]))
	LOOP(writes(next) keeps(next > word && next <= words) lessens(words - next))
		next++;
	return next - 1;
}

/* Update the group at column x of these rows, and store its marks, which are zero before. Where the screen shows a frame with losses, 2 × 2 pixels with different
 * colors all get marks. Returns the same as update_group(). */
INLINE unsigned
update_at(const uint32_t *now, uint32_t *old, int w, int x, int rows, const Limits *limits, const uint8_t *mixed, uint8_t *marks, uint8_t *tints)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && x >= 0 && x < w && x % 8 == 0 && rows >= 1 && rows <= 2 && object(limits, sizeof(Limits)))
	needs(object(now, 4 * rows * w) && object(old, 4 * rows * w) && MARKED_ROWS(marks, w, rows) && MARKED_ROWS(tints, w, 1))
	needs(missing(mixed) || MARKED_ROWS(mixed, w, rows))
	writes(whole(old), whole(marks), whole(tints))
)
{
	const unsigned changed = rows == 2 && x + 8 <= w ? update_group(now + x, old + x, w, limits)
		: update_rest(now + x, old + x, w, w - x < 8 ? w - x : 8, rows, limits);
	if (!changed)
		return 0;
	const int first = x >> 3, second = 2 * MARK_WORDS(w) + first;
	const unsigned all = (changed >> 24 & 0x55) * 3 & (w - x < 8 ? (1u << (w - x)) - 1 : 255);
	marks[first] = changed | (mixed ? all & mixed[first] : all);
	if (rows == 2)
		marks[second] = changed >> 8 | (mixed ? all & mixed[second] : all);
	tints[x >> 3] = changed >> 16;
	return changed;
}

/* Update the columns from `start` to `end` of two rows, or of the last one. `marks` and `tints` have only zeros
 * before. Returns zero if nothing changes, and else a number with the last bits of update_group(). */
static unsigned
update_rows(const uint32_t *now, uint32_t *old, const uint16_t *differs, int w, int rows, int start, int end, const Limits *limits, const uint16_t *mixed, uint16_t *marks, uint16_t *tints)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && start >= 0 && start % 8 == 0 && start <= w && end >= 0 && end <= w && rows >= 1 && rows <= 2 && object(limits, sizeof(Limits)))
	needs(object(now, 4 * rows * w) && object(old, 4 * rows * w) && (missing(differs) || MARKED_ROWS(differs, w, rows)) && (missing(mixed) || MARKED_ROWS(mixed, w, rows)))
	needs(MARKED_ROWS(marks, w, rows) && MARKED_ROWS(tints, w, 1))
	writes(whole(old), whole(marks), whole(tints))
)
{
	const int words = MARK_WORDS(w);
	/* As a copy, they can stay in registers. */
	const Limits own = *limits;
	unsigned any = 0;
	for (int x = start; x < end; x += 8)
	LOOP(writes(x, any, whole(old), whole(marks), whole(tints)) keeps(x >= start && x % 8 == 0 && x <= 16 * words) lessens(16 * words - x))
	{
		const int word = x >> 4;
		const unsigned given = differs ? differs[word] | differs[(rows - 1) * words + word] : 0xffff;
		if (!given)
			x = 16 * last_unmarked(differs, w, rows, word) + 8;
		else if (given >> (x & 8) & 255)
			any |= update_at(now, old, w, x, rows, &own, (const uint8_t *) mixed, (uint8_t *) marks, (uint8_t *) tints);
	}
	return any;
}

/* Add these marks to those in memory. */
INLINE void
add_marks(uint16_t *to, vec marks)
{
	wasm_v128_store(to, wasm_v128_or(wasm_v128_load(to), marks));
}

/* The next eight words of what shows a frame with losses. Without them, that can be everything. */
INLINE vec
mixed_from(const uint16_t *mixed, uint32_t at)
{
	return mixed ? wasm_v128_load(mixed + at) : SPLAT16(-1);
}
static inline unsigned
mixed_word(const uint16_t *mixed, uint32_t at)
{
	return mixed ? mixed[at] : 0xffff;
}

/* A changed color reaches one more pixel on each side of its group. If the groups there show a frame with losses, add marks for all of their pixels, around
 * the rows from y on. `room` has the columns of the pixels in it, with a zero before and behind them. `above` is the same for the
 * rows above, and then for these. */
static void
spread_tints(uint16_t *marks, const uint16_t *mixed, int w, int h, int y, const uint16_t *room, uint16_t *above)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && y >= 0 && y < h && y % 2 == 0)
	needs(PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(missing(mixed) || object(mixed, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(object(room, 2 * MARK_WORDS(w) + 4) && object(above, 2 * MARK_WORDS(w)))
	writes(whole(marks), whole(above))
)
{
	const int words = MARK_WORDS(w);
	const uint16_t *const tints = room + 1;
	const uint32_t upper = line_start(y, h, words), lower = y + 1 < h ? line_start(y + 1, h, words) : upper;
	const uint32_t before = y ? line_start(y - 1, h, words) : upper, first = y ? line_start(y - 2, h, words) : upper;
	for (int i = 0; words >= 8 && i < words; i += 8)
	LOOP(writes(i, whole(marks), whole(above)) keeps(i >= 0 && i <= words + 7) lessens(words + 7 - i))
	{
		/* The last eight can include some again, which changes nothing. */
		const int at = i + 8 <= words ? i : words - 8;
		const vec here = wasm_v128_load(tints + at), left = wasm_u16x8_shr(wasm_v128_load(tints + at - 1), 15), right = wasm_i16x8_shl(wasm_v128_load(tints + at + 1), 15);
		const vec beside = wasm_v128_or(wasm_v128_or(here, wasm_v128_or(left, right)), wasm_v128_or(wasm_u16x8_shr(here, 1), wasm_i16x8_shl(here, 1)));
		const vec across = wasm_v128_or(wasm_v128_and(wasm_u16x8_shr(beside, 1), SPLAT16(0x5555)), wasm_v128_or(beside, wasm_v128_and(wasm_i16x8_shl(beside, 1), SPLAT16(0xaaaa))));
		const vec both = wasm_v128_or(across, wasm_v128_load(above + at));
		add_marks(marks + first + at, wasm_v128_and(across, mixed_from(mixed, first + at)));
		add_marks(marks + before + at, wasm_v128_and(across, mixed_from(mixed, before + at)));
		add_marks(marks + upper + at, wasm_v128_and(both, mixed_from(mixed, upper + at)));
		add_marks(marks + lower + at, wasm_v128_and(both, mixed_from(mixed, lower + at)));
		wasm_v128_store(above + at, across);
	}
	for (int i = 0; words < 8 && i < words; i++)
	COUNTS(i, words, whole(marks), whole(above))
	{
		const uint16_t beside = tints[i] | tints[i] >> 1 | tints[i] << 1 | tints[i - 1] >> 15 | tints[i + 1] << 15;
		const uint16_t across = beside | (beside >> 1 & 0x5555) | (beside << 1 & 0xaaaa);
		marks[first + i] |= across & mixed_word(mixed, first + i);
		marks[before + i] |= across & mixed_word(mixed, before + i);
		marks[upper + i] |= (across | above[i]) & mixed_word(mixed, upper + i);
		marks[lower + i] |= (across | above[i]) & mixed_word(mixed, lower + i);
		above[i] = across;
	}
	/* There is no pixel behind the last one. */
	const uint16_t inside = (2u << ((w - 1) & 15)) - 1;
	marks[first + words - 1] &= inside;
	marks[before + words - 1] &= inside;
	marks[upper + words - 1] &= inside;
	marks[lower + words - 1] &= inside;
	above[words - 1] &= inside;
}

Rect
mark_update(const uint8_t *canvas, const uint16_t *differs, const uint16_t *mixed, int w, int h, Rect r, int step, uint8_t *screen, uint16_t *marks, int *clear)
{
	const int words = MARK_WORDS(w), start = r.x & ~7, end = r.x + r.w, first = r.y & ~1;
	/* The columns of the colors that change in a pair of rows, and of what they reach in the pair above */
	uint16_t room[MARK_WORDS(MOST_SAMPLES) + 2], *const tints = room + 1, above[MARK_WORDS(MOST_SAMPLES)];
	memset(room, 0, 2 * words + 4);
	memset(above, 0, 2 * words);
	if (first)
		memset(marks + lines_start(first - 2, 2, h, words), 0, 4 * words);
	const Slack slack = slack_of(step, 4);
	const Limits limits = limits_of(&slack);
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
		const uint32_t row = lines_start(y, rows, h, w), word = lines_start(y, rows, h, words);
		memset(marks + word, 0, 2 * words * rows);
		if (reached)
			memset(tints, 0, 2 * words);
		const unsigned any = update_rows((const uint32_t *) canvas + row, (uint32_t *) screen + row, differs ? differs + word : NULL, w, rows, start, end, &limits, mixed ? mixed + word : NULL, marks + word, tints);
		if (any) {
			if (top == h)
				top = y ? y - 2 : 0;
			bottom = between(0, y + 4, h);
		}
		unlike |= any;
		const unsigned tinted = any >> 16 & 255;
		if (tinted | reached)
			spread_tints(marks, mixed, w, h, y, room, above);
		reached = tinted;
	}
	if (y < h) {
		const uint32_t next = line_start(y, h, words), last = y + 1 < h ? line_start(y + 1, h, words) : next;
		only_proof(
			(void) product(1, words);
			adds_up(y, 1, y + 1, words);
			__CPROVER_assert(last == (y + 1 < h ? next + words : next), "the last marks go to the next row if there is one");
		)
		WIDE_LOOP
		for (int i = 0; i < words; i++)
		COUNTS(i, words, whole(marks))
		{
			marks[next + i] = above[i] & mixed_word(mixed, next + i);
			marks[last + i] = above[i] & mixed_word(mixed, last + i);
		}
	}
	*clear = (unlike & NEW_CLEAR) != 0;
	if (top >= bottom)
		return (Rect) { 0 };
	inside(top, bottom - top, h, words);
	return marked_rect(marks, words, (Rect) { 0, top, w, bottom - top });
}

/* ---- Canvases ---- */

/* The pixels before a reduction: words, or indices of the colors in shrink_palette. All frames whose colors are the same can
 * have indices. Then only the pixels below new ones need a look at the palette. */
typedef struct {
	const uint8_t *p;
	int indexed;
} ShrinkSource;

uint32_t shrink_palette[256] __attribute__((aligned(16)));

typedef struct {
	uint32_t all;
} __attribute__((packed, may_alias)) FourIndices;

/* Four pixels from this one on */
INLINE vec
pixels_at(const uint8_t *p, uint32_t at, const int indexed)
{
	if (!indexed)
		return wasm_v128_load(p + 4 * at);
	const uint32_t indices = ((const FourIndices *) (p + at))->all;
#define COLOR(byte) ((const char *) shrink_palette + (((byte) ? indices >> (8 * (byte) - 2) : indices << 2) & 0x3fc))
	vec v = wasm_v128_load32_zero(COLOR(0));
	v = wasm_v128_load32_lane(COLOR(1), v, 1);
	v = wasm_v128_load32_lane(COLOR(2), v, 2);
	return wasm_v128_load32_lane(COLOR(3), v, 3);
#undef COLOR
}

/* ---- Half size ---- */

typedef struct {
	vec low, alpha, twice, table, quarter;
} HalfConstants;

/* Four pixels from two rows of eight. */
INLINE vec
half4(vec a0, vec a1, vec b0, vec b1, const HalfConstants *k)
{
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

/* From two rows of w pixels. Proof: z3 */
INLINE void
halve_canvas_row(const uint8_t *rows, const int indexed, int w, uint32_t *dst, int x, int end, uint16_t *marks)
PROMISE(MARKS_ROW(dst, x, end, marks) needs(w <= MOST_SAMPLES && 2 * end <= w && (indexed == 0 || indexed == 1) && object(rows, (indexed ? 2 : 8) * w)))
{
	const HalfConstants k = {
		.low = SPLAT16(0xff),
		.alpha = KEPT8(2, 2, 2, 2, 6, 6, 6, 6, 10, 10, 10, 10, 14, 14, 14, 14),
		.twice = KEPT8(8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9),
		.table = KEPT16(8192, 10923, 16384, 32767, 0, 0, 0, 0),
		.quarter = SPLAT16(8192),
	};
	const uint8_t *const a = rows, *const b = rows + (indexed ? 1 : 4) * w;
	for (; x + 4 <= end; x += 4)
	LOOP(
		writes(x, whole(dst), whole(marks))
		keeps(x >= entered(x) && x % 4 == 0 && x <= end && ROW_MARKED(dst, marks, end))
		lessens(end - x)
	)
		put_marked(dst + x, half4(pixels_at(a, 2 * x, indexed), pixels_at(a, 2 * x + 4, indexed),
			pixels_at(b, 2 * x, indexed), pixels_at(b, 2 * x + 4, indexed), &k), marks, x);
	if (x < end) {
		uint32_t top[8] = { 0 }, bottom[8] = { 0 };
		if (indexed)
			for (int i = 0; i < 2 * (end - x); i++)
			COUNTS(i, 2 * (end - x), whole(top), whole(bottom))
			{
				top[i] = shrink_palette[a[2 * x + i]];
				bottom[i] = shrink_palette[b[2 * x + i]];
			}
		else {
			memcpy(top, a + 8 * x, 8 * (end - x));
			memcpy(bottom, b + 8 * x, 8 * (end - x));
		}
		put_last(dst, half4(wasm_v128_load(top), wasm_v128_load(top + 4), wasm_v128_load(bottom), wasm_v128_load(bottom + 4), &k), marks, x, end);
	}
}

/* ---- Other sizes ---- */

/* Add n pixels of a weighted row. The sums need all 16 bits, but canvas_column()
 * multiplies signed numbers. So they start at -32768. */
static void
add_canvas_row(const uint32_t *row, int weight, int16_t *sums, int n, int first)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && object(row, 4 * PADDED(n)) && object(sums, 8 * PADDED(n)))
	writes(bytes(sums, 8 * PADDED(n)))
)
{
	const vec w = wasm_i16x8_splat(weight), start = SPLAT16(-32768);
	for (int i = 0; i < n; i += 4)
	LOOP(
		writes(i, bytes(sums, 8 * PADDED(n)))
		keeps(i >= 0 && i % 4 == 0 && i <= PADDED(n))
		lessens(PADDED(n) - i)
	)
	{
		const vec p = wasm_v128_load(row + i);
		const vec low = wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p), w), high = wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p), w);
		wasm_v128_store(sums + 4 * i, wasm_i16x8_add(low, first ? start : wasm_v128_load(sums + 4 * i)));
		wasm_v128_store(sums + 4 * i + 8, wasm_i16x8_add(high, first ? start : wasm_v128_load(sums + 4 * i + 8)));
	}
}

/* In promises: n pixels from each of these places can be read, also as whole vectors, in a canvas with room for so many. */
#define ROW_FITS(rows, k, count, n, room) ((k) >= (count) || (rows)[k] <= (room) - PADDED(n))
#define ROWS_FIT(rows, count, n, room) (ROW_FITS(rows, 0, count, n, room) && ROW_FITS(rows, 1, count, n, room) && \
	ROW_FITS(rows, 2, count, n, room) && ROW_FITS(rows, 3, count, n, room))

/* Add n pixels of two, three or four weighted rows in one pass, which begin at these places of a canvas. For the proof, `room` is
 * how many pixels it has. The first chunk adds the start; later chunks add to the sums that are there. */
static void
add_few_rows(const uint32_t *pixels, uint32_t room, const uint32_t rows[4], const int16_t weight[4], int count, int16_t *sums, int n, int first)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && count >= 2 && count <= 4 && (first == 0 || first == 1))
	needs(room >= PADDED(n) && room <= 1 << 27 && object(pixels, 4 * room))
	needs(object(rows, 4 * sizeof(*rows)) && object(weight, 4 * sizeof(*weight)) && object(sums, 8 * PADDED(n)))
	needs(ROWS_FIT(rows, count, n, room))
	writes(bytes(sums, 8 * PADDED(n)))
)
{
	(void) room;
	const vec start = SPLAT16(-32768);
#define ROW_AT(k) (pixels + rows[k])
#define WEIGHT_AT(k) wasm_i16x8_splat(weight[k])
#define STORE_PAIR(low, high, FIRST) do { \
	const vec low_ = (low), high_ = (high); \
	wasm_v128_store(sums + 4 * i, (FIRST) ? wasm_i16x8_add(low_, start) : wasm_i16x8_add(low_, wasm_v128_load(sums + 4 * i))); \
	wasm_v128_store(sums + 4 * i + 8, (FIRST) ? wasm_i16x8_add(high_, start) : wasm_i16x8_add(high_, wasm_v128_load(sums + 4 * i + 8))); \
} while (0)
#define FEW_LOOP(FIRST) \
	if (count == 2) { \
		const uint32_t *const r0 = ROW_AT(0), *const r1 = ROW_AT(1); \
		const vec w0 = WEIGHT_AT(0), w1 = WEIGHT_AT(1); \
		for (int i = 0; i < n; i += 4) \
		LOOP(writes(i, bytes(sums, 8 * PADDED(n))) keeps(i >= 0 && i % 4 == 0 && i <= PADDED(n)) lessens(PADDED(n) - i)) \
		{ \
			const vec p0 = wasm_v128_load(r0 + i), p1 = wasm_v128_load(r1 + i); \
			STORE_PAIR(wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p1), w1)), \
				wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p1), w1)), FIRST); \
		} \
	} else if (count == 3) { \
		const uint32_t *const r0 = ROW_AT(0), *const r1 = ROW_AT(1), *const r2 = ROW_AT(2); \
		const vec w0 = WEIGHT_AT(0), w1 = WEIGHT_AT(1), w2 = WEIGHT_AT(2); \
		for (int i = 0; i < n; i += 4) \
		LOOP(writes(i, bytes(sums, 8 * PADDED(n))) keeps(i >= 0 && i % 4 == 0 && i <= PADDED(n)) lessens(PADDED(n) - i)) \
		{ \
			const vec p0 = wasm_v128_load(r0 + i), p1 = wasm_v128_load(r1 + i), p2 = wasm_v128_load(r2 + i); \
			STORE_PAIR(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p1), w1)), \
					wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p2), w2)), \
				wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p1), w1)), \
					wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p2), w2)), FIRST); \
		} \
	} else { \
		const uint32_t *const r0 = ROW_AT(0), *const r1 = ROW_AT(1), *const r2 = ROW_AT(2), *const r3 = ROW_AT(3); \
		const vec w0 = WEIGHT_AT(0), w1 = WEIGHT_AT(1), w2 = WEIGHT_AT(2), w3 = WEIGHT_AT(3); \
		for (int i = 0; i < n; i += 4) \
		LOOP(writes(i, bytes(sums, 8 * PADDED(n))) keeps(i >= 0 && i % 4 == 0 && i <= PADDED(n)) lessens(PADDED(n) - i)) \
		{ \
			const vec p0 = wasm_v128_load(r0 + i), p1 = wasm_v128_load(r1 + i), p2 = wasm_v128_load(r2 + i), p3 = wasm_v128_load(r3 + i); \
			STORE_PAIR(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p1), w1)), \
					wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p2), w2), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(p3), w3))), \
				wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p0), w0), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p1), w1)), \
					wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p2), w2), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(p3), w3))), FIRST); \
		} \
	}
	if (first)
		FEW_LOOP(1)
	else
		FEW_LOOP(0)
#undef FEW_LOOP
#undef STORE_PAIR
#undef ROW_AT
#undef WEIGHT_AT
}

/* Add a chunk of one to four rows. One row goes through add_canvas_row(). */
static void
add_rows_chunk(const uint32_t *pixels, uint32_t room, const uint32_t rows[4], const int16_t weight[4], int count, int16_t *sums, int n, int first)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && count >= 1 && count <= 4 && (first == 0 || first == 1))
	needs(room >= PADDED(n) && room <= 1 << 27 && object(pixels, 4 * room))
	needs(object(rows, 4 * sizeof(*rows)) && object(weight, 4 * sizeof(*weight)) && object(sums, 8 * PADDED(n)))
	needs(ROWS_FIT(rows, count, n, room))
	writes(bytes(sums, 8 * PADDED(n)))
)
{
	if (count == 1)
		add_canvas_row(pixels + rows[0], weight[0], sums, n, first);
	else
		add_few_rows(pixels, room, rows, weight, count, sums, n, first);
}

typedef struct {
	vec start, full, scale, round, low;
} AreaConstants;

/* The sums of the four colors of one pixel, from the sums for a row of w
 * pixels. Its pairs are the next ones at *at, in a table with `all` of them. */
INLINE vec
column_sums(const int16_t *sums, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, const AreaConstants *k)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, 8 * w + 64) && all <= 1 << 26 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, pairs, table, all) && object(k, sizeof(*k)))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const Pair *p = *at;
	(void) w, (void) table, (void) all; /* only for the promise */
#define PAIR_SUM(Q) ({ \
	const Pair *const q_ = (Q); \
	const vec both_ = any_of(q_, wasm_v128_load((const char *) sums + q_->offset)); \
	const vec channels_ = wasm_i16x8_shuffle(both_, both_, 0, 4, 1, 5, 2, 6, 3, 7); \
	wasm_i32x4_dot_i16x8(channels_, any_of(q_, wasm_v128_load32_splat(q_->weight))); \
})
	/* Nearly all reductions need one, two or three pairs for each pixel. */
	if (pairs == 2) {
		vec total = wasm_i32x4_add(k->start, PAIR_SUM(p));
		total = wasm_i32x4_add(total, PAIR_SUM(p + 1));
		*at = p + 2;
		return total;
	}
	if (pairs == 3) {
		vec total = wasm_i32x4_add(k->start, PAIR_SUM(p));
		total = wasm_i32x4_add(total, PAIR_SUM(p + 1));
		total = wasm_i32x4_add(total, PAIR_SUM(p + 2));
		*at = p + 3;
		return total;
	}
	if (pairs == 1) {
		const vec total = wasm_i32x4_add(k->start, PAIR_SUM(p));
		*at = p + 1;
		return total;
	}
	only_proof(__CPROVER_assert(pairs >= 4, "the loop for a column has at least four pairs");)
	vec total = k->start;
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
		const vec channels = wasm_i16x8_shuffle(both, both, 0, 4, 1, 5, 2, 6, 3, 7);
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, any_of(p, wasm_v128_load32_splat(p->weight))));
	}
	*at = p;
#undef PAIR_SUM
	return total;
}

/* One pixel as four integers, from the sums for a row of w pixels. Its pairs
 * are the next ones at *at, in a table with `all` of them. */
INLINE vec
canvas_column(const int16_t *sums, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, const AreaConstants *k)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, 8 * w + 64) && all <= 1 << 26 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, pairs, table, all) && object(k, sizeof(*k)))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const vec total = column_sums(sums, w, table, all, at, pairs, k);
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

/* The next four pixels */
INLINE vec
average_four(const int16_t *sums, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, const AreaConstants *k)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, 8 * w + 64) && all <= 1 << 26 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && 4 * (uint32_t) pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, 4 * pairs, table, all) && object(k, sizeof(*k)))
	writes(pointer(*at))
	gives(points(*at, before(*at) + 4 * pairs))
)
{
	const vec f0 = wasm_f32x4_convert_i32x4(column_sums(sums, w, table, all, at, pairs, k));
	const vec f1 = wasm_f32x4_convert_i32x4(column_sums(sums, w, table, all, at, pairs, k));
	const vec f2 = wasm_f32x4_convert_i32x4(column_sums(sums, w, table, all, at, pairs, k));
	const vec f3 = wasm_f32x4_convert_i32x4(column_sums(sums, w, table, all, at, pairs, k));
	/* One division for the four shares of opaque pixels. */
	const vec alphas = wasm_i32x4_shuffle(wasm_i32x4_shuffle(f0, f1, 3, 7, 0, 0), wasm_i32x4_shuffle(f2, f3, 3, 7, 0, 0), 0, 1, 4, 5);
	const vec inverse = wasm_f32x4_div(k->full, alphas);
#define SCALED(f, lane) wasm_v128_and(wasm_f32x4_add(wasm_f32x4_mul(f, wasm_i32x4_shuffle(inverse, k->scale, lane, lane, lane, 7)), k->round), k->low)
	const vec v0 = SCALED(f0, 0), v1 = SCALED(f1, 1), v2 = SCALED(f2, 2), v3 = SCALED(f3, 3);
#undef SCALED
	return clean(wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(v0, v1), wasm_i16x8_narrow_i32x4(v2, v3)));
}

/* Reduce the columns of the sums, of rows whose weights have the sum `down`. Proof: z3; separate */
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
		keeps(ROW_MARKED(dst, marks, end))
		keeps(x >= entered(x) && x % 4 == 0 && x <= end && WALKED(pair, sizeof(Pair) * PRODUCT(x, pairs)))
		lessens(end - x)
	)
	{
		inside(x, 4, columns, pairs);
		AGAIN(pair);
		put_marked(dst + x, average_four(sums, s->w, table, all, &pair, pairs, &k), marks, x);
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
	needs(object(s, sizeof(Shrink)) && SHRINK_SIZES(s) && !s->half && SHRINK_ROWS(s) && SHRINK_SUMS(s) && SHRINK_SOURCE(s, pixels, 0))
	needs(y >= 0 && y < s->out_h && from >= 0 && from % 4 == 0 && from < to && to <= s->w)
	writes(whole(s->sums))
	gives(returned >= 0 && returned <= ROWS_MOST)
)
{
	const int w = s->w, h = s->h;
	const Pair *const rows = s->rows + line_start(y, PADDED(s->out_h), s->row_pairs);
	uint32_t few[4];
	int16_t weight[4];
	int count = 0, first = 1, down = 0;
	const int n = to - from;
	/* Vectors also read up to four pixels behind the canvas. */
	const uint32_t room = product(h, w) + 4;
	exchanged(w, h);
	for (int i = 0; i < s->row_pairs; i++)
	LOOP(
		writes(i, down, count, first, few, weight, whole(s->sums))
		keeps(i >= 0 && i <= s->row_pairs && down >= 0 && down <= ROWS_MOST && count >= 0 && count <= 4 && (first == 0 || first == 1) && ROWS_FIT(few, count, n, room))
		/* A nonempty table starts with a weight. A full group is added only when the next one begins. */
		keeps(i == 0 || !rows[0].weight[0] || count > 0)
		lessens(s->row_pairs - i)
	)
	{
		const Pair *const p = rows + i;
		if (i && !p->weight[0] && !p->weight[1])
			continue;
		const int row = between(0, p->offset, h - 1), two = p->weight[1] && row + 1 < h;
		down = between(0, down + p->weight[0] + p->weight[1], ROWS_MOST);
		const uint32_t base = lines_start(row, 1 + two, h, w) + from;
#define ADD_ROW(PLACE, WT) do { \
	if (count == 4) { \
		add_rows_chunk(pixels, room, few, weight, count, s->sums + 4 * from, n, first); \
		first = 0; \
		count = 0; \
	} \
	few[count] = (PLACE); \
	weight[count++] = (WT); \
} while (0)
		if (p->weight[0])
			ADD_ROW(base, p->weight[0]);
		if (two)
			ADD_ROW(base + w, p->weight[1]);
#undef ADD_ROW
	}
	if (count)
		add_rows_chunk(pixels, room, few, weight, count, s->sums + 4 * from, n, first);
	return down;
}

/* Add n pixels of these weighted rows of indices to the sums, or begin them. The rows begin at these places of a canvas, which has
 * `room` indices for the proof. */
enum { ROWS_AT_ONCE = 4 };
#define ADDS_INDICES(indices, room, rows, weight, count, sums, n, first) \
	needs((n) >= 1 && (n) <= MOST_SAMPLES && (count) >= 1 && (count) <= ROWS_AT_ONCE && ((first) == 0 || (first) == 1)) \
	needs((room) >= PADDED(n) && (room) <= 1 << 27 && object(indices, room)) \
	needs(object(rows, ROWS_AT_ONCE * sizeof(*(rows))) && object(weight, ROWS_AT_ONCE * sizeof(*(weight))) && object(sums, 8 * PADDED(n))) \
	needs(ROWS_FIT(rows, count, n, room)) \
	writes(bytes(sums, 8 * PADDED(n)))
INLINE void
add_index_rows(const uint8_t *indices, uint32_t room, const uint32_t rows[ROWS_AT_ONCE], const int16_t weight[ROWS_AT_ONCE], const int count, int16_t *sums, int n, const int first)
PROMISE(ADDS_INDICES(indices, room, rows, weight, count, sums, n, first))
{
	(void) room;
	const uint8_t *const at[ROWS_AT_ONCE] = { indices + rows[0], indices + (count > 1 ? rows[1] : 0), indices + (count > 2 ? rows[2] : 0), indices + (count > 3 ? rows[3] : 0) };
	const vec start = SPLAT16(-32768);
	vec weights[ROWS_AT_ONCE];
	int all = 0;
	for (int k = 0; k < count; k++)
	LOOP(writes(k, all, whole(weights)) keeps(k >= 0 && k <= count && all >= -32768 * k && all <= 32767 * k) lessens(count - k))
	{
		weights[k] = wasm_i16x8_splat(weight[k]);
		all += weight[k];
	}
	const vec together = wasm_i16x8_splat(all);
	for (int i = 0; i < n;)
	LOOP(writes(i, bytes(sums, 8 * PADDED(n))) keeps(i >= 0 && i <= PADDED(n) && (i % 16 == 0 || i == PADDED(n))) lessens(PADDED(n) - i))
	{
		/* Much of a recording has a single color. */
		if (i + 16 <= n) {
			const vec same = wasm_v128_load8_splat(at[0] + i);
			vec other = wasm_v128_xor(wasm_v128_load(at[0] + i), same);
			for (int k = 1; k < count; k++)
			LOOP(writes(k, other) keeps(k >= 1 && k <= count) lessens(count - k))
				other = wasm_v128_or(other, wasm_v128_xor(wasm_v128_load(at[k] + i), same));
			if (!wasm_v128_any_true(other)) {
				const vec sum = wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_splat(shrink_palette + at[0][i])), together);
				for (int16_t *to = sums + 4 * i; to < sums + 4 * i + 64; to += 8)
				LOOP(
					writes(pointer(to), bytes(sums, 8 * PADDED(n)))
					keeps(together(to, sums) && moved(to, sums) >= 8 * i && moved(to, sums) <= 8 * i + 128 && moved(to, sums) % 16 == 0)
					lessens(8 * i + 128 - moved(to, sums))
				)
				{
					remember(to, sums);
					wasm_v128_store(to, wasm_i16x8_add(sum, first ? start : wasm_v128_load(to)));
				}
				i += 16;
				continue;
			}
		}
		for (const int end = i + 16 <= n ? i + 16 : n; i < end; i += 4)
		LOOP(writes(i, bytes(sums, 8 * PADDED(n))) keeps(i >= 0 && i % 4 == 0 && i <= PADDED(end)) lessens(PADDED(end) - i))
		{
			int16_t *const to = sums + 4 * i;
			vec low = first ? start : wasm_v128_load(to), high = first ? start : wasm_v128_load(to + 8);
			for (int k = 0; k < count; k++)
			LOOP(writes(k, low, high) keeps(k >= 0 && k <= count) lessens(count - k))
			{
				const vec pixels = pixels_at(at[k], i, 1);
				low = wasm_i16x8_add(low, wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(pixels), weights[k]));
				high = wasm_i16x8_add(high, wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(pixels), weights[k]));
			}
			wasm_v128_store(to, low);
			wasm_v128_store(to + 8, high);
		}
	}
}

/* The same with a loop for each number of rows */
static void
add_some_rows(const uint8_t *indices, uint32_t room, const uint32_t rows[ROWS_AT_ONCE], const int16_t weight[ROWS_AT_ONCE], int count, int16_t *sums, int n, int first)
PROMISE(ADDS_INDICES(indices, room, rows, weight, count, sums, n, first))
{
#define ADD(count) \
	case count: \
		if (first) \
			add_index_rows(indices, room, rows, weight, count, sums, n, 1); \
		else \
			add_index_rows(indices, room, rows, weight, count, sums, n, 0); \
		break
	switch (count) {
	ADD(1);
	ADD(2);
	ADD(3);
	ADD(4);
	}
#undef ADD
}

/* The same as sum_canvas_rows() for a canvas of indices. It gives the same sums, but each step costs more here, so rows
 * without weight are left out. */
static int
sum_index_rows(const Shrink *s, const uint8_t *indices, int y, int from, int to)
PROMISE(
	needs(object(s, sizeof(Shrink)) && SHRINK_SIZES(s) && !s->half && SHRINK_ROWS(s) && SHRINK_SUMS(s) && SHRINK_SOURCE(s, indices, 1))
	needs(y >= 0 && y < s->out_h && from >= 0 && from % 4 == 0 && from < to && to <= s->w)
	writes(whole(s->sums))
	gives(returned >= 0 && returned <= ROWS_MOST)
)
{
	const int w = s->w, h = s->h, n = to - from;
	/* Vectors also read a few indices behind the canvas. */
	const uint32_t room = product(h, w) + 16;
	const Pair *const pairs = s->rows + line_start(y, PADDED(s->out_h), s->row_pairs);
	uint32_t rows[ROWS_AT_ONCE] = { from };
	int16_t weight[ROWS_AT_ONCE] = { 0 };
	int down = 0, count = 0, first = 1;
	exchanged(w, h);
	for (int i = 0; i < 2 * s->row_pairs; i++)
	LOOP(
		writes(i, down, count, first, whole(rows), whole(weight), whole(s->sums))
		keeps(i >= 0 && i <= 2 * s->row_pairs && down >= 0 && down <= ROWS_MOST && count >= 0 && count <= ROWS_AT_ONCE && (first == 0 || first == 1))
		keeps(ROW_FITS(rows, 0, 1, n, room) && ROWS_FIT(rows, count, n, room))
		lessens(2 * s->row_pairs - i)
	)
	{
		const Pair *const p = pairs + i / 2;
		if (!p->weight[i & 1])
			continue;
		if (count == ROWS_AT_ONCE) {
			add_some_rows(indices, room, rows, weight, count, s->sums + 4 * from, n, first);
			first = count = 0;
		}
		const int row = between(0, p->offset, h - 1);
		rows[count] = line_start((i & 1) && row + 1 < h ? row + 1 : row, h, w) + from;
		weight[count++] = p->weight[i & 1];
		down = between(0, down + p->weight[i & 1], ROWS_MOST);
	}
	/* Without any weight, the sums still have to begin. */
	add_some_rows(indices, room, rows, weight, larger(count, 1), s->sums + 4 * from, n, first);
	return down;
}

Shrink *
shrink_new(int w, int h, int out_w, int out_h)
{
	/* This is true for all canvases that the reader accepts, as in resize_new(). */
	if (larger(w, h) > MOST_SAMPLES || !resizable(w, h, out_w, out_h, 1, 0, 0))
		return NULL;
	Shrink *const s = calloc(1, planned_constant(sizeof(*s), PLAN_FILTER));
	if (!s)
		return NULL;
	*s = (Shrink) { .w = w, .h = h, .out_w = out_w, .out_h = out_h,
		.half = w == 2 * out_w && h == 2 * out_h };
	exchanged(out_h, MARK_WORDS(out_w));
	s->marks = calloc(planned_each(product(out_h, MARK_WORDS(out_w)) + 1, sizeof(*s->marks), PLAN_MARKS(out_w, out_h)));
	if (!s->marks) {
		shrink_free(s);
		return NULL;
	}
	if (s->half)
		return s;
	const Areas x = areas_axis(w, out_w, COLUMNS_MOST), y = areas_axis(h, out_h, ROWS_MOST);
	Pair *rows, *columns;
	s->across = areas_sum(&x);
	s->row_pairs = areas_table(&y, &rows);
	s->rows = rows;
	s->column_pairs = areas_table(&x, &columns);
	s->columns = columns;
	s->sums = calloc(planned_each(4 * w + 32, sizeof(*s->sums), PLAN_SUMS(w, out_w)));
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
update_row(const Shrink *s, const ShrinkSource *source, int y, const uint16_t *marks, Words words, uint32_t *row, uint16_t *changed)
PROMISE(
	needs(SHRINK_TABLES(s) && object(changed, 2 * MARK_WORDS(s->out_w)))
	needs(object(source, sizeof(*source)) && (source->indexed == 0 || source->indexed == 1) && SHRINK_SOURCE(s, source->p, source->indexed))
	needs(y >= 0 && y < s->out_h && object(row, 4 * s->out_w))
	needs(words.start >= 0 && words.start <= words.end && words.end <= MARK_WORDS(s->w) && object(marks, 2 * MARK_WORDS(MOST_SAMPLES)))
	needs(lane < 0 || lane >= s->out_w || row[lane] == last_pixel)
	writes(bytes(row, 4 * s->out_w), bytes(changed, 2 * MARK_WORDS(s->out_w)); IF_ANY(s->sums))
	gives(ROW_MARKED(row, changed, s->out_w))
)
{
	const int w = s->w, h = s->h, out_w = s->out_w;
	int done = 0;
	exchanged(w, h);
	for (Words r = { .end = words.start }; (r = marked_words(marks, r.end, words.end)).start < r.end;)
	LOOP(
		writes(r, done, whole(row), whole(changed); IF_ANY(s->sums))
		keeps(lane < 0 || lane >= out_w || row[lane] == last_pixel || (lane < done && HAS_MARK(changed, lane)))
		keeps(r.end >= 0 && r.end <= words.end && done >= 0 && done <= out_w && (done % 4 == 0 || done == out_w))
		lessens(words.end - r.end)
	)
	{
		/* From the first changed pixel to the last one */
		const int from = 16 * r.start + __builtin_ctz(marks[r.start] | 1 << 15), to = 16 * r.end - (__builtin_clz(marks[r.end - 1] | 1) - 16);
		const Window columns = samples_above(from, between(0, to, w), w, out_w);
		/* Whole vectors, and not those of the part before */
		const int x = larger(columns.start & ~3, done), end = between(0, PADDED(columns.end), out_w);
		if (x >= end)
			continue;
		const Window below = samples_above(x, end, out_w, w);
		const uint32_t *const pixels = (const uint32_t *) source->p;
		if (s->half && source->indexed)
			halve_canvas_row(source->p + lines_start(2 * y, 2, h, w), 1, w, row, x, end, changed);
		else if (s->half)
			halve_canvas_row((const uint8_t *) (pixels + lines_start(2 * y, 2, h, w)), 0, w, row, x, end, changed);
		else {
			const int first = below.start & ~3;
			const int down = source->indexed ? sum_index_rows(s, source->p, y, first, below.end) : sum_canvas_rows(s, pixels, y, first, below.end);
			average_canvas_row(s, down, row, x, end, changed);
		}
		done = end;
	}
}

/* The same for the marks of some rows below it, which are `stride` words apart */
static void
update_below(const Shrink *s, const ShrinkSource *source, int y, const uint16_t *marks, int stride, int count, Words words, uint32_t *row, uint16_t *changed)
PROMISE(
	needs(SHRINK_TABLES(s) && object(changed, 2 * MARK_WORDS(s->out_w)))
	needs(object(source, sizeof(*source)) && (source->indexed == 0 || source->indexed == 1) && SHRINK_SOURCE(s, source->p, source->indexed))
	needs(y >= 0 && y < s->out_h && object(row, 4 * s->out_w))
	needs(stride == MARK_WORDS(s->w) && count >= 1 && count <= MOST_SAMPLES)
	needs(words.start >= 0 && words.start <= words.end && words.end <= stride)
	needs(PRODUCT(count - 1, stride) <= 1 << 23 && object(marks, 2 * (PRODUCT(count - 1, stride) + words.end)))
	needs(lane < 0 || lane >= s->out_w || row[lane] == last_pixel)
	writes(bytes(row, 4 * s->out_w), bytes(changed, 2 * MARK_WORDS(s->out_w)), word; IF_ANY(s->sums))
	gives(ROW_MARKED(row, changed, s->out_w))
)
{
	uint16_t line[MARK_WORDS(MOST_SAMPLES)];
	join_marks(marks, stride, count, words, line);
	update_row(s, source, y, line, words, row, changed);
}

Rect
shrink_update(const Shrink *s, const uint8_t *src, const uint32_t *colors, Rect r, const uint16_t *marks, uint8_t *canvas)
{
	const ShrinkSource pixels = { src, colors != NULL };
	uint32_t *const out = (uint32_t *) canvas;
	const int w = s->w, h = s->h, out_w = s->out_w, out_h = s->out_h;
	if (rect_empty(r))
		return (Rect) { 0 };
	if (colors)
		memcpy(shrink_palette, colors, sizeof(shrink_palette));
	const Window rows = samples_above(r.y, r.y + r.h, h, out_h);
	const Words words = words_of(r.x, r.x + r.w);
	only_proof(__CPROVER_assert(words.start < words.end, "a nonempty part has at least one word of marks");)
	const int stride = MARK_WORDS(out_w), source = MARK_WORDS(w);
	exchanged(w, h);
	exchanged(out_w, out_h);
	(void) product(1, source);
	for (int y = rows.start; y < rows.end; y++)
	LOOP(
		writes(y, whole(canvas), whole(s->marks) marks_say(, lane, word); IF_ANY(s->sums))
		keeps(y >= rows.start && y <= rows.end)
		keeps(any_row >= rows.start && any_row < y ? CHANGE_HAS_MARK(canvas, s->marks, out_w, out_h) : PIXEL_IS_OLD(canvas, out_w, out_h))
		lessens(rows.end - y)
	)
	{
		marks_say(lane = y == any_row ? any_column : -1; other_rows(y, any_row, out_h, out_w); other_rows(y, any_row, out_h, stride);)
		const Window below = samples_above(y, y + 1, out_h, h);
		const int top = larger(below.start, r.y), bottom = between(0, below.end, r.y + r.h), count = bottom - top;
		uint16_t *const changed = s->marks + line_start(y, out_h, stride);
		memset(changed, 0, 2 * stride);
		if (count <= 0)
			continue;
		const uint32_t from = lines_start(top, count, h, source);
		adds_up(count - 1, 1, count, source);
		update_below(s, &pixels, y, marks + from, source, count, words, out + line_start(y, out_h, out_w), changed);
	}
	inside(rows.end, out_h - rows.end, out_h, stride);
	return marked_rect(s->marks, stride, (Rect) { 0, rows.start, out_w, rows.end - rows.start });
}

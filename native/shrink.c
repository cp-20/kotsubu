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

/* All bits that four vectors of pixels have in common */
INLINE vec
common_bits(const vec p[4])
{
	return wasm_v128_and(wasm_v128_and(p[0], p[1]), wasm_v128_and(p[2], p[3]));
}

INLINE int
all_opaque(vec common)
{
	return wasm_i32x4_all_true(wasm_u32x4_gt(common, SPLAT32(0xfeffffff)));
}

/* Compare 4 × 2 pixels with the old ones: four from now[at] on, and those below. The sums of both rows for
 * brightness, blue and red go to `sums`. Returns ones where a pixel differs by too much. */
INLINE vec
compare_pixels(const Slack *s, const vec now[4], const vec old[4], int at, vec sums[3])
{
	const vec weights[3] = { KEPT16(802, 4130, 2104, 0, 802, 4130, 2104, 0), KEPT16(3598, -2384, -1214, 0, 3598, -2384, -1214, 0), KEPT16(-585, -3013, 3598, 0, -585, -3013, 3598, 0) };
	vec far = SPLAT32(0);
	for (int i = at; i < 4; i += 2) {
		vec most = SPLAT32(0);
		const vec low = wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(now[i]), wasm_u16x8_extend_low_u8x16(old[i]));
		const vec high = wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(now[i]), wasm_u16x8_extend_high_u8x16(old[i]));
		far = wasm_v128_or(far, wasm_u32x4_gt(wasm_v128_xor(now[i], old[i]), SPLAT32(0xffffff)));
		for (int k = 0; k < 3; k++) {
			const vec four = video_of(low, high, weights[k]);
			most = wasm_i32x4_max(most, wasm_i32x4_abs(four));
			sums[k] = i == at ? four : wasm_i32x4_add(sums[k], four);
		}
		far = wasm_v128_or(far, wasm_i32x4_gt(most, wasm_i32x4_splat(s->each * VIDEO_ONE)));
	}
	return far;
}

/* Are 8 × 2 pixels so close to the old ones that nobody sees a difference? Each brightness and color has a limit of its
 * own, so what happens to one pixel can't make up for the change of another one. That also holds for faint pixels. The
 * means have smaller limits: those of 2 × 2 pixels half of that, and the one of all pixels even less. */
INLINE int
pixels_look_same(const Slack *s, const vec now[4], const vec old[4])
PROMISE(needs(SLACK(s) && object(now, 4 * sizeof(vec)) && object(old, 4 * sizeof(vec))) writes())
{
	vec left[3], right[3], far = wasm_v128_or(compare_pixels(s, now, old, 0, left), compare_pixels(s, now, old, 1, right));
	/* The sums of 2 × 2 pixels, and those of a color of all pixels, have the same limit. */
	vec most = SPLAT32(0), light = most;
	for (int k = 0; k < 3; k++) {
		const vec pairs = wasm_i32x4_add(wasm_i32x4_shuffle(left[k], right[k], 0, 2, 4, 6), wasm_i32x4_shuffle(left[k], right[k], 1, 3, 5, 7));
		const vec all = wasm_i32x4_abs(sum_lanes(pairs));
		most = wasm_i32x4_max(most, wasm_i32x4_abs(pairs));
		if (k)
			most = wasm_i32x4_max(most, all);
		else
			light = all;
	}
	far = wasm_v128_or(far, wasm_i32x4_gt(most, wasm_i32x4_splat(s->step * (VIDEO_ONE / 2))));
	far = wasm_v128_or(far, wasm_i32x4_gt(light, wasm_i32x4_splat(s->sums[0] * VIDEO_ONE)));
	return !wasm_v128_any_true(far);
}

/* A group has 8 × 2 pixels: four from the left and from the right of its upper row, then those of the lower one. */

/* The means of 2 × 2 pixels */
INLINE vec
means_of(const vec p[4])
{
	const vec left = wasm_u8x16_avgr(p[0], p[2]), right = wasm_u8x16_avgr(p[1], p[3]);
	return wasm_u8x16_avgr(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
}

/* If the green of one of these means differs by more than this, or that of all four together, somebody nearly
 * always sees it. In the other cases it isn't wrong to take the new pixels, either. */
INLINE vec
most_green(const Slack *s)
{
	return wasm_i32x4_splat((s->sums[0] / 3 + 1) << 8);
}

INLINE int
is_far(vec now, vec old, vec most)
{
	const vec green = SPLAT32(0xff00), change = wasm_i32x4_sub(wasm_v128_and(now, green), wasm_v128_and(old, green));
	return wasm_v128_any_true(wasm_v128_or(wasm_i32x4_lt(most, wasm_i32x4_abs(change)), wasm_i32x4_lt(most, wasm_i32x4_abs(sum_lanes(change)))));
}

/* May this change of 8 × 2 pixels be left out? */
INLINE int
nobody_sees(const Slack *s, const vec now[4], const vec old[4], vec means, vec old_means)
{
	return !is_far(means, old_means, most_green(s)) && pixels_look_same(s, now, old);
}

/* Half of how far blue and red are from green, plus 8. So gray isn't next to another one of 16 levels. */
INLINE vec
tints_of(vec means)
{
	const vec green = pick8(means, 1, 1, 1, -1, 5, 5, 5, -1, 9, 9, 9, -1, 13, 13, 13, -1);
	return wasm_u8x16_add_sat(wasm_u8x16_avgr(means, wasm_v128_not(green)), SPLAT32(0x080008));
}

/* Ones for each mean where one of these is another one of 16 levels, or whose alpha differs by more than one */
INLINE vec
other_tints(vec now, vec old)
{
	return wasm_i32x4_ne(wasm_v128_and(wasm_v128_xor(tints_of(now), tints_of(old)), SPLAT32(0xfff000f0)), SPLAT32(0));
}

/* The next groups, of which the second one is 8 pixels behind the first one */
INLINE void
load_groups(const uint32_t *p, int stride, int n, vec out[][4])
{
	for (int i = 0; i < n; i++)
		for (int k = 0; k < 4; k++)
			out[i][k] = wasm_v128_load(p + 8 * i + k / 2 * stride + k % 2 * 4);
}

INLINE void
store_groups(uint32_t *p, int stride, int n, const vec from[][4])
{
	for (int i = 0; i < n; i++)
		for (int k = 0; k < 4; k++)
			wasm_v128_store(p + 8 * i + k / 2 * stride + k % 2 * 4, from[i][k]);
}

/* Eight ones and zeros of 16 bits: which pixels differ in row k of a group? */
INLINE vec
other_pixels(const vec now[4], const vec old[4], int k)
{
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_ne(now[2 * k], old[2 * k]), wasm_i32x4_ne(now[2 * k + 1], old[2 * k + 1]));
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

/* Update 8 × 2 pixels on the screen, if somebody sees the difference. Returns the marks of both rows,
 * eight bits each, behind them the same for the columns whose tint changes, and then a bit that is
 * one if the new pixels aren't all opaque. */
INLINE unsigned
update_group(const uint32_t *now, uint32_t *old, int stride, const Slack *s)
PROMISE(
	needs(stride >= 8 && stride <= MOST_SAMPLES && SLACK(s) && object(now, 4 * (stride + 8)) && object(old, 4 * (stride + 8)))
	writes(whole(old))
)
{
	vec a[1][4], b[1][4];
	load_groups(now, stride, 1, a);
	load_groups(old, stride, 1, b);
	const unsigned changed = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(other_pixels(a[0], b[0], 0), other_pixels(a[0], b[0], 1)));
	if (!changed)
		return 0;
	const vec means = means_of(a[0]), old_means = means_of(b[0]);
	if (nobody_sees(s, a[0], b[0], means, old_means))
		return 0;
	store_groups(old, stride, 1, a);
	const unsigned tints = wasm_i16x8_bitmask(other_tints(means, old_means));
	if (all_opaque(common_bits(a[0])))
		return changed | tints << 16;
	const unsigned clear = wasm_i16x8_bitmask(clear_pairs(a[0]));
	return changed | (tints | (changed_pairs((changed | changed >> 8) & 255) & clear)) << 16 | 1 << 24;
}

/* The marks of 16 × 2 pixels: 16 bits for each row, then the same for the columns whose tint changes. The last
 * bit is always one. */
typedef uint64_t Marks;

/* Update two groups next to each other, if their new pixels are opaque and it's easy to see that both change.
 * Otherwise, the result is 0. */
INLINE Marks
update_two(const uint32_t *now, uint32_t *old, int stride, vec most)
PROMISE(
	needs(stride >= 16 && stride <= MOST_SAMPLES && object(now, 4 * (stride + 16)) && object(old, 4 * (stride + 16)))
	writes(whole(old))
)
{
	vec a[2][4], b[2][4];
	load_groups(now, stride, 2, a);
	if (!all_opaque(wasm_v128_and(common_bits(a[0]), common_bits(a[1]))))
		return 0;
	load_groups(old, stride, 2, b);
	const vec means[2] = { means_of(a[0]), means_of(a[1]) }, old_means[2] = { means_of(b[0]), means_of(b[1]) };
	if (!is_far(means[0], old_means[0], most) || !is_far(means[1], old_means[1], most))
		return 0;
	const Marks tints = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(other_tints(means[0], old_means[0]), other_tints(means[1], old_means[1])));
	const uint32_t upper = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(other_pixels(a[0], b[0], 0), other_pixels(a[1], b[1], 0)));
	const uint32_t lower = wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(other_pixels(a[0], b[0], 1), other_pixels(a[1], b[1], 1)));
	store_groups(old, stride, 2, a);
	return upper | lower << 16 | tints << 32 | (Marks) 1 << 63;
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
	const unsigned changed = update_group(a, b, 8, s), inside = (1 << columns) - 1;
	for (int i = 0; i < rows; i++)
	COUNTS(i, rows, whole(old))
		memcpy(old + i * stride, b + 8 * i, 4 * columns);
	return changed & (1u << 24 | inside << 16 | (rows == 2 ? inside * 0x101 : inside));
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

/* Update the group at column x of these rows, and store its marks. Returns the same as update_group(). */
INLINE unsigned
update_at(const uint32_t *now, uint32_t *old, int w, int x, int rows, const Slack *slack, uint8_t *marks, uint8_t *tints)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && x >= 0 && x < w && x % 8 == 0 && rows >= 1 && rows <= 2 && SLACK(slack))
	needs(object(now, 4 * rows * w) && object(old, 4 * rows * w) && MARKED_ROWS(marks, w, rows) && MARKED_ROWS(tints, w, 1))
	writes(whole(old), whole(marks), whole(tints))
)
{
	const unsigned changed = rows == 2 && x + 8 <= w ? update_group(now + x, old + x, w, slack)
		: update_rest(now + x, old + x, w, w - x < 8 ? w - x : 8, rows, slack);
	marks[x >> 3] = changed;
	if (rows == 2)
		marks[2 * MARK_WORDS(w) + (x >> 3)] = changed >> 8;
	tints[x >> 3] = changed >> 16;
	return changed;
}

/* Update the columns from `start` to `end` of two rows, or of the last one. `marks` and `tints` have only zeros
 * before. Returns zero if nothing changes, and else a number with the last bits of update_group(). */
static unsigned
update_rows(const uint32_t *now, uint32_t *old, const uint16_t *differs, int w, int rows, int start, int end, const Slack *slack, uint16_t *marks, uint16_t *tints)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && start >= 0 && start % 8 == 0 && start <= w && end >= 0 && end <= w && rows >= 1 && rows <= 2 && SLACK(slack))
	needs(object(now, 4 * rows * w) && object(old, 4 * rows * w) && (missing(differs) || MARKED_ROWS(differs, w, rows)))
	needs(MARKED_ROWS(marks, w, rows) && MARKED_ROWS(tints, w, 1))
	writes(whole(old), whole(marks), whole(tints))
)
{
	const int words = MARK_WORDS(w);
	const vec most = most_green(slack);
	unsigned any = 0;
	for (int word = start >> 4; 16 * word < end; word++)
	LOOP(writes(word, any, whole(old), whole(marks), whole(tints)) keeps(word >= 0 && word <= words) lessens(words - word))
	{
		const int x = 16 * word;
		const unsigned given = differs ? differs[word] | differs[(rows - 1) * words + word] : 0xffff;
		if (!given) {
			word = last_unmarked(differs, w, rows, word);
			continue;
		}
		if (given & 255 && given >> 8 && rows == 2 && x >= start && x + 16 <= end) {
			const Marks two = update_two(now + x, old + x, w, most);
			if (two) {
				marks[word] = two;
				marks[words + word] = two >> 16;
				tints[word] = two >> 32;
				any |= two >> 32 & 0xffff ? 0x10001 : 1;
				continue;
			}
		}
		for (int i = larger(x, start); i < x + 16 && i < end; i += 8)
		LOOP(writes(i, any, whole(old), whole(marks), whole(tints)) keeps(i >= x && i % 8 == 0 && i <= x + 16) lessens(x + 16 - i))
			if (given >> (i & 8) & 255)
				any |= update_at(now, old, w, i, rows, slack, (uint8_t *) marks, (uint8_t *) tints);
	}
	return any;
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
	uint16_t tints[MARK_WORDS(MOST_SAMPLES)], above[MARK_WORDS(MOST_SAMPLES)];
	memset(tints, 0, 2 * words);
	memset(above, 0, 2 * words);
	if (first)
		memset(marks + line_start(first - 1, h, words), 0, 2 * words);
	const Slack slack = slack_of(step, 4);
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
		const unsigned any = update_rows((const uint32_t *) canvas + row, (uint32_t *) screen + row, differs ? differs + word : NULL, w, rows, start, end, &slack, marks + word, tints);
		if (any) {
			if (top == h)
				top = y ? y - 1 : 0;
			bottom = between(0, y + 3, h);
		}
		unlike |= any;
		const unsigned tinted = any >> 16 & 255;
		if (tinted | reached)
			spread_tints(marks, w, h, y, tints, above);
		reached = tinted;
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

/* From two rows of w pixels. Proof: z3 */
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
	LOOP(
		writes(x, whole(dst), whole(marks))
		keeps(x >= entered(x) && x % 4 == 0 && x <= end && ROW_MARKED(dst, marks, end))
		lessens(end - x)
	)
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

/* The next four pixels */
INLINE vec
average_four(const int16_t *sums, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, const AreaConstants *k)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, 8 * w + 64) && all <= 1 << 25 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && 4 * (uint32_t) pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, 4 * pairs, table, all) && object(k, sizeof(*k)))
	writes(pointer(*at))
	gives(points(*at, before(*at) + 4 * pairs))
)
{
	const vec v0 = canvas_column(sums, w, table, all, at, pairs, k), v1 = canvas_column(sums, w, table, all, at, pairs, k);
	const vec v2 = canvas_column(sums, w, table, all, at, pairs, k), v3 = canvas_column(sums, w, table, all, at, pairs, k);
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
	grid |= !areas_fit(h, out_h);
	const Areas x = areas_axis(w, out_w, grid, COLUMNS_MOST), y = areas_axis(h, out_h, grid, ROWS_MOST);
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
update_row(const Shrink *s, const uint32_t *pixels, int y, const uint16_t *marks, Words words, uint32_t *row, uint16_t *changed)
PROMISE(
	needs(SHRINK_TABLES(s) && object(changed, 2 * MARK_WORDS(s->out_w)))
	needs(SHRINK_SOURCE(s, pixels))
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

/* The same for the marks of some rows below it, which are `source` words apart */
static void
update_below(const Shrink *s, const uint32_t *pixels, int y, const uint16_t *marks, int source, int count, Words words, uint32_t *row, uint16_t *changed)
PROMISE(
	needs(SHRINK_TABLES(s) && object(changed, 2 * MARK_WORDS(s->out_w)))
	needs(SHRINK_SOURCE(s, pixels))
	needs(y >= 0 && y < s->out_h && object(row, 4 * s->out_w))
	needs(source == MARK_WORDS(s->w) && count >= 1 && count <= MOST_SAMPLES)
	needs(words.start >= 0 && words.start <= words.end && words.end <= source)
	needs(PRODUCT(count - 1, source) <= 1 << 23 && object(marks, 2 * (PRODUCT(count - 1, source) + words.end)))
	needs(lane < 0 || lane >= s->out_w || row[lane] == last_pixel)
	writes(bytes(row, 4 * s->out_w), bytes(changed, 2 * MARK_WORDS(s->out_w)), word; IF_ANY(s->sums))
	gives(ROW_MARKED(row, changed, s->out_w))
)
{
	uint16_t line[MARK_WORDS(MOST_SAMPLES)];
	join_marks(marks, source, count, words, line);
	update_row(s, pixels, y, line, words, row, changed);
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
		update_below(s, pixels, y, marks + from, source, count, words, out + line_start(y, out_h, out_w), changed);
	}
	inside(rows.end, out_h - rows.end, out_h, stride);
	return marked_rect(s->marks, stride, (Rect) { 0, rows.start, out_w, rows.end - rows.start });
}

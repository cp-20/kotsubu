/* shrink.c: updates of a part against complete ones, and both against exact
 * averages */
#include "../marks.h"
#include "../shrink.h"
#include "weights.h"

static Error error;

/* The smallest rectangle with all differences */
static Rect
difference(const uint32_t *a, const uint32_t *b, int w, int h)
{
	Rect r = { 0 };
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++)
			if (a[y * w + x] != b[y * w + x])
				r = rect_join(r, (Rect) { x, y, 1, 1 });
	return r;
}

static int
same_rect(Rect a, Rect b)
{
	return rect_empty(a) ? rect_empty(b) : a.x == b.x && a.y == b.y && a.w == b.w && a.h == b.h;
}

/* The marks of the pixels that differ. Some others may be marked, too. */
static void
mark(uint16_t *marks, const uint32_t *a, const uint32_t *b, int w, int h)
{
	const int more = some(3);
	memset(marks, 0, 2 * MARK_WORDS(w) * h);
	for (int i = 0; i < w * h; i++)
		if (a[i] != b[i] || (more == 1 && !some(50)) || (more == 2 && some(3)))
			marks[i / w * MARK_WORDS(w) + (i % w >> 4)] |= 1 << (i % w & 15);
}

/* Whether these are the marks of all pixels that differ, in these rows */
static int
marks_right(const uint16_t *marks, const uint32_t *a, const uint32_t *b, int w, Rect rows)
{
	for (int y = rows.y; y < rows.y + rows.h; y++)
		for (int x = 0; x < 16 * MARK_WORDS(w); x++)
			if ((marks[y * MARK_WORDS(w) + (x >> 4)] >> (x & 15) & 1) != (x < w && a[y * w + x] != b[y * w + x]))
				return 0;
	return 1;
}

/* The code's coefficients for the brightness and the two colors. 8192 is one. */
static const int video[3][3] = { { 802, 4130, 2104 }, { 3598, -2384, -1214 }, { -585, -3013, 3598 } };

static int
middle(int a, int b)
{
	return (a + b + 1) / 2;
}

/* The mean of the 2 × 2 pixels around x,y. The last column and row go on. */
static void
mean_at(const uint32_t *a, int w, int h, int x, int y, int mean[4])
{
	const int left = smaller(x & ~1, w - 1), right = smaller(x | 1, w - 1), top = (y & ~1) * w, bottom = smaller(y | 1, h - 1) * w;
	for (int c = 0; c < 4; c++)
		mean[c] = middle(middle(a[top + left] >> 8 * c & 255, a[bottom + left] >> 8 * c & 255), middle(a[top + right] >> 8 * c & 255, a[bottom + right] >> 8 * c & 255));
}

/* How far from each other colors in 2 × 2 pixels can be, as a part of the step */
enum { UNEVEN = 2 };

/* A small step has finer levels of colors. */
static int
level_of(int step)
{
	return step <= 10 ? 4 : step <= 40 ? 8 : 16;
}

/* The tint of a color: how far blue and red are from green, plus half a level, and half of the alpha */
static void
tint_of(const int color[4], int level, int out[3])
{
	out[0] = smaller(255, middle(color[0], 255 - color[1]) + level / 2);
	out[1] = smaller(255, middle(color[2], 255 - color[1]) + level / 2);
	out[2] = middle(color[3], 255);
}

/* That of these 2 × 2 pixels */
static void
tint_at(const uint32_t *a, int w, int h, int x, int y, int level, int out[3])
{
	int mean[4];
	mean_at(a, w, h, x, y, mean);
	tint_of(mean, level, out);
}

/* Where pixel i of these 2 × 2 is */
static int
part_at(int w, int h, int x, int y, int i)
{
	return smaller((y & ~1) + i / 2, h - 1) * w + smaller((x & ~1) + i % 2, w - 1);
}

/* Does one of 2 × 2 pixels change? */
static int
group_changes(const uint32_t *old, const uint32_t *now, int w, int h, int x, int y)
{
	int differs = 0;
	for (int i = 0; i < 4; i++) {
		const int at = part_at(w, h, x, y, i);
		differs |= old[at] != now[at];
	}
	return differs;
}

/* Is the tint of one of them so far from that of their mean that a frame with losses shows a wrong one there? */
static int
group_uneven(const uint32_t *a, int w, int h, int x, int y, int step)
{
	int mean[3], one[3];
	tint_at(a, w, h, x, y, level_of(step), mean);
	for (int i = 0; i < 4; i++) {
		const uint32_t p = a[part_at(w, h, x, y, i)];
		tint_of((int[]) { p & 255, p >> 8 & 255, p >> 16 & 255, p >> 24 }, level_of(step), one);
		if (abs(one[0] - mean[0]) > step / UNEVEN || abs(one[1] - mean[1]) > step / UNEVEN)
			return 1;
	}
	return 0;
}

/* Does a decoder mix another color into the pixels around these 2 × 2? A small step has finer levels, and no more than a quarter of a level never
 * counts. If one of the pixels isn't opaque, any change does. */
static int
other_tint(const uint32_t *old, const uint32_t *now, int w, int h, int x, int y, int step)
{
	const int level = level_of(step);
	int a[3], b[3], clear = 0;
	tint_at(old, w, h, x, y, level, a);
	tint_at(now, w, h, x, y, level, b);
	for (int i = 0; i < 4; i++)
		clear |= now[part_at(w, h, x, y, i)] >> 24 != 255;
	for (int i = 0; i < 2; i++)
		if (a[i] / level != b[i] / level && abs(a[i] - b[i]) > level / 4)
			return 1;
	return a[2] != b[2] || (clear && group_changes(old, now, w, h, x, y));
}

/* The marks for a new screen: pixels that differ. With a mark in `mixed`, also those of a group of 2 × 2 that changes and
 * had different colors, and those of the eight groups around one whose color changes visibly. Returns the rectangle around them. */
static Rect
mark_seen(uint16_t *marks, const uint32_t *old, const uint32_t *now, const uint16_t *mixed, int w, int h, int step)
{
	Rect r = { 0 };
	memset(marks, 0, 2 * MARK_WORDS(w) * h);
	for (int i = 0; i < 9 * w * h; i++) {
		const int x = i / 9 % w, y = i / 9 / w, column = (x & ~1) + 2 * (i % 3 - 1), row = (y & ~1) + 2 * (i % 9 / 3 - 1);
		if (column < 0 || column >= w || row < 0 || row >= h)
			continue;
		const int word = y * MARK_WORDS(w) + (x >> 4), mixes = !mixed || mixed[word] >> (x & 15) & 1;
		if (old[y * w + x] == now[y * w + x] && !(mixes && ((group_changes(old, now, w, h, x, y) && group_uneven(old, w, h, x, y, step)) || other_tint(old, now, w, h, column, row, step))))
			continue;
		marks[word] |= 1 << (x & 15);
		r = rect_join(r, (Rect) { x, y, 1, 1 });
	}
	return r;
}

/* Does `marked` say the same for the rows of this update and those next to them? */
static int
same_marks(const uint16_t *marked, const uint16_t *want, int w, int h, Rect r)
{
	const int words = MARK_WORDS(w), top = r.y < 2 ? 0 : (r.y & ~1) - 2, bottom = smaller(h, ((r.y + r.h + 1) & ~1) + 2);
	return !memcmp(marked + top * words, want + top * words, 2 * words * (bottom - top));
}

/* Do 8 × 2 pixels look the same in both pictures? The numbers are those of slack_of() in slack.h. There is
 * one more limit for the green of the means of 2 × 2 pixels, and for its sum. Four pixels of a row and two above each other
 * have the same limit for their brightness as all 16. Behind the last column and row, these go on. */
static int
looks(const uint32_t *a, const uint32_t *b, int w, int h, int x, int y, int step)
{
	const int one = 8192;
	int sums[3] = { 0 }, pairs[3][4] = { 0 }, fours[4] = { 0 }, columns[8] = { 0 }, green = 0;
	for (int i = 0; i < 4; i++) {
		int p[4], q[4];
		mean_at(a, w, h, x + 2 * i, y, p);
		mean_at(b, w, h, x + 2 * i, y, q);
		if (abs(p[1] - q[1]) > step / 3 / 3 + 1)
			return 0;
		green += p[1] - q[1];
	}
	if (abs(green) > step / 3 / 3 + 1)
		return 0;
	for (int i = 0; i < 16; i++) {
		const int at = smaller(y + i / 8, h - 1) * w + smaller(x + i % 8, w - 1);
		const uint32_t p = a[at] >> 24 ? a[at] : 0, q = b[at] >> 24 ? b[at] : 0;
		if (p >> 24 != q >> 24)
			return 0;
		for (int k = 0; k < 3; k++) {
			int one_pixel = 0;
			for (int c = 0; c < 3; c++)
				one_pixel += video[k][c] * ((int) (p >> 8 * c & 255) - (int) (q >> 8 * c & 255));
			if (abs(one_pixel) > step / 4 * one)
				return 0;
			sums[k] += one_pixel;
			pairs[k][i % 8 / 2] += one_pixel;
			if (!k)
				fours[i / 4] += one_pixel, columns[i % 8] += one_pixel;
		}
	}
	for (int i = 0; i < 12; i++)
		if (2 * abs(pairs[i / 4][i % 4]) > step * one || abs(i < 4 ? fours[i] : columns[i - 4]) > step / 3 * one)
			return 0;
	return abs(sums[0]) <= step / 3 * one && 2 * abs(sums[1]) <= step * one && 2 * abs(sums[2]) <= step * one;
}

static int
same_block(const uint32_t *a, const uint32_t *b, int w, int h, int x, int y)
{
	const size_t bytes = 4 * smaller(8, w - x);
	return !memcmp(a + y * w + x, b + y * w + x, bytes) && (y + 1 == h || !memcmp(a + (y + 1) * w + x, b + (y + 1) * w + x, bytes));
}

/* A block has its old pixels exactly if nobody sees the difference, and otherwise the new ones. */
static void
check_left_out(const char *name, const uint32_t *old, const uint32_t *now, const uint32_t *exact, int w, int h, int step)
{
	for (int y = 0; y < h; y += 2)
		for (int x = 0; x < w; x += 8)
			if (!same_block(now, looks(old, exact, w, h, x, y, step) ? old : exact, w, h, x, y))
				fail("%s: wrong pixels in the block at %d,%d (step %d)", name, x, y, step);
}

/* Is a pixel not opaque in a block that isn't as before? */
static int
changes_to_clear(const uint32_t *now, const uint32_t *old, int w, int h)
{
	for (int i = 0; i < w * h; i++)
		if (now[i] >> 24 != 255 && !same_block(now, old, w, h, i % w & ~7, i / w & ~1))
			return 1;
	return 0;
}

/* Four colors of the same brightness for each 2 × 2 pixels, which change places from frame to frame. So their mean stays
 * the same. */
static uint32_t
exchanged_color(int x, int y, int frame)
{
	const uint32_t seed = ((y >> 1) * 1021 + (x >> 1)) * 4 + (((x & 1) + 2 * (y & 1) + frame) & 3);
	const uint32_t bits = (seed * 2654435761u ^ seed * 40503u << 9) >> 8, red = bits >> 8 & 255, blue = bits & 255;
	return red << 16 | (200 * 4130 - 2104 * red - 802 * blue) / 4130 << 8 | blue;
}

/* Colors only count where there is something. */
static void
compare(const char *name, const uint32_t *canvas, const uint32_t *src, int w, int h, int out_w, int out_h)
{
	double *const across = malloc((size_t) w * out_w * sizeof(double)), *const down = malloc((size_t) h * out_h * sizeof(double));
	double *const in = malloc((size_t) w * h * 4 * sizeof(double));
	for (int i = 0; i < out_w; i++)
		area_weights(across + i * w, w, out_w, 0, i);
	for (int i = 0; i < out_h; i++)
		area_weights(down + i * h, h, out_h, 1, i);
	for (int i = 0; i < 4 * w * h; i++)
		in[i] = src[i / 4] >> 8 * (i % 4) & 255;
	double *const want = weigh(in, w, h, 4, across, out_w, down, out_h);
	/* If only some rows count, their weights are exact. */
	double *const rounding = h > AREA_ROWS * out_h ? calloc((size_t) out_w * out_h * 4, sizeof(double))
		: slack(in, w, h, 4, across, out_w, down, out_h, 0);
	for (int i = 0; i < out_w * out_h; i++) {
		const double *const e = want + 4 * i, *const r = rounding + 4 * i;
		if (!(canvas[i] >> 24) != !canvas[i])
			fail("%s: a color without alpha", name);
		for (int c = 0; c < 4 && e[3] >= 0.5; c++) {
			/* An alpha of a half can become 0, and then there is no color. Channel 3 says whether that is right. */
			if (c < 3 && !(canvas[i] >> 24))
				continue;
			const double value = canvas[i] >> 8 * c & 255, d = c < 3 ? value * e[3] / 255 - e[c] : value - e[3];
			const double most = c < 3 ? 0.52 * e[3] / 255 + r[c] + 2 * r[3] : 0.52 + r[3];
			if (add_error(&error, d) > most)
				fail("%s: channel %d is %.0f at %d,%d, not %.2f (up to %.2f)", name, c, value, i % out_w, i / out_w,
					c < 3 ? e[c] * 255 / e[3] : e[3], most);
		}
	}
	free(across);
	free(down);
	free(in);
	free(want);
	free(rounding);
}

/* A canvas of indices has to give the same as one with their colors. */
static void
check_indices(const char *name, int w, int h, int out_w, int out_h)
{
	const size_t size = (size_t) out_w * out_h * 4, pixels = (size_t) w * h, words = MARK_WORDS(out_w) * (size_t) out_h;
	/* Vectors read some more bytes. */
	uint8_t *const indices = calloc(pixels + 32, 1);
	uint32_t *const src = calloc(pixels + 8, 4), *const last = malloc(4 * pixels), *const canvas = calloc(1, size), *const other = calloc(1, size);
	uint16_t *const marks = malloc(2 * MARK_WORDS(w) * h), *const noted = malloc(2 * words);
	uint32_t colors[256];
	Shrink *const s = shrink_new(w, h, out_w, out_h);
	for (int i = 0; i < 256; i++)
		colors[i] = 0xff000000 | some(1 << 24);
	for (size_t i = 0; i < pixels; i++)
		src[i] = colors[0];
	for (int frame = 0; frame < 6; frame++) {
		Rect r = { 0, 0, w, h };
		if (frame) {
			r.x = some(w);
			r.y = some(h);
			r.w = 1 + some(w - r.x);
			r.h = 1 + some(h - r.y);
		}
		memcpy(last, src, 4 * pixels);
		const int few = some(3), flat = some(3), color = some(256);
		for (int y = r.y; y < r.y + r.h; y++)
			for (int x = r.x; x < r.x + r.w; x++) {
				if (few && some(200))
					continue;
				indices[y * w + x] = flat && (flat == 1 || some(40)) ? color : (int) some(256);
				src[y * w + x] = colors[indices[y * w + x]];
			}
		mark(marks, src, last, w, h);
		if (!frame)
			memset(marks, 0xff, 2 * MARK_WORDS(w) * h);
		const Rect changed = shrink_update(s, (const uint8_t *) src, NULL, r, marks, (uint8_t *) canvas);
		memcpy(noted, s->marks, 2 * words);
		if (!same_rect(changed, shrink_update(s, indices, colors, r, marks, (uint8_t *) other)))
			fail("%s: indices change another part", name);
		if (memcmp(canvas, other, size))
			fail("%s: indices give other pixels", name);
		const size_t from = MARK_WORDS(out_w) * (size_t) changed.y, count = MARK_WORDS(out_w) * (size_t) changed.h;
		if (memcmp(noted + from, s->marks + from, 2 * count))
			fail("%s: indices give other marks", name);
	}
	shrink_free(s);
	free(indices);
	free(src);
	free(last);
	free(canvas);
	free(other);
	free(marks);
	free(noted);
}

static void
check(int w, int h, int out_w, int out_h)
{
	char name[200];
	snprintf(name, sizeof(name), "%dx%d to %dx%d", w, h, out_w, out_h);
	check_indices(name, w, h, out_w, out_h);
	const size_t size = (size_t) out_w * out_h * 4, pixels = (size_t) w * h;
	/* Kernels read up to 16 bytes behind the source. */
	uint32_t *const src = calloc(pixels + 4, 4), *const copy = calloc(pixels, 4), *const copied = malloc(4 * pixels);
	uint32_t *const canvas = calloc(1, size), *const before = malloc(size), *const whole = malloc(size);
	uint32_t *const last = malloc(4 * pixels);
	uint16_t *const marks = malloc(2 * MARK_WORDS(w) * h), *const all = malloc(2 * MARK_WORDS(w) * h), *const noted = malloc(2 * MARK_WORDS(w) * h), *const mixed = malloc(2 * MARK_WORDS(w) * h), *const want = malloc(2 * MARK_WORDS(w) * h);
	uint16_t *const changes = malloc(2 * MARK_WORDS(w) * h);
	/* What the screen of an animation shows if it leaves small changes out */
	uint32_t *const kept = calloc(pixels, 4), *const hidden = malloc(4 * pixels), *const shown = malloc(4 * pixels);
	/* In some of them, every other pixel is faint, so its color can't stand for that of the next one. */
	const uint32_t faint = (uint32_t[]) { 255, 255, 1, 16, 128, 254 }[some(6)] << 24, swaps = !some(3), exchanges = !some(4);
	const int noise = some(3) ? 0 : 1 + some(12), step = 4 + some(some(2) ? 30 : 423);
	memset(all, 0xff, 2 * MARK_WORDS(w) * h);
	Shrink *const s = shrink_new(w, h, out_w, out_h);
	/* The limits for memory in Rules.lean rely on this. */
	if (s->column_pairs > w / out_w + 2 || s->row_pairs > h / out_h + 2)
		fail("%s: %d pairs of columns and %d of rows", name, s->column_pairs, s->row_pairs);
	for (int frame = 0; frame < 6; frame++) {
		Rect r = { 0, 0, w, h };
		if (frame) {
			r.x = some(w);
			r.y = some(h);
			r.w = 1 + some(w - r.x);
			r.h = 1 + some(h - r.y);
		}
		memcpy(last, src, 4 * pixels);
		const int few = some(3);
		const int smooth = some(2), stripes = some(4), holes = some(4);
		for (int y = r.y; y < r.y + r.h; y++)
			for (int x = r.x; x < r.x + r.w; x++) {
				/* Red and green have the same brightness. */
				const uint32_t color = exchanges ? exchanged_color(x, y, frame) : swaps ? (x + frame) & 1 ? 0xff0000 : 0x008200 : noise ? 0x646464 + some(noise) * 0x10101 + some(3) : smooth ? (3 * x & 255) | (2 * y & 255) << 8 | ((x + y) & 255) << 16
					: stripes ? y / stripes % 2 ? 0xffffff : 0 : some(1 << 24);
				if (few && some(200))
					continue;
				src[y * w + x] = holes && (int) some(4) < holes ? 0 : color | 0xff000000;
			}
		mark(marks, src, last, w, h);
		mark(changes, src, last, w, h);
		int clear;
		memcpy(before, canvas, size);
		const Rect changed = shrink_update(s, (const uint8_t *) src, NULL, r, marks, (uint8_t *) canvas);
		if (!same_rect(changed, difference(canvas, before, out_w, out_h)))
			fail("%s: wrong rectangle for the changes", name);
		if (!marks_right(s->marks, canvas, before, out_w, changed))
			fail("%s: wrong marks for the changes", name);
		memset(whole, 0, size);
		shrink_update(s, (const uint8_t *) src, NULL, (Rect) { 0, 0, w, h }, all, (uint8_t *) whole);
		if (memcmp(canvas, whole, size))
			fail("%s: the update of %d,%d %dx%d differs from a complete one", name, r.x, r.y, r.w, r.h);
		compare(name, canvas, src, w, h, out_w, out_h);

		memcpy(copied, copy, 4 * pixels);
		/* Colors that nobody sees don't matter. */
		for (size_t i = 0; i < pixels; i++)
			hidden[i] = src[i] ? src[i] : (uint32_t) some(some(4) ? 1 : 1 << 24);
		const Rect other = copy_update((const uint8_t *) hidden, w, r, (uint8_t *) copy);
		if (memcmp(copy, src, 4 * pixels) || !same_rect(other, difference(copy, copied, w, h)))
			fail("%s: wrong copy", name);
		memset(noted, 0xff, 2 * MARK_WORDS(w) * h);
		/* Nothing, everything, or any pixels may show a frame with losses. */
		const int mixes = some(4);
		for (int i = 0; i < MARK_WORDS(w) * h; i++)
			mixed[i] = mixes == 1 ? 0 : mixes == 2 ? 0xffff : some(1 << 16);
		const Rect marked = mark_update((const uint8_t *) src, some(2) ? changes : NULL, mixes ? mixed : NULL, w, h, r, 0, (uint8_t *) copied, noted, &clear);
		if (memcmp(copied, src, 4 * pixels) || !same_rect(marked, mark_seen(want, last, src, mixes ? mixed : NULL, w, h, 0)) || !same_marks(noted, want, w, h, r))
			fail("%s: wrong marks for a copy", name);
		memcpy(copied, last, 4 * pixels);
		memset(noted, 0xff, 2 * MARK_WORDS(w) * h);
		mark_changes((const uint8_t *) src, w, h, r, (uint8_t *) copied, noted);
		if (memcmp(copied, src, 4 * pixels) || !marks_right(noted, src, last, w, r))
			fail("%s: wrong marks for what differs", name);

		memcpy(last, kept, 4 * pixels);
		for (size_t i = 0; i < pixels; i++)
			shown[i] = src[i] && i % w & 1 ? (src[i] & 0xffffff) | faint : src[i];
		const Rect seen = mark_update((const uint8_t *) shown, some(2) ? changes : NULL, mixes ? mixed : NULL, w, h, r, step, (uint8_t *) kept, noted, &clear);
		if (clear != changes_to_clear(kept, last, w, h))
			fail("%s: %s of the new pixels are transparent", name, clear ? "none" : "some");
		check_left_out(name, last, kept, shown, w, h, step);
		if (!same_rect(seen, mark_seen(want, last, kept, mixes ? mixed : NULL, w, h, step)) || !same_marks(noted, want, w, h, r))
			fail("%s: wrong marks without small changes", name);
	}
	shrink_free(s);
	free(src);
	free(copy);
	free(copied);
	free(last);
	free(marks);
	free(all);
	free(noted);
	free(mixed);
	free(want);
	free(changes);
	free(kept);
	free(hidden);
	free(shown);
	free(canvas);
	free(before);
	free(whole);
}

/* How much contrast can a flat screen miss for as long as a pattern stays? Some pixels get these levels of red, green and blue more
 * than the gray screen, and the others as much less, in stripes of so many columns or rows, or in squares. */
enum { COLUMNS_OF, ROWS_OF, SQUARES_OF };
static int
stays_hidden(int kind, int size, int shift, const int by[3], int step)
{
	enum { W = 32, H = 4 };
	uint32_t now[W * H], screen[W * H];
	uint16_t marks[MARK_WORDS(W) * H];
	for (int i = 0; i < W * H; i++) {
		const int column = (i % W + shift) / size, row = (i / W + shift) / size, sign = (kind == COLUMNS_OF ? column : kind == ROWS_OF ? row : column + row) & 1 ? -1 : 1;
		now[i] = 0xff000000 | (128 + sign * by[0]) << 16 | (128 + sign * by[1]) << 8 | (128 + sign * by[2]);
		screen[i] = 0xff808080;
	}
	int clear;
	return rect_empty(mark_update((const uint8_t *) now, NULL, NULL, W, H, (Rect) { 0, 0, W, H }, step, (uint8_t *) screen, marks, &clear));
}

static void
hidden_contrast(int quality, int step)
{
	static const struct { int kind, size; } patterns[] = { { COLUMNS_OF, 1 }, { COLUMNS_OF, 2 }, { COLUMNS_OF, 4 }, { COLUMNS_OF, 8 }, { ROWS_OF, 1 }, { ROWS_OF, 2 }, { SQUARES_OF, 1 }, { SQUARES_OF, 2 } };
	static const char *const names[] = { "columns", "rows", "squares" };
	for (size_t i = 0; i < sizeof(patterns) / sizeof(*patterns); i++) {
		const int kind = patterns[i].kind, size = patterns[i].size;
		int gray = 0, most[3] = { 0 };
		for (int shift = 0; shift < size; shift++)
			for (int red = 0; red <= step; red++)
				for (int green = -step; green <= step; green++)
					for (int blue = -step; blue <= step; blue++) {
						const int by[3] = { red, green, blue };
						if (!stays_hidden(kind, size, shift, by, step))
							continue;
						for (int c = 0; c < 3; c++)
							if (abs(by[c]) > most[c])
								most[c] = abs(by[c]);
						if (red == green && green == blue && red > gray)
							gray = red;
					}
		printf("quality %d, %s of %d: a contrast of up to %d levels of gray, or %d, %d, %d of red, green and blue stays hidden\n", quality, names[kind], size, 2 * gray, 2 * most[0], 2 * most[1], 2 * most[2]);
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	hidden_contrast(80, 25);
	hidden_contrast(90, 14);
	for (int i = 0; i < n; i++) {
		int w = 1 + some(some(4) ? 100 : 300), h = 1 + some(100), out_w = 1 + some(w), out_h = 1 + some(h);
		const int kind = some(5);
		if (!kind) {
			/* Halves have a kernel of their own. */
			w = 2 * out_w;
			h = 2 * out_h;
		}
		else if (kind < 3)
			out_h = usual_height(w, h, out_w);
		else if (!some(6)) {
			/* The weights of so many pixels aren't exact. */
			w = 500 + some(1500);
			h = 1 + some(12);
			out_w = 1 + some(w);
			out_h = 1 + some(h);
		}
		else if (!some(6)) {
			/* Many rows for each new one */
			w = 1 + some(12);
			h = 1 + some(3000);
			out_w = 1 + some(w);
			out_h = smaller(1 + some(40), h);
		}
		check(w, h, out_w, out_h);
	}
	/* Nearly all are the nearest number. */
	if (root_mean_square(&error) > 0.29)
		fail("too many small errors");
	printf("shrink: %d animations, errors up to %.2f (%.3f on average)\n", n, error.most, root_mean_square(&error));
	return finish();
}

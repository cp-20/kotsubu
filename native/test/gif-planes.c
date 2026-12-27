/* gif-planes.c: updates of a part against complete ones, and both against
 * exact averages. Rows count as much as the table says for them. */
#include "../areas.h"
#include "../gif-planes.h"
#include "../gif-reader.h"
#include "../marks.h"
#include "weights.h"

enum { PALETTE = 256 };

/* Each picture counts once, with the mean of its squares. A flat one has the same error everywhere, so a few large ones
 * of them could outweigh all others. */
static Error light, tint;

typedef struct {
	int w, h, out_w, out_h;
	double *across, *down;     /* the weights of each new column and row */
} Sizes;

/* Brightness and colors of video, in their usual range */
static void
exact_color(uint32_t bgra, double out[3])
{
	const double r = bgra >> 16 & 255, g = bgra >> 8 & 255, b = bgra & 255, y = 0.299 * r + 0.587 * g + 0.114 * b;
	out[0] = 16 + y * 219 / 255;
	out[1] = 128 + (b - y) / 1.772 * 224 / 255;
	out[2] = 128 + (r - y) / 1.402 * 224 / 255;
}

/* The mean of 2 × 2 new pixels. The last ones are repeated. */
static double
mean(const double *p, const Sizes *s, int x, int y, int c)
{
	double sum = 0;
	for (int i = 0; i < 4; i++)
		sum += p[(smaller(2 * y + i / 2, s->out_h - 1) * s->out_w + smaller(2 * x + i % 2, s->out_w - 1)) * 3 + c];
	return sum / 4;
}

static void
add_picture(Error *all, const Error *one)
{
	all->squares += one->squares / one->count;
	all->count++;
	if (one->most > all->most)
		all->most = one->most;
}

static void
compare(const char *name, Vp8Planes v, const uint8_t *canvas, const uint32_t *colors, const Sizes *s)
{
	double *const in = malloc((size_t) s->w * s->h * 3 * sizeof(double));
	for (int i = 0; i < s->w * s->h; i++)
		exact_color(colors[canvas[i]], in + 3 * i);
	double *const want = weigh(in, s->w, s->h, 3, s->across, s->out_w, s->down, s->out_h);
	Error one = { 0 }, two = { 0 };
	for (int y = 0; y < s->out_h; y++)
		for (int x = 0; x < s->out_w; x++) {
			const int i = 3 * (y * s->out_w + x), value = v.y[y * v.stride + x];
			if (add_error(&one, value - want[i]) > 0.6)
				fail("%s: the brightness is %d at %d,%d, not %.2f", name, value, x, y, want[i]);
		}
	for (int y = 0; y < (s->out_h + 1) / 2; y++)
		for (int x = 0; x < (s->out_w + 1) / 2; x++)
			for (int c = 1; c < 3; c++) {
				const int value = (c == 1 ? v.u : v.v)[y * v.stride / 2 + x];
				const double e = mean(want, s, x, y, c);
				/* 1/2 for the last step, 1/8 for the numbers of the palette, 1/64 against
				 * different results of flat areas, and the weights of rows */
				if (add_error(&two, value - e) > 0.72)
					fail("%s: color %d is %d at %d,%d, not %.2f", name, c, value, x, y, e);
			}
	add_picture(&light, &one);
	add_picture(&tint, &two);
	free(in);
	free(want);
}

/* A copy of the planes, with each value of U and V for all of its pixels */
static uint32_t *
pixels_of(Vp8Planes v, int w, int h)
{
	uint32_t *const out = malloc(4 * (size_t) w * h);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int c = y / 2 * v.stride / 2 + x / 2;
			out[y * w + x] = v.y[y * v.stride + x] | v.u[c] << 8 | v.v[c] << 16;
		}
	return out;
}

/* Both rows of a pair go into the same 4 x 4 square. At each pixel, a
 * decoder mixes the four colors around it, repeating the outermost ones. */
static int
changed_at(const uint32_t *before, const uint32_t *now, int w, int h, int x, int y)
{
	const int i = y * w + x, j = smaller(y ^ 1, h - 1) * w + x;
	if (before[i] != now[i] || before[j] != now[j])
		return 1;
	const int next = x & 1 ? smaller(x + 1, w - 1) : x ? x - 1 : 0;
	const int row = y & 1 ? smaller(y + 1, h - 1) : y ? y - 1 : 0;
	const int around[] = { y * w + next, row * w + x, row * w + next };
	for (int k = 0; k < 3; k++)
		for (int c = 8; c <= 16; c += 8)
			if (((before[around[k]] >> c & 255) + 8) / 16 != ((now[around[k]] >> c & 255) + 8) / 16)
				return 1;
	return 0;
}

static void
check_changes(const char *name, Rect r, const uint16_t *marks, const uint32_t *before, const uint32_t *now, int w, int h)
{
	Rect want = { 0 };
	const int words = MARK_WORDS(w);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < 16 * words; x++) {
			const int differs = x < w && changed_at(before, now, w, h, x, y);
			if (differs)
				want = rect_join(want, (Rect) { x, y, 1, 1 });
			if (y >= r.y && y < r.y + r.h && (marks[y * words + (x >> 4)] >> (x & 15) & 1) != differs)
				fail("%s: a wrong mark at %d,%d", name, x, y);
		}
	if (rect_empty(want) ? !rect_empty(r) : memcmp(&want, &r, sizeof(r)))
		fail("%s: wrong rectangle for the changes", name);
}

/* Do 8 × 2 pixels look the same in both pictures? The numbers are those of slackOf() in Results.lean. */
static int
looks(const uint32_t *a, const uint32_t *b, int w, int h, int x, int y, int step)
{
	int sums[3] = { 0 }, pairs[4] = { 0 }, columns = 0;
	for (int i = 0; i < 16; i++) {
		const int at = smaller(y + i / 8, h - 1) * w + smaller(x + i % 8, w - 1), d = (int) (a[at] & 255) - (int) (b[at] & 255);
		sums[0] += d;
		pairs[i / 2 % 4] += d;
		if (4 * abs(d) > step)
			return 0;
	}
	for (int i = 0; i < 4; i++)
		if (2 * abs(pairs[i]) > step)
			return 0;
	for (int i = x; i < x + 8 && i < w; i += 2, columns++)
		for (int c = 1; c < 3; c++) {
			const int at = y * w + i, d = (int) (a[at] >> 8 * c & 255) - (int) (b[at] >> 8 * c & 255);
			sums[c] += d;
			if (8 * abs(d) > step)
				return 0;
		}
	return 3 * abs(sums[0]) <= step && 32 * abs(sums[1]) <= columns * step && 32 * abs(sums[2]) <= columns * step;
}

static int
same_block(const uint32_t *a, const uint32_t *b, int w, int h, int x, int y)
{
	const size_t bytes = 4 * smaller(8, w - x);
	return !memcmp(a + y * w + x, b + y * w + x, bytes) && (y + 1 == h || !memcmp(a + (y + 1) * w + x, b + (y + 1) * w + x, bytes));
}

/* A block has its old values if nobody sees the difference, and otherwise the exact ones. */
static void
check_left_out(const char *name, const uint32_t *old, const uint32_t *now, const uint32_t *exact, int w, int h, int step)
{
	for (int y = 0; y < h; y += 2)
		for (int x = 0; x < w; x += 8) {
			const int fresh = same_block(now, exact, w, h, x, y);
			if (!fresh && !same_block(now, old, w, h, x, y))
				fail("%s: the block at %d,%d is neither old nor new", name, x, y);
			if (!fresh && !looks(now, exact, w, h, x, y, step))
				fail("%s: the block at %d,%d stays, but it looks different (step %d)", name, x, y, step);
			if (fresh && !same_block(old, exact, w, h, x, y) && looks(old, exact, w, h, x, y, step))
				fail("%s: the block at %d,%d changes, but nobody sees it (step %d)", name, x, y, step);
		}
}

/* Areas with one color have the same values everywhere. */
static void
check_flat(const char *name, Vp8Planes v, int w, int h)
{
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++)
			if (v.y[y * v.stride + x] != v.y[0] || v.u[y / 2 * v.stride / 2 + x / 2] != v.u[0] || v.v[y / 2 * v.stride / 2 + x / 2] != v.v[0]) {
				fail("%s: a flat picture isn't flat at %d,%d", name, x, y);
				return;
			}
}

/* A picture whose pixels have random numbers, large areas, or slow changes, or
 * the opposite color below each new row. That is the worst case for weights of
 * rows, which are rounded in the same way for all of a new row. */
static unsigned
some_number(int kind, int x, int y, int row, unsigned count)
{
	if (kind == 4)
		/* Blue and yellow. A few columns make means of all kinds. */
		return count < 8 ? row % count : x % 5 == 0 ? x % count : row & 1 ? 1 : 6;
	const int i = kind == 0 ? some(count) : kind == 1 ? (x / 9 + y / 7) * 5 : kind == 2 ? x + 2 * y : y;
	return i % count;
}

static Rect
some_rect(int w, int h)
{
	const int x = some(w), y = some(h);
	return (Rect) { x, y, 1 + some(w - x), 1 + some(h - y) };
}

static void
check(const Sizes *s, int grid)
{
	char name[200];
	const int w = s->w, h = s->h, out_w = s->out_w, out_h = s->out_h, words = MARK_WORDS(w);
	snprintf(name, sizeof(name), "%dx%d to %dx%d%s", w, h, out_w, out_h, grid ? ", grid" : "");
	uint8_t *const canvas = calloc(w * h + 16, 1);
	uint32_t *const pixels = malloc(4 * (size_t) w * h + 32);
	uint16_t *const marks = malloc(2 * words * h), *const all = malloc(2 * words * h);
	memset(all, 0xff, 2 * words * h);
	uint32_t colors[PALETTE], palette[PALETTE];
	/* Similar colors, whose changes can be too small to see */
	const int noise = some(3) ? 0 : 1 + some(30), step = 4 + some(some(2) ? 30 : 281);
	for (int i = 0; i < PALETTE; i++) {
		colors[i] = 0xff000000 | (i < 8 ? (i & 1) * 255 | (i >> 1 & 1) * 0xff00 | (i >> 2) * 0xff0000 : some(1 << 24));
		if (noise)
			colors[i] = 0xff000000 | (100 + some(noise)) | (120 + some(noise)) << 8 | (140 + some(noise)) << 16;
		palette[i] = video_color(colors[i]);
	}
	/* These weights of rows are the worst ones to round, see some_sizes(). */
	const int worst = h == 507 && out_h == 8;
	const unsigned count = worst || some(2) ? PALETTE : 1 + some(12);
	Planes *const p = planes_new(w, h, out_w, out_h, grid), *const less = planes_new(w, h, out_w, out_h, grid);
	planes_slack(less, step);
	for (int frame = 0; frame < 5; frame++) {
		const Rect r = frame ? some_rect(w, h) : (Rect) { 0, 0, w, h };
		const int few = worst ? 0 : some(3), more = some(3), kind = worst ? 4 : some(5), flat = some(count), one = !worst && !some(4);
		memset(marks, 0, 2 * words * h);
		for (int y = r.y; y < r.y + r.h; y++)
			for (int x = r.x; x < r.x + r.w; x++) {
				uint8_t *const at = &canvas[y * w + x];
				const unsigned n = !frame || (few && some(100)) ? *at : one ? (unsigned) flat : some_number(kind, x, y, y * out_h / h, count);
				if (n != *at || !frame || (more == 1 && !some(50)))
					marks[y * words + (x >> 4)] |= 1 << (x & 15);
				*at = !frame ? (unsigned) flat : n;
			}
		uint32_t *const before = pixels_of(planes_view(p), out_w, out_h);
		for (int i = 0; i < w * h; i++)
			pixels[i] = palette[canvas[i]];
		const int indices = some(2);
		const Rect changed = planes_update(p, indices ? canvas : (const uint8_t *) pixels, indices ? palette : NULL, r, marks);
		const Vp8Planes v = planes_view(p);
		uint32_t *const now = pixels_of(v, out_w, out_h);
		check_changes(name, changed, planes_marks(p), before, now, out_w, out_h);
		if (!frame)
			check_flat(name, v, out_w, out_h);
		Planes *const other = planes_new(w, h, out_w, out_h, grid);
		planes_update(other, canvas, palette, (Rect) { 0, 0, w, h }, all);
		uint32_t *const whole = pixels_of(planes_view(other), out_w, out_h);
		if (memcmp(now, whole, 4 * (size_t) out_w * out_h))
			fail("%s: the update of %d,%d %dx%d differs from a complete one", name, r.x, r.y, r.w, r.h);
		planes_free(other);
		uint32_t *const old = pixels_of(planes_view(less), out_w, out_h);
		const Rect seen = planes_update(less, indices ? canvas : (const uint8_t *) pixels, indices ? palette : NULL, r, marks);
		uint32_t *const left = pixels_of(planes_view(less), out_w, out_h);
		check_changes(name, seen, planes_marks(less), old, left, out_w, out_h);
		check_left_out(name, old, left, whole, out_w, out_h, step);
		free(old);
		free(left);
		compare(name, v, canvas, colors, s);
		free(before);
		free(now);
		free(whole);
	}
	planes_free(p);
	planes_free(less);
	free(canvas);
	free(marks);
	free(all);
	free(pixels);
}

static Sizes
some_sizes(void)
{
	Sizes s = { .w = 1 + some(100), .h = 1 + some(100) };
	const int kind = some(9);
	if (kind == 1) {
		/* Many columns or rows for each new one */
		s.w = 1 + some(12);
		s.h = 1 + some(3000);
	}
	else if (kind == 2) {
		s.w = 500 + some(1500);
		s.h = 1 + some(12);
	}
	else if (kind == 8) {
		s.w = 1 + some(300);
		s.h = some(2) ? 640 + some(3000) : 507;
	}
	s.out_w = 1 + some(s.w);
	s.out_h = kind == 1 ? smaller(1 + some(40), s.h) : 1 + some(s.h);
	if (kind == 3) {
		s.w = 2 * s.out_w;
		s.h = 2 * s.out_h;
	}
	else if (kind == 4) {
		s.out_w = s.w;
		s.out_h = s.h;
	}
	else if (kind == 8)
		s.out_h = s.h / 64 + 1 + (s.h == 507 ? 0 : some(s.h / 64));
	else if (kind > 4)
		s.out_h = usual_height(s.w, s.h, s.out_w);
	return s;
}

/* The weights of rows are whole numbers. */
static void
row_weights(const Sizes *s, int points)
{
	const Areas a = areas_axis(s->h, s->out_h, points, 254);
	for (int k = 0; k < s->out_h; k++) {
		double *const w = s->down + k * s->h;
		int sum = 0;
		for (int j = 0; j < s->h; j++)
			sum += w[j] = areas_weight(&a, k, j, sum);
		for (int j = 0; j < s->h; j++)
			w[j] /= sum;
	}
}

/* Do the terms of these columns have the weights of areas.h? All reductions to 4/9 or more have the
 * shared ones, which take less time. */
static void
check_terms(int w, int out_w, int grid)
{
	Planes *const p = planes_new(w, 1, out_w, 1, grid);
	const Areas a = areas_axis(w, out_w, grid, 1 << 14);
	const int shared = p->by_four, pixels = shared ? 4 : 2, lanes = 8 / pixels, terms = shared ? 2 : p->terms;
	int *const found = calloc(w + 8, sizeof(int));
	if (4 * w <= 9 * out_w && !shared)
		fail("%d to %d columns%s: the terms aren't shared", w, out_w, grid ? ", grid" : "");
	for (int i = 0; i < PLANES_BLOCK * p->blocks; i++) {
		const Window span = p->spans[i / PLANES_BLOCK];
		const int at = smaller(i, out_w - 1);
		memset(found, 0, (w + 8) * sizeof(int));
		for (int k = 0; k < terms * lanes; k++) {
			const Term *const term = &p->units[i / pixels * terms + k / lanes];
			const int lane = i % pixels * lanes + k % lanes, x = term->at + term->pick[2 * lane] / 2;
			if (!term->weight[lane])
				continue;
			if (term->pick[2 * lane] % 2 || term->pick[2 * lane + 1] != term->pick[2 * lane] + 1 || x < span.start || x >= span.end)
				fail("%d to %d columns: a wrong sample for column %d", w, out_w, i);
			else
				found[x] += term->weight[lane];
		}
		for (int x = 0, sum = 0; x < w + 8; x++) {
			const int want = x < w ? areas_weight(&a, at, x, sum) : 0;
			sum += want;
			if (found[x] != want)
				fail("%d to %d columns%s: column %d takes %d of column %d, not %d", w, out_w, grid ? ", grid" : "", i, found[x], x, want);
		}
	}
	free(found);
	planes_free(p);
}

/* An animation with these sizes */
static void
check_sizes(Sizes s, int grid)
{
	s.across = malloc((size_t) s.w * s.out_w * sizeof(double));
	s.down = malloc((size_t) s.h * s.out_h * sizeof(double));
	/* An average of very many rows is replaced. */
	const int points = grid || s.h > 64 * s.out_h;
	for (int k = 0; k < s.out_w; k++)
		area_weights(s.across + k * s.w, s.w, s.out_w, points, k);
	row_weights(&s, points);
	check(&s, points);
	free(s.across);
	free(s.down);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	for (int out_w = 1; out_w <= 40; out_w++)
		for (int w = out_w + 1; w <= 3 * out_w + 1; w++)
			for (int grid = 0; grid < 2; grid++)
				check_terms(w, out_w, grid);
	for (int i = 0; i < n; i++) {
		const int out_w = 1 + some(700);
		check_terms(out_w + 1 + some(some(2) ? 5 * out_w / 4 : 3 * out_w), out_w, some(2));
	}
	for (int i = 0; i < n; i++) {
		const Sizes s = some_sizes();
		check_sizes(s, some(2));
	}
	/* Exactly half the width, with and without a complete last block, and with one alone */
	check_sizes((Sizes) { .w = 720, .h = 405, .out_w = 360, .out_h = 203 }, 0);
	check_sizes((Sizes) { .w = 750, .h = 422, .out_w = 375, .out_h = 211 }, 1);
	check_sizes((Sizes) { .w = 16, .h = 9, .out_w = 8, .out_h = 5 }, 0);
	/* A few animations can be unusual, or have the same error everywhere. In 300 of them, that doesn't change the mean much. */
	if (n >= 300 && (root_mean_square(&light) > 0.34 || root_mean_square(&tint) > 0.3))
		fail("too many small errors");
	printf("gif-planes: %d animations, errors up to %.2f (%.3f on average) and %.2f (%.3f)\n", n,
		light.most, root_mean_square(&light), tint.most, root_mean_square(&tint));
	return finish();
}

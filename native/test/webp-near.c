/* The simpler colors of nearly lossless WebP files, against what docs and webp-near.h promise: which pixels may
 * change, how far, and to what. */
static long looks;
#define LOOK() looks++
#include "../webp-near.c"
#include "check.h"

/* A color with more pixels than STAYS never changes. Others may move by FARTHEST levels, or by CALM if a pixel isn't at an edge.
 * With quality "auto", it's WIDEST levels if at most COLORS are left. At edges, alpha may move as well, by up to ALPHA levels and only between
 * both ends, and then the color, too. */
enum { STAYS = 256, ALPHA = 8, MOST_CHANGES = 500, WIDE_CHANGES = 3500, FARTHEST = 6, WIDEST = 16, COLORS = 256, CALM = 2, STEEP = 16, MOST = 8192, MOST_LOOKS = 4, SIDE = 160 };

static long stopped;               /* pictures that would take too long */
static long squares[3];            /* that stay as they are, because of their mean, only of their changes, or only as the picture ends there */
static long alphas;                /* pixels that get another one */
static long planes[3];             /* for files with losses: whose alpha moves, whose alpha doesn't although it could, and which of these are soft shadows */
static long few_alphas;            /* pictures where these would be too few */
static double most_looks;          /* at colors, for each pixel */
static long rarely;                /* that would change, but not enough */
static long whole;                 /* the same because of all changes together, which have a limit for the picture */
static long widely[3];             /* pictures whose colors move far, those with too many colors for that, and squares where only those that move a bit still do */

/* The quality of "auto" is only known when a color moves. */
static int later;
void
settle_quality(Settings *config, const Image *img)
{
	(void) img;
	if (config->look != 1)
		return;
	config->look = LOOK_DONE;
	config->quality = later;
}

static int
simplify(uint32_t *pixels, int w, int h, int quality, int wide, int alpha, uint32_t least, uint32_t *copy)
{
	const Image img = { .frame = (uint8_t *) pixels, .width = w, .height = h };
	const int wait = wide && some(2);
	Settings config = { .quality = wait ? 1 + some(100) : quality, .look = !wide ? 0 : wait ? 1 : LOOK_DONE };
	later = quality;
	return simplify_colors(&img, &config, alpha, least, copy);
}

typedef struct { uint32_t from, to; int i; } Pixel;
typedef struct { uint32_t color; int count, calm; } Kept;

static int
by_color(const void *a, const void *b)
{
	const Pixel *const p = a, *const q = b;
	return p->from != q->from ? p->from < q->from ? -1 : 1 : (p->i > q->i) - (p->i < q->i);
}

static int
by_number(const void *a, const void *b)
{
	const uint32_t p = *(const uint32_t *) a, q = *(const uint32_t *) b;
	return (p > q) - (p < q);
}

static int
channel(uint32_t c, int k)
{
	return c >> 8 * k & 255;
}

static uint32_t
mix(uint32_t a, uint32_t b, int part)
{
	uint32_t c = 0;
	for (int k = 0; k < 4; k++)
		c |= (uint32_t) ((channel(a, k) * part + channel(b, k) * (255 - part) + 127) / 255) << 8 * k;
	return c;
}

/* How far two colors are, in front of black or white, in 1/255 levels */
static int
distance(uint32_t a, uint32_t b)
{
	const int alpha = 255 * (channel(a, 3) - channel(b, 3));
	int most = abs(alpha);
	for (int k = 0; k < 3; k++) {
		const int black = channel(a, k) * channel(a, 3) - channel(b, k) * channel(b, 3);
		most = abs(black) > most ? abs(black) : most;
		most = abs(black - alpha) > most ? abs(black - alpha) : most;
	}
	return most;
}

/* May a color become this one? */
static int
may_become(uint32_t from, uint32_t to, int calm, int farthest, int alpha)
{
	const int a = from >> 24, b = to >> 24, far = 255 * (calm ? CALM : a == b || farthest < ALPHA ? farthest : ALPHA);
	return (a == b || (alpha && !calm && a && b && a < 255 && b < 255)) && distance(from, to) <= far;
}

static int
at_edge(const uint32_t *p, int w, int h, int i)
{
	const int x = i % w, y = i / w, beside[4] = { x ? i - 1 : i, x + 1 < w ? i + 1 : i, y ? i - w : i, y + 1 < h ? i + w : i };
	for (int n = 0; n < 4; n++)
		for (int k = 0; k < 4; k++)
			if (abs(channel(p[i], k) - channel(p[beside[n]], k)) >= STEEP)
				return 1;
	return 0;
}

/* Areas with smooth edges, gradients, noise of few levels, and holes. Or small rectangles of similar colors. */
static void draw_ends(uint32_t *p, int w, int h);
static void draw_many(uint32_t *p, int w, int h, int way);

static void
draw(uint32_t *p, int w, int h, int way)
{
	if (way == 12) {
		draw_ends(p, w, h);
		return;
	}
	if (way > 12) {
		draw_many(p, w, h, way);
		return;
	}
	uint32_t areas[6];
	for (int i = 0; i < 6; i++)
		areas[i] = some(1 << 24) | (way & 1 ? (uint32_t) (some(3) ? 255 : some(256)) << 24 : 0xff000000);
	const double a = some(100) / 50. - 1, b = some(100) / 50. - 1, wide = 1 + some(30);
	for (int i = 0; i < w * h; i++) {
		const double at = (a * (i % w) + b * (i / w)) / wide + 6000, part = at - floor(at);
		const int one = (int) at % 6, soft = part < .2 ? (int) (part * 5 * 255) : 255;
		p[i] = way & 2 && one == 2 ? mix(areas[one], areas[(one + 1) % 6], (int) (part * 255)) : mix(areas[one], areas[(one + 5) % 6], soft);
		if (way & 4 && !some(4))
			p[i] ^= some(8) << 8 * some(3);
		if (way == 8)
			p[i] = some(1 << 24) | 0xff000000;
	}
	/* As many pixels as a color may have to move, or one more: in a smooth area, or between black lines */
	for (int i = 0, n = STAYS + some(2); way >= 10 && i < w * h; i++)
		p[i] = way == 11 && i % w % 2 ? 0xff000000 : 0xff305070 + (way == 11 ? i / w * ((w + 1) / 2) + i % w / 2 < n : i < n);
	for (int n = way == 9 ? 60 : 0; n; n--) {
		const int x = some(w), y = some(h), right = smaller(w, x + 1 + some(16)), below = smaller(h, y + 1 + some(6));
		const uint32_t color = (areas[some(6)] & 0xfff8f8f8) + (some(8) | some(8) << 8 | some(8) << 16);
		for (int k = y; k < below; k++)
			for (int j = x; j < right; j++)
				p[k * w + j] = color;
	}
}

/* Pictures that would take long: many colors that are near each other and only differ in their opacity (13), or almost not at all (14), and
 * many whose first place is the same (15). Or faint ones, where all colors look almost like the most frequent one (16). */
static void
draw_many(uint32_t *p, int w, int h, int way)
{
	const int levels = 8 + some(57), contrast = 1 + some(16), kinds = 1000 + some(7500), rare = some(2), alpha = 1 + some(60), away = 4 + some(30);
	uint32_t back = 1;               /* times 2654435761 is 1 */
	for (int i = 0; i < 5; i++)
		back *= 2 - 2654435761u * back;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int k = rare ? some(levels) : (x / 8 + 15 * (y / 8)) % levels;
			p[y * w + x] = way == 16 ? (uint32_t) alpha << 24 | (x % 8 ? (200 + away + some(3)) << 16 | (200 + away + some(3)) << 8 | (200 + away + some(3)) : 200 * 0x10101) : way == 15 ? ((uint32_t) (123 << 18) | some(kinds)) * back : way == 14 ? 0xff000000 | (100 + some(16)) << 16 | (100 + some(20)) << 8 | (100 + some(26))
				: (uint32_t) (1 + some(255)) << 24 | (k >> 4 & 3) * contrast << 16 | (k >> 2 & 3) * contrast << 8 | (k & 3) * contrast;
		}
}

/* One color, and near ones between dark lines in the last columns and rows, where squares have fewer than 64 pixels.
 * Most of them, or all, differ in the same direction. */
static void
draw_ends(uint32_t *p, int w, int h)
{
	const int base = 40 + some(170), near = some(2) ? 6 : 1 + some(6), way = some(2) ? 1 : -1, right = w - 1 - (w - 1) % 8, below = h - 1 - (h - 1) % 8, all = some(3), first = some(2);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int end = x >= right || y >= below, line = x >= right ? w - 1 - x : h - 1 - y, by = all || some(8) ? way * near : 0, c = base + by;
			p[y * w + x] = !end ? 0xff000000 | base * 0x10101 : (line + first) % 2 ? 0xff000000 : 0xff000000 | (some(4) && !all ? c * 0x10101 : c * 0x10001 | (base + by / 2) << 8);
		}
}

/* What the definition of a lossy result (Loss.lean) says, for the brightness and both colors of what one sees: rule 1 about the mean of a
 * square, rule 2 about its detail, and rule 3 about the whole picture. All of them are a bit stricter here: errors behind the end of the picture are 0,
 * and what the rounding of JPEG files loses doesn't count. This doesn't use any number of webp-near.c. The picture is in front of a color
 * whose channels are 0 or 255: the three bits of ground. */
static void
check_definition(const uint32_t *old, const uint32_t *new, int w, int h, int quality, int way, int ground)
{
	static const double parts[3][3] = { { .114, .587, .299 }, { .5, -.331264, -.168736 }, { -.081312, -.418688, .5 } };
	const double allowance = fmax(1.5, 1 + (100 - quality) / 10.);
	double all[3] = { 0 }, seen = 0;
	for (int top = 0; top < h; top += 8)
		for (int left = 0; left < w; left += 8) {
			double sum[3] = { 0 }, power[3] = { 0 };
			int n = 0;
			for (int y = top; y < smaller(h, top + 8); y++)
				for (int x = left; x < smaller(w, left + 8); x++, n++) {
					const uint32_t a = old[y * w + x], b = new[y * w + x];
					const double alpha = channel(a, 3) / 255., now = channel(b, 3) / 255.;
					seen += alpha * alpha;
					for (int k = 0; k < 3; k++) {
						double error = 0;
						for (int c = 0; c < 3; c++)
							error += parts[k][c] * (now * channel(b, c) - alpha * channel(a, c) - (now - alpha) * (ground >> c & 1 ? 255 : 0));
						sum[k] += error;
						power[k] += error * error;
					}
				}
			const double side = 8 + (1.75 * allowance - 1) * sqrt(n);
			for (int k = 0; k < 3; k++) {
				all[k] += power[k];
				if (fabs(sum[k]) > 64 * allowance)
					fail("%d x %d, Q%d, way %d: the mean of the square at %d, %d", w, h, quality, way, left, top);
				if (power[k] > side * side)
					fail("%d x %d, Q%d, way %d: the detail of the square at %d, %d with %d pixels: %.0f of %.0f", w, h, quality, way, left, top, n, power[k], side * side);
			}
		}
	for (int k = 0; k < 3; k++)
		if (all[k] > allowance * allowance * seen)
			fail("%d x %d, Q%d, way %d: all changes together", w, h, quality, way);
}

/* The change of a square of 8 x 8 pixels: the largest sum of all channels, in front of black or white, in 1/255 levels */
static int
drift(const Pixel *all, int w, int h, int left, int top)
{
	int black[4] = { 0 }, most = 0;
	for (int y = top; y < smaller(h, top + 8); y++)
		for (int x = left; x < smaller(w, left + 8); x++) {
			const uint32_t a = all[y * w + x].from, b = all[y * w + x].to;
			for (int k = 0; k < 4; k++)
				black[k] += (k < 3 ? channel(b, k) : 255) * channel(b, 3) - (k < 3 ? channel(a, k) : 255) * channel(a, 3);
		}
	for (int k = 0; k < 4; k++) {
		most = abs(black[k]) > most ? abs(black[k]) : most;
		most = abs(black[k] - black[3]) > most ? abs(black[k] - black[3]) : most;
	}
	return most;
}

/* The sum of the squares of all changes in a square: for each pixel, that of its brightness or one of its two colors, whichever is the
 * largest, as one sees it in front of that of the eight grounds where it's the most, in 1/255 and rounded up */
static int
changes(const Pixel *all, int w, int h, int left, int top)
{
	int sum = 0;
	for (int y = top; y < smaller(h, top + 8); y++)
		for (int x = left; x < smaller(w, left + 8); x++) {
			const uint32_t a = all[y * w + x].from, b = all[y * w + x].to;
			double most = 0;
			for (int ground = 0; ground < 8; ground++) {
				long far[3];           /* blue, green, red */
				for (int k = 0; k < 3; k++)
					far[k] = channel(b, k) * channel(b, 3) - channel(a, k) * channel(a, 3) - (ground >> k & 1 ? 255 * (channel(b, 3) - channel(a, 3)) : 0);
				const long light = 114 * far[0] + 587 * far[1] + 299 * far[2];
				most = fmax(most, fmax(labs(light) / 255e3, fmax(labs(1000 * far[0] - light) / 451860., labs(1000 * far[2] - light) / 357510.)));
			}
			sum += (int) ceil(255 * most * most);
		}
	return sum;
}

/* The new color of each one, from the same steps as in simplify_colors(). If they are too many for a palette, *wide becomes 0. If too few get another
 * alpha, or it would take too long, *alpha does. */
static int
new_colors(Pixel *would, const uint32_t *old, int w, int h, int *wide, int *alpha)
{
	Shades *const s = calloc(1, sizeof(Shades));
	int few = 1;
	s->wide = *wide;
	s->alpha = *alpha;
	s->steps = STEPS * w * h;
	for (int y = 0; few && y < h; y++)
		few = count_row(s, old, w * h, y * w, y ? w : 0, y + 1 < h ? w : 0, w);
	const int all = few && (merge_shades(s) || s->steps > 0);
	int stay = 0;
	for (int i = 1; i <= s->count; i++)
		stay += s->shades[i].to == s->shades[i].color;
	int other = 0;
	for (int i = 1; i <= s->count; i++)
		other += s->shades[i].to >> 24 != s->shades[i].color >> 24 ? s->shades[i].count : 0;
	if (few && *alpha && (!all || 1024 * other < w * h || !other)) {
		few_alphas += all && other;
		free(s);
		*alpha = 0;
		return new_colors(would, old, w, h, wide, alpha);
	}
	if (few && *wide && (!all || stay > COLORS)) {
		free(s);
		*wide = 0;
		widely[1]++;
		return new_colors(would, old, w, h, wide, alpha);
	}
	stopped += s->steps <= 0;
	few = few || s->steps < 0 ? 1 : 0;
	for (int i = 0; i < w * h; i++)
		would[i] = (Pixel) { old[i], all ? s->shades[s->places[place_of(s, old[i])]].to : old[i], i };
	free(s);
	return all ? 1 : few ? -1 : 0;
}

/* The most changes in a square with n pixels, or in the whole picture for each one that is opaque. The room for other errors in a square is .52 for each pixel. */
static double
most_changes(int n, int quality, int wide)
{
	const double allowance = fmax(1.5, 1 + (100 - quality) / 10.);
	return n ? fmin(wide ? WIDE_CHANGES : MOST_CHANGES, pow(8 + (1.75 * allowance - 1.52) * sqrt(n), 2)) : allowance * allowance;
}

/* Nothing changes if too few pixels would move. Otherwise there is a copy from before. */
static void
check_least(const uint32_t *old, const uint32_t *new, const Pixel *would, int w, int h, int quality, int wide, int alpha, int changed)
{
	const int n = w * h;
	uint32_t *const again = malloc(4 * n), *const copy = malloc(4 * n);
	uint32_t moving = 0;
	for (int i = 0; i < n; i++)
		moving += would[i].from != would[i].to;
	for (int more = 0; more < 2; more++) {
		memcpy(again, old, 4 * n);
		memset(copy, 0x55, 4 * n);
		const int few = more && moving, now = simplify(again, w, h, quality, wide, alpha, moving + more, copy);
		if (now != (few ? 0 : changed) || memcmp(again, few ? old : new, 4 * n))
			fail("%d x %d: %u pixels move, and at least %u have to", w, h, moving, moving + more);
		if (now && memcmp(copy, old, 4 * n))
			fail("%d x %d: another copy", w, h);
		rarely += few && changed;
	}
	free(again);
	free(copy);
}

static void
check(int w, int h, int way, int quality, int wide)
{
	const int n = w * h;
	int alpha = !!some(4);
	uint32_t *const old = malloc(4 * n), *const new = malloc(4 * n), *const colors = malloc(4 * n);
	Pixel *const would = malloc(n * sizeof(Pixel)), *const all = malloc(n * sizeof(Pixel)), *const less = malloc(n * sizeof(Pixel));
	Kept *const kept = malloc(n * sizeof(Kept));
	int stay = 0, kinds = 0;
	draw(old, w, h, way);
	memcpy(new, old, 4 * n);
	memcpy(colors, old, 4 * n);
	looks = 0;
	const int changed = simplify(new, w, h, quality, wide, alpha, 0, NULL);
	/* Twice the looks at places, and those at near colors */
	most_looks = fmax(most_looks, looks / (double) n);
	if (looks > (1 + wide + alpha) * (MOST_LOOKS * (long) n + 2 * MOST))
		fail("%d x %d, way %d: %.1f looks for each pixel", w, h, way, looks / (double) n);
	const int few = new_colors(would, old, w, h, &wide, &alpha), farthest = wide ? WIDEST : FARTHEST;
	for (int i = 0; i < n; i++)
		less[i] = (Pixel) { would[i].from, distance(would[i].from, would[i].to) > 255 * FARTHEST ? would[i].from : would[i].to, i };
	for (int ground = 0; ground < 8; ground++)
		check_definition(old, new, w, h, quality, way, ground);
	for (int i = 0; i < n; i++)
		alphas += old[i] >> 24 != new[i] >> 24;
	check_least(old, new, would, w, h, quality, wide, alpha, changed);
	double seen = 0;
	for (int i = 0; i < n; i++)
		seen += channel(old[i], 3) * channel(old[i], 3);
	double left = most_changes(0, quality, wide) * seen / 255;
	if (fabs(left - round(left)) < 1e-7)
		goto done; /* it depends on how numbers are rounded */
	/* The new pixels: those colors, except for squares that would change too much */
	for (int y = 0; y < h; y += 8)
		for (int x = 0; x < w; x += 8) {
			const int pixels = smaller(w - x, 8) * smaller(h - y, 8), limit = floor(255 * most_changes(pixels, quality, wide));
			const Pixel *from = would;
			int light, power, large, stays;
			for (;;) {
				light = drift(from, w, h, x, y) > (1 + wide) * 64 * 255;
				power = changes(from, w, h, x, y);
				large = power > limit;
				stays = light || large || power > left;
				if (!stays || !wide || from == less)
					break;
				from = less;
			}
			left -= stays ? 0 : power;
			widely[2] += !stays && from == less && power;
			squares[0] += light;
			squares[1] += large && !light;
			squares[2] += large && !light && power <= 255 * most_changes(64, quality, wide);
			whole += stays && !light && !large;
			for (int j = y; j < smaller(h, y + 8); j++)
				for (int i = x; i < smaller(w, x + 8); i++) {
					const Pixel p = from[j * w + i];
					if (new[j * w + i] != (stays ? p.from : p.to))
						fail("%d x %d, way %d: the pixel at %d, %d", w, h, way, i, j);
				}
		}
	if ((memcmp(old, new, 4 * n) && !changed) || (changed && (changed == ALPHA_MOVED) != alpha))
		fail("%d x %d, way %d: a change without a word, or not only of colors", w, h, way);
	widely[0] += wide && changed;
	/* The new colors */
	memcpy(all, would, n * sizeof(Pixel));
	qsort(all, n, sizeof(Pixel), by_color);
	qsort(colors, n, 4, by_number);
	for (int i = 0; i < n; i++)
		kinds += !i || colors[i] != colors[i - 1];
	if (few >= 0 && few != (kinds <= MOST))
		fail("%d x %d, way %d: %d colors", w, h, way, kinds);
	for (int i = 0, end; i < n; i = end) {
		const uint32_t from = all[i].from, to = all[i].to;
		int calm = 0;
		for (end = i; end < n && all[end].from == from; end++)
			calm |= !at_edge(old, w, h, all[end].i);
		if (from == to) {
			kept[stay++] = (Kept) { from, end - i, calm };
			continue;
		}
		if (end - i > STAYS)
			fail("%d x %d, way %d: %08x with %d pixels of %d colors becomes %08x", w, h, way, from, end - i, kinds, to);
		if (!may_become(from, to, calm, farthest, alpha))
			fail("%d x %d, way %d: %08x becomes %08x, %s", w, h, way, from, to, calm ? "calm" : "at edges");
		if (!bsearch(&to, colors, n, 4, by_number))
			fail("%d x %d, way %d: the new color %08x", w, h, way, to);
	}
	/* A rare color only stays if there is no similar one with more pixels. */
	for (int k = 0; k < 40 && stay && few > 0; k++) {
		const Kept a = kept[some(stay)];
		for (int j = 0; j < stay && a.count <= STAYS; j++)
			if (kept[j].count > a.count && a.color >> 24 && may_become(a.color, kept[j].color, a.calm, farthest, alpha))
				fail("%d x %d, way %d: %08x stays next to %08x", w, h, way, a.color, kept[j].color);
	}
done:
	free(would);
	free(less);
	free(kept);
	free(all);
	free(old);
	free(new);
	free(colors);
}

/* Are most steps between alphas small? The steps are those from the left and from above, in groups of 16 pixels. */
static int
is_gentle(const uint8_t *plane, int w, int h)
{
	int gentle = 0, all = 0;
	for (int y = 1; y < h; y++)
		for (int x = 1; x < 1 + (w - 1) / 16 * 16; x++) {
			const int a = plane[y * w + x], left = abs(a - plane[y * w + x - 1]), up = abs(a - plane[y * w + x - w]), step = left > up ? left : up;
			if (!a || a == 255)
				continue;
			all += step > 0;
			gentle += step > 0 && step <= ALPHA;
		}
	return 2 * gentle > all;
}

/* Only the alpha of a file with losses: it keeps the same limits, and moves only at edges, to one that the picture has. An alpha with more pixels than STAYS
 * stays, and so does the last one of these near each other. Nothing moves in soft shadows. */
static void
check_alpha(int w, int h, int way, int quality, int wide)
{
	const int n = w * h, farthest = wide ? ALPHA : FARTHEST;
	uint32_t *const old = malloc(4 * n), *const new = malloc(4 * n), counts[256] = { 0 };
	uint8_t *const plane = malloc(n);
	Pixel *const moves = malloc(n * sizeof(Pixel));
	draw(old, w, h, way);
	for (int i = 0; i < n; i++)
		counts[plane[i] = old[i] >> 24]++;
	const Settings config = { .quality = quality, .look = wide ? LOOK_DONE : 0 };
	/* The same with other colors where nobody sees them */
	uint8_t *const again = malloc(n);
	for (int i = 0; i < n; i++) {
		again[i] = plane[i];
		new[i] = plane[i] ? old[i] : (uint32_t) some(1 << 24);
	}
	Image other = { .frame = (uint8_t *) new, .width = w, .height = h }, img = { .frame = (uint8_t *) old, .width = w, .height = h };
	(void) simplify_alpha(&other, &config, again);
	const int gentle = is_gentle(plane, w, h), changed = (int) simplify_alpha(&img, &config, plane);
	if (memcmp(again, plane, n))
		fail("%d x %d, way %d: colors that nobody sees change alpha", w, h, way);
	free(again);
	int moved = 0, could = 0;
	for (int i = 0; i < n; i++) {
		const int a = old[i] >> 24, b = plane[i];
		new[i] = (old[i] & 0xffffff) | (uint32_t) b << 24;
		moves[i] = (Pixel) { old[i], new[i], i };
		moved += a != b;
		if (a != b && (!a || !b || a == 255 || b == 255 || abs(a - b) > farthest || !counts[b] || counts[a] > STAYS || !at_edge(old, w, h, i)))
			fail("%d x %d, way %d: alpha %d becomes %d", w, h, way, a, b);
		for (int far = 1; a && a < 255 && counts[a] <= STAYS && far <= farthest; far++)
			could += (a - far > 0 && counts[a - far] > counts[a]) || (a + far < 255 && counts[a + far] > counts[a]);
	}
	if (moved != changed || (moved && (quality == 100 || gentle)))
		fail("%d x %d, way %d: %d pixels have another alpha, and not %d", w, h, way, moved, changed);
	for (int ground = 0; ground < 8; ground++)
		check_definition(old, new, w, h, quality, way, ground);
	for (int y = 0; y < h; y += 8)
		for (int x = 0; x < w; x += 8)
			if (drift(moves, w, h, x, y) > (1 + wide) * 64 * 255 || changes(moves, w, h, x, y) > floor(255 * most_changes(smaller(w - x, 8) * smaller(h - y, 8), quality, wide)))
				fail("%d x %d, way %d: too much changes in the square at %d, %d", w, h, way, x, y);
	planes[0] += moved > 0;
	planes[1] += could && !moved;
	planes[2] += could && gentle;
	free(old);
	free(new);
	free(plane);
	free(moves);
}

/* Faint gray pixels alone between invisible ones, and steep steps next to them. Whether the invisible ones are gray, too, says nothing. */
static void
check_faint(void)
{
	enum { W = 32, H = 32 };
	uint8_t planes[2][W * H];
	for (int way = 0; way < 2; way++) {
		uint32_t pixels[W * H];
		for (int i = 0; i < W * H; i++) {
			const int x = i % W, y = i / W, faint = x % 3 == 1 && y % 3 == 1;
			const uint32_t alpha = x < W / 2 ? (x + y) % 2 ? 60 : 200 : !faint ? 0 : x == 22 ? 6 : 5;
			planes[way][i] = alpha;
			pixels[i] = (alpha || !way ? 0x808080 : 0xff00ff) | alpha << 24;
		}
		Image img = { .frame = (uint8_t *) pixels, .width = W, .height = H };
		const Settings config = { .quality = 80 };
		if (!simplify_alpha(&img, &config, planes[way]))
			fail("Faint pixels keep their alpha if invisible ones are %s", way ? "pink" : "gray");
	}
	if (memcmp(planes[0], planes[1], W * H))
		fail("The colors of invisible pixels change alpha");
}

int
main(int argc, char **argv)
{
	check_faint();
	for (int round = rounds(argc, argv, 3000); round > 0; round--)
		check(1 + some(some(4) ? 24 : SIDE), 1 + some(some(4) ? 24 : SIDE), some(4) ? some(8) : 9, some(3) ? 80 + some(20) : some(100), 0);
	for (int i = 0; i < 20; i++)
		check(40 + i, 20, 10 + i % 2, 90, 0);
	/* The picture may end anywhere within a square: all widths and heights of the last ones */
	for (int i = 0; i < 64 * 16; i++)
		check(25 + i % 8 + 8 * some(16), 17 + i / 8 % 8 + 8 * some(12), 12, some(3) ? 90 + some(10) : 70 + some(20), 0);
	for (int i = 0; i < 60; i++)
		check(100 + some(100), 60 + some(60), 13 + i % 3, 90, 0);
	for (int i = 0; i < 200; i++)
		check(8 + some(60), 1 + some(40), 16, 80 + some(20), 0);
	/* About as many colors as fit, and more */
	for (int h = 50; h <= 54; h++)
		check(SIDE, h, 8, 90, 0);
	/* The qualities of "auto", also where the picture ends within a square */
	for (int i = 0; i < 1500; i++)
		check(1 + some(some(4) ? 40 : SIDE), 1 + some(some(4) ? 40 : SIDE), some(4) ? some(8) : some(3) ? 9 : 12 + some(5), 50 + some(39), 1);
	for (int i = 0; i < 3000; i++)
		check_alpha(1 + some(some(4) ? 40 : SIDE), 1 + some(some(4) ? 40 : SIDE), some(8) ? some(4) * 2 + 1 : 13 + 3 * some(2), some(20) ? 50 + some(50) : 100, some(2));
	/* 288 may not change here, only 227: all pixels of the last column are 6 levels above the next color. */
	uint32_t last[17 * 8];
	for (int i = 0; i < 17 * 8; i++)
		last[i] = 0xff000000 | (i % 17 == 16 ? 126 : i % 17 == 15 ? 0 : 120) * 0x10101;
	simplify(last, 17, 8, 90, 0, 1, 0, NULL);
	for (int i = 16; i < 17 * 8; i += 17)
		if (last[i] != 0xff7e7e7e)
			fail("the last column of 17 x 8 pixels becomes %08x", last[i]);
	/* Faint lines whose colors differ by less than a level, as one sees them, twice below each other: few of the pixels that may change
	 * are needed, so both halves have to become the same. */
	enum { ACROSS = 160, HALF = 48 };
	static uint32_t lines[2 * HALF * ACROSS];
	for (int i = 0; i < HALF * ACROSS; i++) {
		const int x = i % ACROSS, y = i / ACROSS;
		lines[i] = lines[i + HALF * ACROSS] = x % 8 && y % 8 ? 0 : (uint32_t) 36 << 24 | (some(3) ? 0x646464 : (100 + some(7)) << 16 | (100 + some(7)) << 8 | (100 + some(7)));
	}
	simplify(lines, ACROSS, 2 * HALF, 80, 0, 1, 0, NULL);
	int stay = 0;
	for (int i = 0; i < 2 * HALF * ACROSS; i++)
		stay += lines[i] && lines[i] != 0x24646464;
	if (stay)
		fail("%d faint pixels keep their colors", stay);
	if (!alphas || !few_alphas)
		fail("Alpha moves in %ld pixels, and too few would move in %ld pictures", alphas, few_alphas);
	if (!planes[0] || !planes[1] || !planes[2])
		fail("%ld planes of alpha change, %ld stay, and %ld are soft shadows", planes[0], planes[1], planes[2]);
	if (!rarely)
		fail("Each change is large enough");
	if (!stopped)
		fail("No picture takes too long");
	if (!squares[0] || !squares[1] || !squares[2] || !whole)
		fail("%ld, %ld and %ld squares stay as they are, and %ld because of the whole picture", squares[0], squares[1], squares[2], whole);
	if (!widely[0] || !widely[1] || !widely[2])
		fail("%ld pictures with colors that move far, %ld with too many, and %ld squares where only near ones still move", widely[0], widely[1], widely[2]);
	return finish();
}

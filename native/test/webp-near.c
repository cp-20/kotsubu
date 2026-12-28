/* The simpler colors of nearly lossless WebP files, against what docs and webp-near.h promise: which pixels may
 * change, how far, and to what. */
#include "../webp-near.c"
#include "check.h"

/* A color with more pixels than STAYS never changes. Others may move by FARTHEST levels, or by CALM if a pixel isn't at an edge. */
enum { STAYS = 256, MOST_POWER = 500, FARTHEST = 6, CALM = 2, STEEP = 16, MOST = 8192, SIDE = 160 };

static long squares[2];            /* that stay as they are, because of their mean or only of their changes */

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
static void
draw(uint32_t *p, int w, int h, int way)
{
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

/* The sum of the squares of all changes in a square */
static int
changes(const Pixel *all, int w, int h, int left, int top)
{
	int sum = 0;
	for (int y = top; y < smaller(h, top + 8); y++)
		for (int x = left; x < smaller(w, left + 8); x++) {
			const int far = lround(distance(all[y * w + x].from, all[y * w + x].to) / 255.);
			sum += far * far;
		}
	return sum;
}

/* The new color of each one, from the same steps as in simplify_colors() */
static int
new_colors(Pixel *would, const uint32_t *old, int w, int h)
{
	Shades *const s = calloc(1, sizeof(Shades));
	int few = 1;
	for (int y = 0; few && y < h; y++)
		few = count_row(s, old + y * w, old + (y ? y - 1 : y) * w, old + (y + 1 < h ? y + 1 : y) * w, w);
	if (few)
		merge_shades(s);
	for (int i = 0; i < w * h; i++)
		would[i] = (Pixel) { old[i], few ? s->shades[s->places[place_of(s, old[i])] - 1].to : old[i], i };
	free(s);
	return few;
}

static void
check(int w, int h, int way)
{
	const int n = w * h;
	uint32_t *const old = malloc(4 * n), *const new = malloc(4 * n), *const colors = malloc(4 * n);
	Pixel *const would = malloc(n * sizeof(Pixel)), *const all = malloc(n * sizeof(Pixel));
	Kept *const kept = malloc(n * sizeof(Kept));
	int stay = 0, kinds = 0;
	draw(old, w, h, way);
	memcpy(new, old, 4 * n);
	memcpy(colors, old, 4 * n);
	const int changed = simplify_colors(new, w, h), few = new_colors(would, old, w, h);
	/* The new pixels: those colors, except for squares that would change too much */
	for (int y = 0; y < h; y += 8)
		for (int x = 0; x < w; x += 8) {
			const int light = drift(would, w, h, x, y) > 64 * 255, stays = light || changes(would, w, h, x, y) > MOST_POWER;
			squares[0] += light;
			squares[1] += stays && !light;
			for (int j = y; j < smaller(h, y + 8); j++)
				for (int i = x; i < smaller(w, x + 8); i++) {
					const Pixel p = would[j * w + i];
					if (new[j * w + i] != (stays ? p.from : p.to))
						fail("%d x %d, way %d: the pixel at %d, %d", w, h, way, i, j);
				}
		}
	if (memcmp(old, new, 4 * n) && !changed)
		fail("%d x %d, way %d: a change without a word", w, h, way);
	/* The new colors */
	memcpy(all, would, n * sizeof(Pixel));
	qsort(all, n, sizeof(Pixel), by_color);
	qsort(colors, n, 4, by_number);
	for (int i = 0; i < n; i++)
		kinds += !i || colors[i] != colors[i - 1];
	if (few != (kinds <= MOST))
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
		if (from >> 24 != to >> 24 || distance(from, to) > 255 * (calm ? CALM : FARTHEST))
			fail("%d x %d, way %d: %08x becomes %08x, %s", w, h, way, from, to, calm ? "calm" : "at edges");
		if (!bsearch(&to, colors, n, 4, by_number))
			fail("%d x %d, way %d: the new color %08x", w, h, way, to);
	}
	/* A rare color only stays if there is no similar one with more pixels. */
	for (int k = 0; k < 40 && stay && few; k++) {
		const Kept a = kept[some(stay)];
		for (int j = 0; j < stay && a.count <= STAYS; j++)
			if (kept[j].count > a.count && kept[j].color >> 24 == a.color >> 24 && a.color >> 24 && distance(kept[j].color, a.color) <= 255 * (a.calm ? CALM : FARTHEST))
				fail("%d x %d, way %d: %08x stays next to %08x", w, h, way, a.color, kept[j].color);
	}
	free(would);
	free(kept);
	free(all);
	free(old);
	free(new);
	free(colors);
}

int
main(int argc, char **argv)
{
	for (int round = rounds(argc, argv, 3000); round > 0; round--)
		check(1 + some(some(4) ? 24 : SIDE), 1 + some(some(4) ? 24 : SIDE), some(4) ? some(8) : 9);
	for (int i = 0; i < 20; i++)
		check(40 + i, 20, 10 + i % 2);
	/* About as many colors as fit, and more */
	for (int h = 50; h <= 54; h++)
		check(SIDE, h, 8);
	if (!squares[0] || !squares[1])
		fail("%ld and %ld squares stay as they are", squares[0], squares[1]);
	return finish();
}

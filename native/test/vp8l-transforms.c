/* The transforms of lossless WebP pictures against their definition (RFC 9649, 4.1 to 4.3), one pixel after the other.
 * Most of these pictures have large areas without any difference, like screenshots. The code has a short way there. */
#include "check.h"
#include "../vp8l-colors.h"
#include "../vp8l-predict.h"

enum { MOST_W = 300, MOST_H = 48, STRIDE = 4 * MOST_W + ROW_SLACK };

/* How a pixel becomes another one: the same function for each of its four bytes */
#define EACH_BYTE(x, ...) ({ uint32_t all_ = 0; for (int k_ = 0; k_ < 32; k_ += 8) { x; all_ |= ((uint32_t) (__VA_ARGS__) & 255) << k_; } all_; })
#define BYTE(p) ((int) ((p) >> k_ & 255))

static uint32_t
sum(uint32_t a, uint32_t b)
{
	return EACH_BYTE((void) 0, BYTE(a) + BYTE(b));
}

static uint32_t
average(uint32_t a, uint32_t b)
{
	return EACH_BYTE((void) 0, (BYTE(a) + BYTE(b)) / 2);
}

static int
clamped(int v)
{
	return v < 0 ? 0 : v > 255 ? 255 : v;
}

static uint32_t
nearer(uint32_t left, uint32_t above, uint32_t corner)
{
	int to_left = 0, to_above = 0;
	for (int k_ = 0; k_ < 32; k_ += 8) {
		const int p = BYTE(left) + BYTE(above) - BYTE(corner);
		to_left += abs(p - BYTE(left));
		to_above += abs(p - BYTE(above));
	}
	return to_left < to_above ? left : above;
}

static uint32_t
prediction(int mode, uint32_t l, uint32_t t, uint32_t tl, uint32_t tr)
{
	switch (mode) {
	case 1: return l;
	case 2: return t;
	case 3: return tr;
	case 4: return tl;
	case 5: return average(average(l, tr), t);
	case 6: return average(l, tl);
	case 7: return average(l, t);
	case 8: return average(tl, t);
	case 9: return average(t, tr);
	case 10: return average(average(l, tl), average(t, tr));
	case 11: return nearer(l, t, tl);
	case 12: return EACH_BYTE((void) 0, clamped(BYTE(l) + BYTE(t) - BYTE(tl)));
	case 13: return EACH_BYTE(const int a = (BYTE(l) + BYTE(t)) / 2, clamped(a + (a - BYTE(tl)) / 2));
	default: return 0xff000000;
	}
}

/* A number that is often 0, and otherwise anything, or one of the extremes */
static uint32_t
difference(unsigned zeros)
{
	static const uint8_t extremes[] = { 0, 1, 127, 128, 129, 255 };
	if (some(1000) < zeros)
		return 0;
	uint32_t v = 0;
	const int kind = some(3);
	for (int k = 0; k < 32; k += 8)
		v |= (uint32_t) (kind == 0 ? some(256) : kind == 1 ? extremes[some(6)] : some(4) ? 0 : (some(3) - 1u) & 255) << k;
	return v;
}

static uint32_t given[MOST_H][MOST_W], right[MOST_H][MOST_W];
static uint8_t rows[(1 + PREDICTED_ROWS) * STRIDE];

static void
check_predictions(void)
{
	static const uint16_t often[] = { 0, 500, 900, 990, 998, 1000 };
	const int w = 1 + some(some(2) ? 40 : MOST_W), h = 1 + some(MOST_H), shift = 2 + some(6), only = some(3) ? -1 : (int) some(16), nearly = some(2);
	const int across = ((w - 1) >> shift) + 1;
	const unsigned zeros = often[some(6)];
	uint8_t modes[(MOST_H / 4 + 1) * (MOST_W / 4 + 1)];
	for (int i = 0; i < (((h - 1) >> shift) + 1) * across; i++)
		modes[i] = only >= 0 ? only : nearly && some(4) ? 11 : (int) some(16);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			given[y][x] = difference(zeros);
			const uint32_t *const up = y ? right[y - 1] : NULL;
			const uint32_t p = !y ? (x ? right[0][x - 1] : 0xff000000) : !x ? up[0] : prediction(modes[(y >> shift) * across + (x >> shift)],
				right[y][x - 1], up[x], up[x - 1], x + 1 < w ? up[x + 1] : right[y][0]);
			right[y][x] = sum(given[y][x], p);
		}
	memset(rows, some(256), sizeof(rows));
	for (int y = 0; y < h; y += PREDICTED_ROWS) {
		const int count = smaller(PREDICTED_ROWS, h - y);
		for (int i = 0; i < count; i++)
			for (int x = 0; x < w; x++) {
				const uint32_t v = EACH_BYTE((void) 0, -BYTE(given[y + i][x]));
				memcpy(rows + (1 + i) * STRIDE + 4 * x, &v, 4);
			}
		undo_predictions(rows, STRIDE, w, y, count, modes, across, shift);
		for (int i = 0; i < count; i++)
			for (int x = 0; x < w; x++) {
				uint32_t v;
				memcpy(&v, rows + (1 + i) * STRIDE + 4 * x, 4);
				if (~v != right[y + i][x]) {
					fail("prediction %d at %d, %d of %d x %d, tiles %d, zeros %u: %08x, not %08x", modes[((y + i) >> shift) * across + (x >> shift)],
						x, y + i, w, h, 1 << shift, zeros, ~v, right[y + i][x]);
					return;
				}
			}
		memcpy(rows, rows + count * STRIDE, 4 * w);
	}
}

/* What a factor adds, both as signed bytes */
static int
delta(uint32_t factor, uint32_t color)
{
	return ((int8_t) factor * (int8_t) color) >> 5;
}

static void
check_colors(void)
{
	static uint8_t from[MOST_ROWS_TOGETHER * STRIDE], to[MOST_ROWS_TOGETHER * STRIDE];
	const int w = 1 + some(some(2) ? 40 : MOST_W), count = 1 + some(MOST_ROWS_TOGETHER), y = 16 * some(4), shift = 2 + some(6), across = ((w - 1) >> shift) + 1;
	const int lines = ((y + count - 1) >> shift) + 1, crossed = some(2), reorder = some(2), same = some(2);
	const Last last = some(3);
	const unsigned zeros = some(2) ? 990 : some(1001);
	uint32_t *const pixels = malloc(4 * lines * across);
	CrossColor *const tiles = malloc(sizeof(CrossColor) * lines * across);
	for (int i = 0; i < lines * across; i++)
		tiles[i] = cross_color(pixels[i] = difference(200));
	const CrossTiles cross = { tiles, across, shift };
	for (int i = 0; i < count; i++)
		for (int x = 0; x < w; x++) {
			const uint32_t v = difference(zeros), t = pixels[((y + i) >> shift) * across + (x >> shift)];
			memcpy(from + i * STRIDE + 4 * x, &v, 4);
			uint32_t p = reorder ? (v & 0xff000000) | (v >> 8 & 255) << 16 | (v & 255) << 8 | (v >> 16 & 255) : v;
			if (crossed) {
				const uint32_t red = (p >> 16) + delta(t, p >> 8), blue = p + delta(t >> 8, p >> 8) + delta(t >> 16, red);
				p = (p & 0xff00ff00) | (red & 255) << 16 | (blue & 255);
			}
			given[i][x] = last == NEGATE ? EACH_BYTE((void) 0, -BYTE(p)) :
				last == ADD_GREEN ? (p & 0xff00ff00) | (((p >> 16) + (p >> 8)) & 255) << 16 | ((p + (p >> 8)) & 255) : p;
		}
	take_colors(same ? from : to, STRIDE, from, STRIDE, w, y, count, crossed ? &cross : NULL, reorder, last);
	for (int i = 0; i < count; i++)
		for (int x = 0; x < w; x++) {
			uint32_t v;
			memcpy(&v, (same ? from : to) + i * STRIDE + 4 * x, 4);
			if (v != given[i][x]) {
				fail("colors at %d, %d of %d x %d, tiles %d, crossed %d, other order %d, end %d: %08x, not %08x", x, i, w, count, 1 << shift, crossed, reorder, last, v, given[i][x]);
				i = count;
				break;
			}
		}
	free(pixels);
	free(tiles);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 3000);
	for (int i = 0; i < count; i++) {
		check_predictions();
		check_colors();
	}
	printf("vp8l-transforms: %d pictures\n", count);
	return finish();
}

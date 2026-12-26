/* unseen.c, marks.c and alpha-mask.c against plain code: which squares nobody sees, from alpha or from
 * marks, and the mask for them as libwebp reads it. */
#include <webp/decode.h>
#include "../alpha-mask.h"
#include "../marks.h"
#include "../vp8/encoder.h"
#include "check.h"

enum { MOST = 100 };

/* The squares of a picture from its own pixels: those that nobody sees, and those behind its edges */
static Unseen
squares_of(const uint8_t *seen, int w, int h, int column, int row)
{
	Unseen all = 0;
	for (int k = 0; k < 20; k++) {
		const int light = k < 16, x = 16 * column + (light ? k % 4 * 4 : k % 2 * 8), y = 16 * row + (light ? k / 4 * 4 : (k - 16) / 2 * 8);
		const int beyond = light ? 0 : 1, side = light ? 4 : 8;
		int any = 0;
		for (int v = y - beyond; v < y + side + beyond; v++)
			for (int u = x - beyond; u < x + side + beyond; u++)
				any |= x < w && y < h && u >= 0 && v >= 0 && u < w && v < h && seen[v * w + u];
		all |= (Unseen) (!any || x >= w || y >= h) << k;
	}
	return all;
}

/* Whole areas and single pixels, from few to all of them */
static void
fill(uint8_t *seen, int w, int h)
{
	const int kind = some(5), much = 1 + some(60);
	for (int i = 0; i < w * h; i++)
		seen[i] = kind == 0 ? 0 : kind == 1 ? !some(much) : kind == 2 ? 1 : (i % w / 7 * 5 + i / w / 9 * 3 + much) % (2 + much % 7) == 0;
	for (int n = some(4); n; n--) {
		const int x = some(w), y = some(h), side = 1 + some(40), value = some(2);
		for (int v = y; v < y + side && v < h; v++)
			for (int u = x; u < x + side && u < w; u++)
				seen[v * w + u] = value;
	}
}

static void
check_alpha(void)
{
	static uint8_t seen[MOST * MOST];
	const int w = 1 + some(MOST), h = 1 + some(MOST), moving = some(2), columns = (w + 15) / 16;
	fill(seen, w, h);
	uint8_t *const alpha = malloc(w * h);
	for (int i = 0; i < w * h; i++)
		alpha[i] = !seen[i] ? 0 : some(9) ? 255 : 1 + some(255);
	for (int row = 0; 16 * row < h; row++) {
		Unseen *const got = malloc(sizeof(Unseen) * columns);
		const int rows = smaller(16, h - 16 * row), above = row > 0;
		unseen_row(alpha + (16 * row - above) * w, above, rows, 16 * row + 16 < h, w, moving, got);
		for (int column = 0; column < columns; column++) {
			Unseen want = squares_of(seen, w, h, column, row);
			if (!moving && (want & UNSEEN_LIGHT) != UNSEEN_LIGHT)
				want = 0;
			for (int y = 16 * row; y < 16 * row + rows; y++)
				for (int x = 16 * column; x < smaller(w, 16 * column + 16); x++)
					want |= alpha[y * w + x] < 255 ? UNSEEN_CLEAR : 0;
			if (got[column] != want && (want & UNSEEN_LIGHT || (got[column] ^ want) & (UNSEEN_LIGHT | UNSEEN_CLEAR)))
				fail("macroblock %d, %d of %d x %d values, moving %d: %x instead of %x", column, row, w, h, moving, got[column], want);
		}
		free(got);
	}
	free(alpha);
}

/* The alpha of a file with this payload, and any colors of the same size */
static uint8_t *
read_alpha(const Buffer *alpha, int w, int h)
{
	Vp8Tuning t;
	vp8_tuning(&t, 50);
	Vp8 *const v = vp8_new(&t);
	uint8_t *const pixels = calloc(w * h, 4);
	Output colors = { 0 };
	vp8_add(v, pixels, 4 * w, w, h, NULL, 0);
	vp8_flush(v);
	vp8_write(v, 0, &colors);
	size_t size = 0;
	for (const Piece *p = colors.first; p; p = p->next)
		size += p->size;
	const uint32_t first = alpha->size + (alpha->size & 1), second = size + (size & 1), all = 12 + 18 + 8 + first + 8 + second;
	uint8_t *const file = calloc(all, 1), *to = file + 38;
	memcpy(file, "RIFF\0\0\0\0WEBPVP8X\n\0\0\0\x10", 21);
	const uint32_t sizes[5] = { all - 8, w - 1, h - 1, alpha->size, size };
	memcpy(file + 4, &sizes[0], 4);
	memcpy(file + 24, &sizes[1], 3);
	memcpy(file + 27, &sizes[2], 3);
	memcpy(file + 30, "ALPH", 4);
	memcpy(file + 34, &sizes[3], 4);
	memcpy(to, alpha->data, alpha->size);
	to += first;
	memcpy(to, "VP8 ", 4);
	memcpy(to + 4, &sizes[4], 4);
	to += 8;
	for (const Piece *p = colors.first; p; to += p->size, p = p->next)
		memcpy(to, p->data, p->size);
	int got_w, got_h;
	uint8_t *const got = WebPDecodeRGBA(file, all, &got_w, &got_h);
	if (got && (got_w != w || got_h != h))
		fail("other sides");
	output_clear(&colors);
	vp8_free(v);
	free(pixels);
	free(file);
	return got;
}

static void
check_marks(void)
{
	static uint8_t seen[MOST * MOST], whole[MOST * MOST];
	const int w = 1 + some(MOST), h = 1 + some(MOST), stride = MARK_WORDS(w);
	fill(seen, w, h);
	uint16_t *const marks = calloc(stride * h + 1, 2);
	for (int i = 0; i < w * h; i++)
		marks[i / w * stride + i % w / 16] |= seen[i] << i % w % 16;
	const int x = some(w), y = some(h);
	const Rect r = some(3) ? (Rect) { x, y, 1 + some(w - x), 1 + some(h - y) } : (Rect) { 0, 0, w, h };
	const int left = some(r.w), top = some(r.h), reach = 2 * some(3), all_changed = !some(4);
	const Rect changed = some(2) ? r : (Rect) { r.x + left, r.y + top, 1 + some(r.w - left), 1 + some(r.h - top) };
	/* Spread the changes to the pixels which use their colors, then
	 * paint whole squares. Marks outside the changes are from older frames. */
	int hidden = 0;
	memset(whole, 0, r.w * r.h);
	for (int v = changed.y; v < changed.y + changed.h; v++)
		for (int u = changed.x; u < changed.x + changed.w; u++) {
			if (!all_changed && !seen[v * w + u])
				continue;
			for (int b = v - r.y - reach; b <= v - r.y + reach; b++)
				for (int a = u - r.x - reach; a <= u - r.x + reach; a++)
					if (a >= 0 && a < r.w && b >= 0 && b < r.h)
						whole[(b & ~3) * r.w + (a & ~3)] = 1;
		}
	for (int v = 0; v < r.h; v++)
		for (int u = 0; u < r.w; u++) {
			whole[v * r.w + u] = whole[(v & ~3) * r.w + (u & ~3)];
			hidden += !whole[v * r.w + u] && u % 4 == 0 && v % 4 == 0;
		}
	const int columns = MARK_WORDS(r.w), all = columns * MARK_WORDS(r.h);
	Unseen *const got = malloc(sizeof(Unseen) * all);
	const int found = unseen_marks(all_changed ? NULL : marks, w, h, r, changed, reach, got);
	if (found != hidden)
		fail("%d hidden squares instead of %d", found, hidden);
	for (int i = 0; i < all; i++) {
		const Unseen want = squares_of(whole, r.w, r.h, i % columns, i / columns);
		if (got[i] != want && (want & UNSEEN_LIGHT))
			fail("macroblock %d, %d of %d x %d marks: %x instead of %x", i % columns, i / columns, r.w, r.h, got[i], want);
	}
	if (hidden && 16 * hidden < r.w * r.h) {
		Buffer out = { 0 };
		mask_write(got, r.w, r.h, &out);
		if (out.size > (size_t) MASK_BYTES(r.w, r.h))
			fail("a mask of %zu bytes", out.size);
		uint8_t *const pixels = read_alpha(&out, r.w, r.h);
		if (!pixels)
			fail("%d x %d pixels: the mask is not readable", r.w, r.h);
		for (int i = 0; pixels && i < r.w * r.h; i++)
			if (pixels[4 * i + 3] != 255 * whole[i]) {
				fail("%d x %d pixels: alpha %d at %d, %d", r.w, r.h, pixels[4 * i + 3], i % r.w, i / r.w);
				break;
			}
		WebPFree(pixels);
		free(out.data);
	}
	free(got);
	free(marks);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 5000);
	for (int i = 0; i < n; i++) {
		check_alpha();
		check_marks();
	}
	return finish();
}

#include "gif-reader.h"
#include <stdlib.h>
#include "gif-lzw.h"

enum {
	COLORS = 256,
	/* Larger frames are decoded to color indices first, which take less
	 * memory, but one more step. */
	DIRECT_PIXELS = 1 << 20,
	KEEP = 1, BACKGROUND = 2, PREVIOUS = 3,
};

/* What precedes the data of a frame */
typedef struct {
	Rect rect;
	int transparent, disposal, interlace;
	unsigned colors, bits;
	const uint8_t *data;
} Header;

struct Gif {
	int width, height;
	int rgba;
	uint32_t *canvas;
	/* The canvas before the last frame, if the next one starts from there.
	 * It is only allocated for a frame which needs it. The two can differ
	 * in the rows from stale[0] to stale[1]. */
	uint32_t *saved;
	int stale[2];
	/* For gif_row(): the only frame, and how many pixels are there */
	Header still;
	size_t written;
	/* The last frame, how to remove it, and the color it leaves. */
	Rect last;
	int disposal;
	uint32_t fill;
	/* The next frame starts with an empty canvas. */
	int empty;
	uint32_t background;
	unsigned colors;
	uint32_t global[COLORS];
	size_t position;           /* behind the last frame */
	uint8_t *pixels;
	size_t room;
};

/* The decoder reads 32 bytes from the first one of a string. */
static uint32_t palette[COLORS + 7] __attribute__((aligned(16)));

static unsigned
little(const uint8_t *p)
{
	return p[0] | p[1] << 8;
}

int
gif_plays(const uint8_t *p, size_t size)
{
	if (size < 17 || p[0] != 255 || p[1] != 11 || p[13] != 3 || p[14] != 1 ||
		(memcmp(p + 2, "NETSCAPE2.0", 11) && memcmp(p + 2, "ANIMEXTS1.0", 11)))
		return -1;
	/* The file counts the repetitions after the first play. */
	unsigned repeats = little(p + 15);
	return repeats ? repeats + 1 : 0;
}

/* Some files use 4 for "restore to previous". */
static int
disposal_of(uint8_t flags)
{
	const int value = flags >> 2 & 7;
	return value == PREVIOUS || value == 4 ? PREVIOUS : value == BACKGROUND ? BACKGROUND : KEEP;
}

int
gif_restores(const uint8_t *p, size_t size)
{
	return size > 2 && p[0] == 0xf9 && disposal_of(p[2]) == PREVIOUS;
}

STEP void
read_colors(uint32_t *colors, const uint8_t *rgb, unsigned count, int rgba)
{
	for (unsigned i = 0; i < count; i++, rgb += 3)
		colors[i] = 0xff000000 | rgb[1] << 8 |
			(rgba ? rgb[0] | rgb[2] << 16 : rgb[2] | rgb[0] << 16);
	memset(colors + count, 0, (COLORS - count) * 4);
}

Gif *
gif_new(const uint8_t *data, int rgba)
{
	Gif *g = calloc(1, sizeof(*g));
	if (!g)
		return NULL;
	g->width = little(data + 6);
	g->height = little(data + 8);
	g->rgba = rgba;
	g->empty = 1;
	g->stale[1] = g->height;
	g->position = 13;
	if (data[10] & 128) {
		g->colors = 2 << (data[10] & 7);
		read_colors(g->global, data + 13, g->colors, rgba);
		if (data[11] < g->colors)
			g->background = g->global[data[11]];
		g->position += 3 * g->colors;
	}
	else {
		static const uint8_t two[] = { 0, 0, 0, 255, 255, 255 };
		g->colors = 2;
		read_colors(g->global, two, 2, rgba);
	}
	return g;
}

void
gif_free(Gif *g)
{
	if (!g)
		return;
	free(g->canvas);
	free(g->saved);
	free(g->pixels);
	free(g);
}

/* dst = src, but base where src is transparent. All its other pixels are
 * opaque, so not zero. */
STEP void
blend_row(uint32_t *dst, const uint32_t *base, const uint32_t *src, size_t n)
{
	if (n < 4) {
		for (size_t i = 0; i < n; i++)
			dst[i] = src[i] ? src[i] : base[i];
		return;
	}
	const vec zero = wasm_i32x4_const_splat(0);
#define FOUR(i) do { \
	const vec s_ = wasm_v128_load(src + (i)), b_ = wasm_v128_load(base + (i)); \
	wasm_v128_store(dst + (i), wasm_v128_or(s_, wasm_v128_and(b_, wasm_i32x4_eq(s_, zero)))); \
} while (0)
	size_t i = 0;
	for (; i + 16 <= n; i += 16) {
		FOUR(i);
		FOUR(i + 4);
		FOUR(i + 8);
		FOUR(i + 12);
	}
	for (; i + 4 <= n; i += 4)
		FOUR(i);
	/* These pixels stay the same when they are blended again. */
	if (i < n)
		FOUR(n - 4);
#undef FOUR
}

STEP void
copy_row(uint32_t *dst, const uint32_t *src, size_t n)
{
	for (; n >= 16; n -= 16, dst += 16, src += 16) {
		wasm_v128_store(dst, wasm_v128_load(src));
		wasm_v128_store(dst + 4, wasm_v128_load(src + 4));
		wasm_v128_store(dst + 8, wasm_v128_load(src + 8));
		wasm_v128_store(dst + 12, wasm_v128_load(src + 12));
	}
	while (n--)
		*dst++ = *src++;
}

STEP void
fill_rect(const Gif *g, Rect r, uint32_t color)
{
	for (int y = r.y; y < r.y + r.h; y++) {
		uint32_t *row = g->canvas + y * g->width + r.x;
		for (int x = 0; x < r.w; x++)
			row[x] = color;
	}
}

/* Interlaced data has every eighth row first, then more and more of those in
 * between. */
static const uint8_t pass_start[] = { 0, 4, 2, 1 }, pass_step[] = { 8, 8, 4, 2 };

static unsigned
pass_rows(int pass, unsigned height)
{
	return (height + pass_step[pass] - 1 - pass_start[pass]) / pass_step[pass];
}

/* The row of the picture for a row of the data */
static unsigned
interlaced(unsigned i, unsigned height)
{
	for (int pass = 0;; pass++) {
		const unsigned rows = pass_rows(pass, height);
		if (i < rows)
			return pass_start[pass] + i * pass_step[pass];
		i -= rows;
	}
}

/* The opposite */
static unsigned
data_row(unsigned y, unsigned height)
{
	unsigned before = 0;
	for (int pass = 0;; pass++) {
		if (y % pass_step[pass] == pass_start[pass])
			return before + y / pass_step[pass];
		before += pass_rows(pass, height);
	}
}

static __attribute__((noinline)) long
decode_direct(const uint8_t *src, const uint8_t *end, unsigned bits, uint8_t *out, size_t count)
{
	return lzw_decode(src, end, bits, (const uint8_t *) palette, out, count, 4);
}

static __attribute__((noinline)) long
decode_indices(const uint8_t *src, const uint8_t *end, unsigned bits, uint8_t *out, size_t count)
{
	static uint8_t identity[COLORS];
	for (unsigned i = 0; i < COLORS; i++)
		identity[i] = i;
	return lzw_decode(src, end, bits, identity, out, count, 1);
}

/* Read the header of the next frame, and its palette. */
static int
read_header(const Gif *g, const uint8_t *data, size_t size, Header *h, unsigned *delay)
{
	const uint8_t *p = data + g->position, *const end = data + size;
	h->transparent = -1;
	h->disposal = KEEP;
	*delay = 10;
	while (end - p > 10 && *p == 0x21) {
		if (p[1] == 0xf9) {
			*delay = little(p + 4);
			if (p[3] & 1)
				h->transparent = p[6];
			h->disposal = disposal_of(p[3]);
		}
		for (p += 2; p < end && *p; p += *p + 1)
			;
		p++;
	}
	if (end - p < 12 || *p != 0x2c)
		return 422;
	const Rect r = h->rect = (Rect) { little(p + 1), little(p + 3), little(p + 5), little(p + 7) };
	if (r.x + r.w > g->width || r.y + r.h > g->height)
		return 422;
	h->interlace = p[9] & 64;
	h->colors = g->colors;
	p += 10;
	if (p[-1] & 128) {
		h->colors = 2 << (p[-1] & 7);
		if ((size_t) (end - p) < 3 * h->colors + 2)
			return 422;
		read_colors(palette, p, h->colors, g->rgba);
		p += 3 * h->colors;
	}
	else
		memcpy(palette, g->global, sizeof(g->global));
	h->bits = *p++;
	h->data = p;
	return r.w && r.h && (h->bits < 1 || h->bits >= LZW_BITS) ? 422 : 0;
}

/* Enough memory for the pixels of a frame */
static int
reserve_pixels(Gif *g, size_t need)
{
	if (need <= g->room)
		return 0;
	free(g->pixels);
	g->pixels = malloc(need);
	g->room = g->pixels ? need : 0;
	return g->pixels ? 0 : 413;
}

int
gif_reserve(Gif *g, int restores)
{
	const size_t n = g->width * g->height, direct = 4 * (n < DIRECT_PIXELS ? n : DIRECT_PIXELS);
	g->canvas = calloc(n + 4, 4);
	if (restores)
		g->saved = malloc(4 * n);
	return g->canvas && (g->saved || !restores) ? reserve_pixels(g, n > direct ? n : direct) : 413;
}

int
gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
{
	const uint8_t *const end = data + size;
	Header header;
	int status = read_header(g, data, size, &header, &frame->delay);
	if (status)
		return status;
	if (!g->canvas && !(g->canvas = calloc(g->width * g->height + 4, 4)))
		return 413;
	const Rect r = header.rect, last = g->last;
	const int transparent = header.transparent, disposal = header.disposal, interlace = header.interlace;
	const unsigned colors = header.colors, bits = header.bits;
	const uint8_t *p = header.data;
	const size_t count = r.w * r.h, stride = g->width;

	frame->canvas = (const uint8_t *) g->canvas;
	frame->changed = g->disposal > KEEP ? rect_join(r, last) : r;

	/* Below many frames is only one color. Then the palette has it in the
	 * place of the transparent one, and each decoded pixel is final. */
	int uniform = g->empty || (g->disposal == BACKGROUND && rect_contains(last, r));
	const int straight = uniform && r.w == g->width && !interlace;
	const int narrow = !straight && count > DIRECT_PIXELS;
	if (narrow)
		uniform = 0;
	const uint32_t under = uniform ? g->fill : 0;

	if (transparent >= 0)
		palette[transparent] = under;
	/* A code can be larger than the palette. Its pixel is transparent. */
	for (unsigned i = colors; under && i < COLORS; i++)
		palette[i] = under;

	uint32_t *const canvas = g->canvas + r.y * stride + r.x;
	uint8_t *pixels = (uint8_t *) canvas;
	if (!straight && count) {
		if ((status = reserve_pixels(g, narrow ? count : count * 4)))
			return status;
		pixels = g->pixels;
	}

	/* Remove the last frame, unless the new one replaces all of it. */
	const int save = !g->empty && disposal == PREVIOUS && g->disposal != PREVIOUS;
	const int replaced = !narrow && !save && rect_contains(r, last);
	const uint32_t *base = g->canvas;
	if (g->empty || g->disposal == BACKGROUND) {
		if (!uniform || !replaced)
			fill_rect(g, last, g->fill);
	}
	else if (g->disposal == PREVIOUS) {
		base = g->saved;
		if (!replaced)
			for (int y = last.y; y < last.y + last.h; y++)
				copy_row(g->canvas + y * stride + last.x, base + y * stride + last.x, last.w);
		g->stale[0] = g->stale[1] = 0;
	}
	if (save) {
		if (!g->saved && !(g->saved = malloc(g->height * stride * 4)))
			return 413;
		for (int y = g->stale[0]; y < g->stale[1]; y++)
			copy_row(g->saved + y * stride, g->canvas + y * stride, stride);
		g->stale[0] = g->stale[1] = 0;
	}
	base += r.y * stride + r.x;

	long written = 0;
	if (count) {
		written = narrow ? decode_indices(p, end, bits, pixels, count) :
			decode_direct(p, end, bits, pixels, count);
		if (written < 0)
			return 422;
		/* The rest stays as it was. */
		for (size_t i = written; i < count && !narrow; i++)
			((uint32_t *) pixels)[i] = under;
	}
	const int copy = uniform || (transparent < 0 && (size_t) written == count && colors >> bits);
	for (int i = 0; i < r.h && !straight; i++) {
		const size_t at = (interlace ? interlaced(i, r.h) : i) * stride;
		if (narrow) {
			const uint8_t *row = pixels + i * r.w;
			for (int x = 0; x < r.w && i * r.w + x < written; x++)
				canvas[at + x] = palette[row[x]] ? palette[row[x]] : base[at + x];
			continue;
		}
		const uint32_t *row = (const uint32_t *) pixels + i * r.w;
		if (copy)
			copy_row(canvas + at, row, r.w);
		else
			blend_row(canvas + at, base + at, row, r.w);
	}

	if (g->stale[0] >= g->stale[1])
		g->stale[0] = g->stale[1] = r.y;
	if (r.y < g->stale[0])
		g->stale[0] = r.y;
	if (r.y + r.h > g->stale[1])
		g->stale[1] = r.y + r.h;
	/* A frame with transparent pixels leaves transparent ones. */
	g->fill = transparent >= 0 || disposal == PREVIOUS ? 0 : g->background;
	g->empty = g->empty && disposal != KEEP && !g->fill;
	g->last = r;
	g->disposal = disposal;

	while (p < end && *p)
		p += *p + 1;
	g->position = p + 1 - data;
	return 0;
}

/* ---- Large stills ---- */

int
gif_read_rows(Gif *g, const uint8_t *data, size_t size)
{
	Header *const h = &g->still;
	unsigned delay;
	int status = read_header(g, data, size, h, &delay);
	if (status)
		return status;
	if (h->transparent >= 0)
		palette[h->transparent] = 0;
	memcpy(g->global, palette, sizeof(g->global));
	const size_t count = h->rect.w * h->rect.h;
	if (!count)
		return 0;
	if ((status = reserve_pixels(g, count)))
		return status;
	const long written = decode_indices(h->data, data + size, h->bits, g->pixels, count);
	if (written < 0)
		return 422;
	g->written = written;
	return 0;
}

unsigned
gif_colors(const Gif *g)
{
	uint8_t used[COLORS] = { 0 };
	unsigned n = 0;
	for (size_t i = 0; i < g->written; i++)
		used[g->pixels[i]] = 1;
	for (int i = 0; i < COLORS; i++) {
		int first = used[i] && g->global[i];
		for (int j = 0; j < i && first; j++)
			first = !used[j] || g->global[j] != g->global[i];
		n += first;
	}
	return n;
}

void
gif_row(const Gif *g, int y, uint8_t *row)
{
	const Header *const h = &g->still;
	const Rect r = h->rect;
	uint32_t *const out = (uint32_t *) row;
	memset(row, 0, 4 * g->width);
	if (y < r.y || y >= r.y + r.h)
		return;
	const size_t start = (size_t) (h->interlace ? data_row(y - r.y, r.h) : y - r.y) * r.w;
	const size_t left = start < g->written ? g->written - start : 0;
	for (size_t x = 0; x < (size_t) r.w && x < left; x++)
		out[r.x + x] = g->global[g->pixels[start + x]];
}

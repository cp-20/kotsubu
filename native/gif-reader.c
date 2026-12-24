#include "gif-reader.h"
#include <stdlib.h>
#include <string.h>
#include "gif-lzw.h"
#include "marks.h"
#include "simd.h"

enum {
	COLORS = 256,
	KEEP = 1, BACKGROUND = 2, PREVIOUS = 3,
	GROUP = 16,                /* pixels with one word of marks */
};

/* Columns or rows */
typedef struct {
	int start, end;
} Span;

/* What a graphic control extension says about the next image */
typedef struct {
	int transparent;           /* this color is, or -1 */
	int disposal;
	unsigned delay;            /* in units of 10 ms */
} Control;

/* Without such an extension */
static const Control usual = { -1, KEEP, 10 };

/* What precedes the data of a frame */
typedef struct {
	Control control;
	Rect rect;                 /* all zero if the frame has no pixels */
	int interlace;
	unsigned colors, bits;
	uint32_t hidden;           /* the entry of the palette for the transparent color */
	const uint8_t *data;
} Header;

struct Gif {
	int width, height;
	GifPixels pixels;
	GifCanvas kind;
	int size;                  /* the bytes of a pixel */
	uint8_t *indices;          /* the pixels of a frame as they are in the file */
	uint16_t *marks;
	uint8_t *canvas;
	/* A row of the canvas without the last frame */
	uint8_t *line;
	/* The canvas before the last frame, if the next one starts from there.
	 * It is only allocated for a frame which needs it. The two can differ
	 * in the rows of `stale`. */
	uint8_t *saved;
	Span stale;
	/* The last frame, and how to remove it */
	Header header;
	int disposal;
	size_t written;            /* its pixels in the file */
	/* The canvas is empty without it. */
	int empty;
	int replaced;              /* the last frame has a new palette for all of the canvas */
	/* The palette of a canvas with indices, and its words */
	uint32_t known[COLORS], words[COLORS];
	unsigned colors;           /* of the global palette */
	uint32_t global[COLORS];
	size_t position;           /* behind the last frame */
};

/* For the last frame that was read, as BGRA or as words if the canvas has
 * these. A transparent color is zero. Its place
 * is constant, because look_up() needs less time then. */
static uint32_t palette[COLORS] __attribute__((aligned(16)));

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
gif_new(const uint8_t *data, GifPixels pixels)
{
	const int rgba = pixels == GIF_RGBA;
	Gif *const g = calloc(1, sizeof(*g));
	if (!g)
		return NULL;
	const int w = little(data + 6), h = little(data + 8);
	g->width = w;
	g->height = h;
	g->pixels = pixels;
	g->size = 4;
	g->empty = 1;
	g->position = 13;
	if (data[10] & 128) {
		g->colors = 2 << (data[10] & 7);
		read_colors(g->global, data + 13, g->colors, rgba);
		g->position += 3 * g->colors;
	}
	else {
		static const uint8_t two[] = { 0, 0, 0, 255, 255, 255 };
		g->colors = 2;
		read_colors(g->global, two, 2, rgba);
	}
	g->indices = malloc(w * h + LZW_ROOM);
	if (!g->indices) {
		gif_free(g);
		return NULL;
	}
	return g;
}

void
gif_free(Gif *g)
{
	if (!g)
		return;
	free(g->indices);
	free(g->marks);
	free(g->canvas);
	free(g->line);
	free(g->saved);
	free(g);
}

static int
reserve_canvas(Gif *g)
{
	/* Vectors read behind the last pixel. */
	g->canvas = calloc(1, g->size * g->width * g->height + 16);
	g->line = malloc(g->size * g->width);
	g->marks = malloc(2 * MARK_WORDS(g->width) * g->height + sizeof(vec));
	return g->canvas && g->line && g->marks ? 0 : 413;
}

static int
reserve_saved(Gif *g)
{
	g->saved = malloc(g->size * g->width * g->height);
	g->stale = (Span) { 0, g->height };
	return g->saved ? 0 : 413;
}

int
gif_reserve(Gif *g, int restores)
{
	const int status = reserve_canvas(g);
	return status || !restores ? status : reserve_saved(g);
}

/* ---- Rows ---- */

/* Interlaced data has every eighth row first, then more and more of those in
 * between. This is where to find a row of the picture. */
static int
data_row(int y, int height, int interlace)
{
	static const uint8_t start[] = { 0, 4, 2, 1 }, step[] = { 8, 8, 4, 2 };
	int before = 0;
	for (int pass = 0; interlace && pass < 4; pass++) {
		if (y % step[pass] == start[pass])
			return before + y / step[pass];
		before += (height + step[pass] - 1 - start[pass]) / step[pass];
	}
	return y;
}

/* The pixels of the frame in row y of the canvas, and how many there are in
 * the file */
static const uint8_t *
indices_of(const Gif *g, int y, int *count)
{
	const Rect r = g->header.rect;
	*count = 0;
	if (y < r.y || y >= r.y + r.h)
		return g->indices;
	const size_t at = data_row(y - r.y, r.h, g->header.interlace) * r.w;
	if (at >= g->written)
		return g->indices;
	const size_t left = g->written - at;
	*count = left < (size_t) r.w ? (int) left : r.w;
	return g->indices + at;
}

/* The color for byte i of eight indices */
#define COLOR(indices, i) ((const char *) palette + (((i) ? (indices) >> (8 * (i) - 2) : (indices) << 2) & 0x3fc))

/* Four pixels from these bytes on */
INLINE vec
look_up(uint64_t indices, const int i)
{
	vec colors = wasm_v128_load32_zero(COLOR(indices, i));
	colors = wasm_v128_load32_lane(COLOR(indices, i + 1), colors, 1);
	colors = wasm_v128_load32_lane(COLOR(indices, i + 2), colors, 2);
	return wasm_v128_load32_lane(COLOR(indices, i + 3), colors, 3);
}

/* 16 pixels */
INLINE void
look_up_group(uint32_t *out, const uint8_t *index)
{
	uint64_t first, second;
	memcpy(&first, index, 8);
	memcpy(&second, index + 8, 8);
	wasm_v128_store(out, look_up(first, 0));
	wasm_v128_store(out + 4, look_up(first, 4));
	wasm_v128_store(out + 8, look_up(second, 0));
	wasm_v128_store(out + 12, look_up(second, 4));
}

/* Transparent colors show the pixels below them. */
INLINE vec
blend(vec colors, vec base)
{
	vec below = wasm_v128_and(base, wasm_i32x4_eq(colors, wasm_i32x4_const_splat(0)));
	IN_ORDER(below);
	return wasm_v128_or(colors, below);
}

/* Store 16 pixels, and return their marks. */
INLINE unsigned
put_group(uint32_t *dst, vec a, vec b, vec c, vec d)
{
	const vec old3 = wasm_v128_load(dst + 12), old0 = wasm_v128_load(dst);
	const vec old1 = wasm_v128_load(dst + 4), old2 = wasm_v128_load(dst + 8);
	const vec low = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(a, old0), wasm_i32x4_eq(b, old1));
	const vec high = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(c, old2), wasm_i32x4_eq(d, old3));
	wasm_v128_store(dst + 12, d);
	wasm_v128_store(dst, a);
	wasm_v128_store(dst + 4, b);
	wasm_v128_store(dst + 8, c);
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(low, high)) ^ 0xffff;
}

/* Draw groups of 16 pixels over a row of the canvas. base is the same row
 * without the last frame, or NULL if that stays. */
INLINE void
draw(uint32_t *dst, const uint32_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent, const int in_place)
{
	const vec hidden = wasm_i8x16_splat(transparent);
	/* No bits at all if there is no transparent color. */
	const int all = transparent >= 0 ? 0xffff : 0x10000;
	for (; groups > 0; groups--, dst += GROUP, base += GROUP, index += GROUP, marks++) {
		const vec indices = wasm_v128_load(index);
		const int nothing = (int) wasm_i8x16_bitmask(wasm_i8x16_eq(indices, hidden)) == all;
		if (nothing && in_place) {
			*marks = 0;
			continue;
		}
		vec c0, c1, c2, c3;
		if (nothing)
			c0 = c1 = c2 = c3 = wasm_i32x4_const_splat(0);
		else if (wasm_i8x16_bitmask(wasm_i8x16_eq(indices, wasm_i8x16_splat(*index))) == 0xffff)
			c0 = c1 = c2 = c3 = wasm_i32x4_splat(palette[*index]);
		else {
			uint64_t first, second;
			memcpy(&first, index, 8);
			memcpy(&second, index + 8, 8);
			c0 = look_up(first, 0);
			c1 = look_up(first, 4);
			c2 = look_up(second, 0);
			c3 = look_up(second, 4);
		}
		if (in_place) {
			const vec old3 = wasm_v128_load(dst + 12), old0 = wasm_v128_load(dst);
			const vec old1 = wasm_v128_load(dst + 4), old2 = wasm_v128_load(dst + 8);
			c0 = blend(c0, old0);
			c1 = blend(c1, old1);
			c2 = blend(c2, old2);
			c3 = blend(c3, old3);
		}
		else {
			c3 = blend(c3, wasm_v128_load(base + 12));
			c0 = blend(c0, wasm_v128_load(base));
			c1 = blend(c1, wasm_v128_load(base + 4));
			c2 = blend(c2, wasm_v128_load(base + 8));
		}
		*marks = put_group(dst, c0, c1, c2, c3);
	}
}

STEP void
draw_groups(uint32_t *dst, const uint8_t *index, int groups, uint16_t *marks, int transparent)
{
	draw(dst, dst, index, groups, marks, transparent, 1);
}

STEP void
draw_groups_over(uint32_t *dst, const uint32_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent)
{
	draw(dst, base, index, groups, marks, transparent, 0);
}

STEP void
restore_groups(uint32_t *dst, const uint32_t *base, int groups, uint16_t *marks)
{
	for (; groups > 0; groups--, dst += GROUP, base += GROUP, marks++) {
		const vec b3 = wasm_v128_load(base + 12), b0 = wasm_v128_load(base);
		const vec b1 = wasm_v128_load(base + 4), b2 = wasm_v128_load(base + 8);
		*marks = put_group(dst, b0, b1, b2, b3);
	}
}

/* The same for any pixels of a row, from column x to `end`. Without an index
 * for each, they are not part of the frame. */
static void
draw_pixels(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks)
{
	while (x < end) {
		const int word = x / GROUP, next = end < (word + 1) * GROUP ? end : (word + 1) * GROUP;
		unsigned changed = 0;
		for (unsigned bit = 1u << x % GROUP; x < next; x++, bit += bit) {
			const uint32_t color = index ? palette[*index++] : 0, new = color ? color : base[x];
			changed |= new != row[x] ? bit : 0;
			row[x] = new;
		}
		marks[word] |= changed;
	}
}

static void
draw_part(uint32_t *row, const uint32_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (groups <= 0) {
		draw_pixels(row, base, index, x, end, marks);
		return;
	}
	const int start = GROUP * first, stop = GROUP * (first + groups);
	draw_pixels(row, base, index, x, start, marks);
	if (!index)
		restore_groups(row + start, base + start, groups, marks + first);
	else if (row == base)
		draw_groups(row + start, index + start - x, groups, marks + first, transparent);
	else
		draw_groups_over(row + start, base + start, index + start - x, groups, marks + first, transparent);
	draw_pixels(row, base, index ? index + stop - x : NULL, stop, end, marks);
}

/* ---- Rows of bytes ---- */

/* Like draw(), for a canvas with an index for each pixel */
STEP void
draw_indices(uint8_t *dst, const uint8_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent)
{
	const vec color = wasm_i8x16_splat(transparent), any = wasm_i8x16_splat(transparent >= 0 ? -1 : 0);
	for (; groups > 0; groups--, dst += GROUP, base += GROUP, index += GROUP, marks++) {
		const vec indices = wasm_v128_load(index), hidden = wasm_v128_and(wasm_i8x16_eq(indices, color), any);
		if (base == dst && wasm_i8x16_all_true(hidden)) {
			*marks = 0;
			continue;
		}
		const vec new = wasm_v128_or(wasm_v128_andnot(indices, hidden), wasm_v128_and(wasm_v128_load(base), hidden));
		*marks = wasm_i8x16_bitmask(wasm_i8x16_eq(new, wasm_v128_load(dst))) ^ 0xffff;
		wasm_v128_store(dst, new);
	}
}

static void
draw_single_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
{
	for (; x < end; x++, index++) {
		const uint8_t new = *index == transparent ? base[x] : *index;
		marks[x / GROUP] |= (new != row[x]) << x % GROUP;
		row[x] = new;
	}
}

/* Without an index for each pixel, the row becomes the one below. */
static void
draw_part_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (!index) {
		index = base + x;
		transparent = -1;
	}
	if (groups <= 0) {
		draw_single_indices(row, base, index, x, end, marks, transparent);
		return;
	}
	const int start = GROUP * first, stop = GROUP * (first + groups);
	draw_single_indices(row, base, index, x, start, marks, transparent);
	draw_indices(row + start, base + start, index + start - x, groups, marks + first, transparent);
	draw_single_indices(row, base, index + stop - x, stop, end, marks, transparent);
}

/* ---- Frames ---- */

/* Read the header of the next frame, and its palette. */
static int
read_header(const Gif *g, const uint8_t *data, size_t size, Header *h)
{
	const uint8_t *p = data + g->position, *const end = data + size;
	*h = (Header) { .control = usual };
	while (end - p > 10 && *p == 0x21) {
		if (p[1] == 0xf9) {
			h->control.delay = little(p + 4);
			if (p[3] & 1)
				h->control.transparent = p[6];
			h->control.disposal = disposal_of(p[3]);
		}
		else if (p[1] < 0x80)
			/* This block is a graphic, too. The control was for it, and
			 * not for the next image. */
			h->control = usual;
		for (p += 2; p < end && *p; p += *p + 1)
			;
		p++;
	}
	if (end - p < 12 || *p != 0x2c)
		return 422;
	const Rect r = { little(p + 1), little(p + 3), little(p + 5), little(p + 7) };
	if (r.x + r.w > g->width || r.y + r.h > g->height)
		return 422;
	h->interlace = p[9] & 64;
	h->colors = g->colors;
	p += 10;
	if (p[-1] & 128) {
		h->colors = 2 << (p[-1] & 7);
		if ((size_t) (end - p) < 3 * h->colors + 2)
			return 422;
		read_colors(palette, p, h->colors, g->pixels == GIF_RGBA);
		p += 3 * h->colors;
	}
	else
		memcpy(palette, g->global, sizeof(g->global));
	if (h->control.transparent >= 0) {
		h->hidden = palette[h->control.transparent];
		palette[h->control.transparent] = 0;
	}
	h->data = p + 1;
	if (rect_empty(r)) {
		/* Such an image only takes its time. */
		h->control.disposal = KEEP;
		return 0;
	}
	h->rect = r;
	h->bits = *p;
	return h->bits < 1 || h->bits >= LZW_BITS ? 422 : 0;
}

/* Read the next frame without its place on the canvas. */
static int
read_indices(Gif *g, const uint8_t *data, size_t size)
{
	const uint8_t *const end = data + size;
	const int status = read_header(g, data, size, &g->header);
	if (status)
		return status;
	const Header *const h = &g->header;
	const size_t count = h->rect.w * h->rect.h;
	const long written = count ? lzw_decode(h->data, end, h->bits, g->indices, count) : 0;
	if (written < 0)
		return 422;
	g->written = written;
	const uint8_t *p = h->data;
	while (p < end && *p)
		p += *p + 1;
	g->position = p + 1 - data;
	return 0;
}

static void
copy_bytes(uint8_t *dst, const uint8_t *src, int n)
{
	for (; n >= 16; n -= 16, dst += 16, src += 16)
		wasm_v128_store(dst, wasm_v128_load(src));
	for (; n > 0; n--)
		*dst++ = *src++;
}

static void
clear_bytes(uint8_t *dst, int n)
{
	vec zero = wasm_i32x4_const_splat(0);
	for (; n >= 16; n -= 16, dst += 16) {
		IN_ORDER(zero);
		wasm_v128_store(dst, zero);
	}
	for (; n > 0; n--)
		*dst++ = 0;
}

/* The words of a row for these columns. What follows them can become zero,
 * too. */
static void
clear_marks(uint16_t *row, Span columns)
{
	vec zero = wasm_i32x4_const_splat(0);
	for (int i = columns.start / GROUP; i * GROUP < columns.end; i += 8) {
		/* The compiler would make a slow call of this loop. */
		IN_ORDER(zero);
		wasm_v128_store(row + i, zero);
	}
}

static void
mark_all(const Gif *g)
{
	const int words = MARK_WORDS(g->width), rest = g->width % GROUP;
	memset(g->marks, 0xff, 2 * words * g->height);
	for (int y = 0; rest && y < g->height; y++)
		g->marks[(y + 1) * words - 1] = (1 << rest) - 1;
}

/* Copy the canvas without the last frame, for a frame which will be replaced
 * by it. */
static int
save_canvas(Gif *g, Rect last)
{
	const int row = g->size * g->width;
	if (!g->saved && reserve_saved(g))
		return 413;
	copy_bytes(g->saved + g->stale.start * row, g->canvas + g->stale.start * row, (g->stale.end - g->stale.start) * row);
	if (g->disposal == BACKGROUND)
		for (int y = last.y; y < last.y + last.h; y++)
			clear_bytes(g->saved + y * row + g->size * last.x, g->size * last.w);
	g->stale = (Span) { 0 };
	return 0;
}

/* A row of the canvas without the last frame, at least in these columns,
 * which contain it */
static const uint8_t *
base_row(const Gif *g, int y, Rect last, Span columns)
{
	const int size = g->size, at = y * size * g->width;
	if (g->disposal == PREVIOUS)
		return g->saved + at;
	if (g->disposal != BACKGROUND || y < last.y || y >= last.y + last.h)
		return g->canvas + at;
	const int behind = last.x + last.w;
	copy_bytes(g->line + size * columns.start, g->canvas + at + size * columns.start, size * (last.x - columns.start));
	clear_bytes(g->line + size * last.x, size * last.w);
	copy_bytes(g->line + size * behind, g->canvas + at + size * behind, size * (columns.end - behind));
	return g->line;
}

/* ---- Colors of video ---- */

/* BT.601, with 219 steps for the brightness and 224 for the others */
#define BRIGHT(x) (16 * (x) * 219 / 255)
#define TINT(x) (4 * (x) * 224 / 255)

uint32_t
video_color(uint32_t bgra)
{
	const float r = bgra >> 16 & 255, g = bgra >> 8 & 255, b = bgra & 255;
	const float light = 0.299f * r + 0.587f * g + 0.114f * b;
	const unsigned y = BRIGHT(light) + 0.5f;
	const unsigned u = 4 * 112 + TINT(b - light) / 1.772f + 0.5f, v = 4 * 112 + TINT(r - light) / 1.402f + 0.5f;
	return y >> 6 << 26 | u << 16 | (y & 63) << 10 | v;
}

/* Whether a frame has an index behind its palette */
static int
misses_colors(const Gif *g)
{
	const unsigned colors = g->header.colors;
	if (1u << g->header.bits <= colors)
		return 0;
	for (size_t i = 0; i < g->written; i++)
		if (g->indices[i] >= colors)
			return 1;
	return 0;
}

/* Are all pixels of the frame opaque? */
static int
has_no_holes(const Gif *g)
{
	const size_t all = g->header.rect.w * g->header.rect.h;
	const int transparent = g->header.control.transparent;
	return g->written == all && !misses_colors(g) && (transparent < 0 || !memchr(g->indices, transparent, all));
}

/* Does the frame replace all of the canvas? */
static int
covers_all(const Gif *g)
{
	return g->header.rect.w == g->width && g->header.rect.h == g->height && has_no_holes(g);
}

/* Take the palette of the frame for a canvas of indices. */
static void
set_colors(Gif *g)
{
	const int transparent = g->header.control.transparent;
	memcpy(g->known, palette, sizeof(palette));
	if (transparent >= 0)
		g->known[transparent] = g->header.hidden;
	for (int i = 0; i < COLORS; i++)
		g->words[i] = video_color(g->known[i]);
}

static int
same_colors(const Gif *g)
{
	const int transparent = g->header.control.transparent;
	for (int i = 0; i < COLORS; i += 4) {
		vec equal = wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_v128_load(g->known + i));
		if (transparent >> 2 == i >> 2)
			equal = wasm_v128_or(equal, wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_i32x4_const_splat(0)));
		if (!wasm_i32x4_all_true(equal))
			return 0;
	}
	return 1;
}

/* The words for a picture of indices. Returns NULL if memory runs out. */
static uint8_t *
words_for(const Gif *g, const uint8_t *indices)
{
	const int count = g->width * g->height;
	uint32_t *const out = malloc(4 * count + 32);
	for (int i = 0; out && i < count; i++)
		out[i] = g->words[indices[i]];
	return (uint8_t *) out;
}

/* From now on, the canvas has a word for each pixel instead of an index. */
static int
use_words(Gif *g)
{
	uint8_t *const canvas = words_for(g, g->canvas), *const saved = g->saved ? words_for(g, g->saved) : NULL;
	free(g->canvas);
	free(g->line);
	g->canvas = canvas;
	g->line = malloc(4 * g->width);
	if (g->saved) {
		free(g->saved);
		g->saved = saved;
		if (!saved)
			return 413;
	}
	g->size = 4;
	g->kind = GIF_WORDS;
	return g->canvas && g->line ? 0 : 413;
}

/* Prepare the canvas and the palette for the next frame of an opaque
 * animation. */
static int
prepare_video(Gif *g, Rect last)
{
	const Control control = g->header.control;
	g->replaced = 0;
	if (!g->canvas) {
		if (!covers_all(g)) {
			g->pixels = GIF_BGRA;
			return 0;
		}
		g->kind = GIF_INDICES;
		g->size = 1;
		set_colors(g);
		g->replaced = 1;
		return 0;
	}
	/* The pixels of the last frame become transparent, unless this one
	 * replaces them for ever. */
	if (g->disposal == BACKGROUND && !rect_empty(last) &&
		(control.disposal == PREVIOUS || !rect_contains(g->header.rect, last) || !has_no_holes(g)))
		return GIF_OTHER;
	if (g->kind == GIF_INDICES) {
		if (same_colors(g) && !misses_colors(g))
			return 0;
		if (control.disposal != PREVIOUS && covers_all(g)) {
			set_colors(g);
			g->replaced = 1;
			return 0;
		}
		const int status = use_words(g);
		if (status)
			return status;
	}
	for (int i = 0; i < COLORS; i++)
		palette[i] = palette[i] ? video_color(palette[i]) : 0;
	return 0;
}

/* ---- Canvases ---- */

/* Draw the pixels of a row, over the canvas without the last frame. */
static void
draw_row(const Gif *g, int y, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks)
{
	uint8_t *const row = g->canvas + y * g->size * g->width;
	const int transparent = g->header.control.transparent;
	if (g->kind == GIF_INDICES)
		draw_part_indices(row, base, index, columns, marks, transparent);
	else
		draw_part((uint32_t *) row, (const uint32_t *) base, index, columns, marks, index ? transparent : 0);
}

int
gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
{
	const Rect last = g->header.rect;
	int status = read_indices(g, data, size);
	if (!status && g->pixels == GIF_VIDEO)
		status = prepare_video(g, last);
	if (!status && !g->canvas)
		status = reserve_canvas(g);
	if (status)
		return status;
	const Rect r = g->header.rect, all = g->disposal > KEEP ? rect_join(r, last) : r;
	const Control control = g->header.control;
	/* There is nothing to restore. */
	const int disposal = g->empty && control.disposal == PREVIOUS ? BACKGROUND : control.disposal;
	if (disposal == PREVIOUS && g->disposal != PREVIOUS && (status = save_canvas(g, last)))
		return status;

	const Span columns = { all.x, all.x + all.w };
	const int words = MARK_WORDS(g->width);
	for (int y = all.y; y < all.y + all.h; y++) {
		uint16_t *const marks = g->marks + y * words;
		const uint8_t *const base = base_row(g, y, last, columns);
		int count;
		const uint8_t *const index = indices_of(g, y, &count);
		clear_marks(marks, columns);
		const Span drawn = { count ? r.x : columns.start, count ? r.x + count : columns.start };
		if (g->disposal > KEEP) {
			draw_row(g, y, base, NULL, (Span) { columns.start, drawn.start }, marks);
			draw_row(g, y, base, NULL, (Span) { drawn.end, columns.end }, marks);
		}
		draw_row(g, y, base, index, drawn, marks);
	}

	/* The same indices are other colors now. */
	if (g->replaced)
		mark_all(g);

	/* What differs from the saved canvas now */
	if (g->disposal == PREVIOUS)
		g->stale = (Span) { 0 };
	if (g->stale.start >= g->stale.end)
		g->stale.start = g->stale.end = r.y;
	if (r.y < g->stale.start)
		g->stale.start = r.y;
	if (r.y + r.h > g->stale.end)
		g->stale.end = r.y + r.h;
	g->empty = g->empty && disposal != KEEP;
	g->disposal = disposal;
	*frame = (GifFrame) { control.delay, all, g->kind, g->canvas, g->words, g->known, g->marks };
	return 0;
}

/* ---- Stills ---- */

int
gif_read_rows(Gif *g, const uint8_t *data, size_t size)
{
	return read_indices(g, data, size);
}

unsigned
gif_colors(const Gif *g)
{
	uint8_t used[COLORS] = { 0 };
	unsigned n = 0;
	for (size_t i = 0; i < g->written; i++)
		used[g->indices[i]] = 1;
	for (int i = 0; i < COLORS; i++) {
		int first = used[i] && palette[i];
		for (int j = 0; j < i && first; j++)
			first = !used[j] || palette[j] != palette[i];
		n += first;
	}
	return n;
}

void
gif_row(const Gif *g, int y, uint8_t *row)
{
	uint32_t *out = (uint32_t *) row;
	int count;
	const uint8_t *index = indices_of(g, y, &count);
	const int x = count ? g->header.rect.x : 0, end = x + count;
	/* Transparent colors are zero, and so is the canvas below them. */
	clear_bytes(row, 4 * x);
	clear_bytes(row + 4 * end, 4 * (g->width - end));
	out += x;
	for (; count >= GROUP; count -= GROUP, out += GROUP, index += GROUP)
		look_up_group(out, index);
	for (; count > 0; count--)
		*out++ = palette[*index++];
}

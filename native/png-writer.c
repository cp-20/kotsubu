#include "png-writer.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "deflate.h"
#include "png-chunks.h"
#include "simd.h"

enum { GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6 };
enum { COLORS = 256, SLOTS = 1024, ROW = 8192 * 4, AHEAD = 32 };

typedef struct {
	const PngPicture *from;
	Output *out;
	Deflater *deflater;
	int kind, depth, unit;         /* bits in a channel or index, and bytes in a pixel */
	size_t row;                    /* bytes in a row */
	/* The colors, and where to find them */
	int count;
	uint32_t colors[COLORS], key[SLOTS];
	uint8_t index[SLOTS];
	/* The last two rows without a filter, behind a pixel of zeros */
	uint8_t rows[2][AHEAD + ROW + AHEAD];
} Writer;

/* ---- Chunks ---- */

typedef struct {
	uint8_t *start;
	size_t before;                 /* bytes of the file before its data */
	uint32_t crc;
} Chunk;

/* The length and the type. The length is still unknown. */
static int
start_chunk(Chunk *c, uint32_t type, Output *out)
{
	c->start = output_add(out, 8);
	if (!c->start)
		return 0;
	put_big32(c->start + 4, type);
	c->crc = crc_of(0, c->start + 4, 4);
	c->before = out->size;
	return 1;
}

static int
end_chunk(const Chunk *c, Output *out)
{
	put_big32(c->start, out->size - c->before);
	uint8_t *const end = output_add(out, 4);
	if (!end)
		return 0;
	put_big32(end, c->crc);
	return 1;
}

static int
write_chunk(uint32_t type, const uint8_t *data, size_t n, Output *out)
{
	Chunk c;
	if (!start_chunk(&c, type, out) || !output_write(out, data, n))
		return 0;
	c.crc = crc_of(c.crc, data, n);
	return end_chunk(&c, out);
}

/* ---- Which kind of file ---- */

static uint32_t
pixel_at(const PngPicture *p, size_t i)
{
	return little32(p->pixels + 4 * i);
}

static unsigned
slot_of(uint32_t color)
{
	return color * 0x9e3779b1 >> 22;
}

/* Collect the colors, unless there are too many. */
static int
find_colors(Writer *w, size_t pixels)
{
	w->count = 0;
	memset(w->index, 0, SLOTS);
	uint8_t used[SLOTS] = { 0 };
	uint32_t before = ~pixel_at(w->from, 0);
	for (size_t i = 0; i < pixels; i++) {
		const uint32_t color = pixel_at(w->from, i);
		if (color == before)
			continue;
		before = color;
		unsigned slot = slot_of(color);
		while (used[slot] && w->key[slot] != color)
			slot = (slot + 1) % SLOTS;
		if (used[slot])
			continue;
		if (w->count == COLORS)
			return 0;
		used[slot] = 1;
		w->key[slot] = color;
		w->colors[w->count++] = color;
	}
	/* The colors which are not opaque come first, because only these need
	 * a tRNS chunk. */
	uint32_t sorted[COLORS];
	int n = 0;
	for (int opaque = 0; opaque < 2; opaque++)
		for (int i = 0; i < w->count; i++)
			if ((w->colors[i] >> 24 == 255) == opaque)
				sorted[n++] = w->colors[i];
	memcpy(w->colors, sorted, sizeof(sorted));
	for (int i = 0; i < w->count; i++) {
		unsigned slot = slot_of(w->colors[i]);
		while (w->key[slot] != w->colors[i] || !used[slot])
			slot = (slot + 1) % SLOTS;
		w->index[slot] = i;
	}
	return 1;
}

static void
choose_kind(Writer *w)
{
	const size_t pixels = (size_t) w->from->w * w->from->h;
	/* Gray files can't have a profile for RGB. */
	uint32_t opaque = ~0u, colored = w->from->profile_size != 0;
	for (size_t i = 0; i < pixels; i++) {
		const uint32_t color = pixel_at(w->from, i);
		opaque &= color;
		colored |= (color ^ color >> 8) & 0xffff;
	}
	opaque = opaque >> 24 == 255;
	w->depth = 8;
	w->count = 0;
	if (w->from->channels)
		w->kind = RGBA;
	else if (find_colors(w, pixels) && w->count <= (int) (pixels / 4)) {
		w->kind = colored || !opaque || w->count <= 16 ? PALETTE : GRAY;
		if (w->kind == PALETTE)
			w->depth = w->count > 16 ? 8 : w->count > 4 ? 4 : w->count > 2 ? 2 : 1;
	}
	else
		w->kind = colored ? opaque ? RGB : RGBA : opaque ? GRAY : GRAY_ALPHA;
	w->unit = w->kind == RGB ? 3 : w->kind == RGBA ? 4 : w->kind == GRAY_ALPHA ? 2 : 1;
	w->row = w->depth == 8 ? (size_t) w->from->w * w->unit : ((size_t) w->from->w * w->depth + 7) / 8;
}

/* ---- Rows ---- */

static unsigned
index_of(const Writer *w, uint32_t color)
{
	unsigned slot = slot_of(color);
	while (w->key[slot] != color)
		slot = (slot + 1) % SLOTS;
	return w->index[slot];
}

/* Convert a row to what the file has. */
static void
convert_row(const Writer *w, int y, uint8_t *to)
{
	const uint8_t *p = w->from->pixels + (size_t) y * w->from->w * 4;
	if (w->kind == PALETTE)
		memset(to, 0, w->row);
	for (int x = 0; x < w->from->w; x++, p += 4)
		switch (w->kind) {
		case GRAY:
			to[x] = p[0];
			break;
		case GRAY_ALPHA:
			to[2 * x] = p[0];
			to[2 * x + 1] = p[3];
			break;
		case PALETTE:
			to[x * w->depth / 8] |= index_of(w, little32(p)) << (8 - w->depth - x * w->depth % 8);
			break;
		default:
			to[w->unit * x] = p[2];
			to[w->unit * x + 1] = p[1];
			to[w->unit * x + 2] = p[0];
			if (w->kind == RGBA)
				to[4 * x + 3] = p[3];
		}
}

enum { NONE, SUB, UP, AVERAGE, PAETH, FILTERS };

static uint8_t
paeth(int a, int b, int c)
{
	const int p = a + b - c, x = abs(p - a), y = abs(p - b), z = abs(p - c);
	return x <= y && x <= z ? a : y <= z ? b : c;
}

static void
filter_row(int filter, uint8_t *to, const uint8_t *row, const uint8_t *above, size_t n, int unit)
{
	for (size_t i = 0; i < n; i++) {
		const int a = row[(ptrdiff_t) i - unit], b = above[i], c = above[(ptrdiff_t) i - unit];
		to[i] = row[i] - (filter == NONE ? 0 : filter == SUB ? a : filter == UP ? b : filter == AVERAGE ? (a + b) / 2 : paeth(a, b, c));
	}
}

/* About how many bits it takes, in sixteenths */
static size_t
cost_of(const uint8_t *row, size_t n)
{
	static const uint8_t few[16] = { 0, 16, 25, 32, 37, 41, 45, 48, 51, 53, 55, 57, 59, 61, 63, 64 };
	size_t sum = 0;
	for (size_t i = 0; i < n; i++) {
		const int x = abs((int8_t) row[i]);
		sum += x < 16 ? few[x] : 64 + few[x >> 4];
	}
	return sum;
}

static void
write_rows(Writer *w, int y, uint8_t *to)
{
	uint8_t *const row = w->rows[y & 1] + AHEAD, *const above = w->rows[~y & 1] + AHEAD;
	convert_row(w, y, row);
	to[0] = NONE;
	memcpy(to + 1, row, w->row);
	if (w->kind == PALETTE)
		return;
	size_t least = SIZE_MAX;
	int best = 0;
	for (int filter = SUB; filter < FILTERS; filter++) {
		filter_row(filter, to + 1, row, above, w->row, w->unit);
		const size_t cost = cost_of(to + 1, w->row);
		if (cost < least) {
			least = cost;
			best = filter;
		}
	}
	/* Pixels which are the same as a neighbour */
	size_t same = 0;
	for (int x = 0; x < w->from->w; x++) {
		const uint8_t *const p = row + (ptrdiff_t) x * w->unit;
		same += !memcmp(p, p - w->unit, w->unit) || !memcmp(p, above + (ptrdiff_t) x * w->unit, w->unit);
	}
	if (same > (size_t) w->from->w / 2)
		best = NONE;
	to[0] = best;
	filter_row(best, to + 1, row, above, w->row, w->unit);
}

static int
write_pixels(Writer *w)
{
	Chunk c;
	if (!start_chunk(&c, IDAT, w->out))
		return 0;
	deflate_start(w->deflater, w->row + 1, w->unit, c.crc);
	memset(w->rows, 0, sizeof(w->rows));
	/* A few rows at once are in the fastest memory. */
	const int usual = 16384 / (w->row + 1), step = usual > 1 ? usual : 1;
	for (int y = 0; y < w->from->h;) {
		const int n = w->from->h - y < step ? w->from->h - y : step;
		uint8_t *to = deflate_room(w->deflater, n * (w->row + 1));
		for (const int end = y + n; y < end; y++, to += w->row + 1)
			write_rows(w, y, to);
		if (!deflate_push(w->deflater, n * (w->row + 1), w->out))
			return 0;
	}
	if (!deflate_end(w->deflater, w->out))
		return 0;
	c.crc = deflate_crc(w->deflater);
	return end_chunk(&c, w->out);
}

/* ---- The file ---- */

static int
write_header(const Writer *w)
{
	static const uint8_t signature[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
	uint8_t data[13] = { [8] = w->depth, w->kind };
	put_big32(data, w->from->w);
	put_big32(data + 4, w->from->h);
	return output_write(w->out, signature, 8) && write_chunk(IHDR, data, 13, w->out);
}

static int
write_profile(Writer *w)
{
	Chunk c;
	/* A name, and the kind of compression */
	static const uint8_t start[5] = "ICC\0";
	if (!start_chunk(&c, ICCP, w->out) || !output_write(w->out, start, 5))
		return 0;
	c.crc = crc_of(c.crc, start, 5);
	deflate_start(w->deflater, 1 << 30, 1, c.crc);
	for (size_t i = 0, n; i < w->from->profile_size; i += n) {
		n = w->from->profile_size - i < 1 << 14 ? w->from->profile_size - i : 1 << 14;
		memcpy(deflate_room(w->deflater, n), w->from->profile + i, n);
		if (!deflate_push(w->deflater, n, w->out))
			return 0;
	}
	if (!deflate_end(w->deflater, w->out))
		return 0;
	c.crc = deflate_crc(w->deflater);
	return end_chunk(&c, w->out);
}

static int
write_palette(const Writer *w)
{
	uint8_t colors[3 * COLORS], alpha[COLORS];
	int clear = 0;
	for (int i = 0; i < w->count; i++) {
		const uint32_t color = w->colors[i];
		colors[3 * i] = color >> 16;
		colors[3 * i + 1] = color >> 8;
		colors[3 * i + 2] = color;
		if (color >> 24 != 255)
			alpha[clear++] = color >> 24;
	}
	return write_chunk(PLTE, colors, 3 * w->count, w->out) && (!clear || write_chunk(TRNS, alpha, clear, w->out));
}

static int
write_file(Writer *w)
{
	choose_kind(w);
	return write_header(w) && (!w->from->profile_size || write_profile(w)) &&
		(w->kind != PALETTE || write_palette(w)) && write_pixels(w) && write_chunk(IEND, NULL, 0, w->out);
}

int
png_write(const PngPicture *p, Output *out)
{
	Writer *const w = malloc(sizeof(Writer));
	if (!w)
		return 0;
	w->from = p;
	w->out = out;
	w->deflater = deflate_new();
	const int good = w->deflater && write_file(w);
	deflate_free(w->deflater);
	free(w);
	return good;
}

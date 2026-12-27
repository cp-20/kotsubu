/* Kinds of TIFF files which libtiff can read, but not write */
#pragma once
#include <stddef.h>
#include <stdio.h>
#include <jpeglib.h>
#include "check.h"

typedef struct {
	uint8_t *data;
	size_t size, room, at;
} File;

static void
append(File *f, const void *data, size_t n)
{
	if (f->size + n > f->room) {
		f->room = 2 * (f->size + n);
		f->data = realloc(f->data, f->room);
	}
	memcpy(f->data + f->size, data, n);
	f->size += n;
}

static void
append_byte(File *f, int v)
{
	append(f, (const uint8_t[1]) { v }, 1);
}

/* ---- The first kind of LZW data ---- */

typedef struct {
	File *f;
	uint64_t bits;
	int count;
} Bits;

static void
put_code(Bits *b, unsigned code, int width)
{
	b->bits |= (uint64_t) code << b->count;
	for (b->count += width; b->count >= 8; b->count -= 8, b->bits >>= 8)
		append_byte(b->f, b->bits & 255);
}

static void
write_old_lzw(File *f, const uint8_t *in, size_t size)
{
	enum { CLEAR = 256, END, FIRST, LIMIT = 4090 };
	static uint16_t longer[4096][256];
	Bits b = { .f = f };
	int next = FIRST, width = 9;
	/* Often clear the table before it is full. */
	const int limit = some(2) ? LIMIT : FIRST + 1 + some(LIMIT - FIRST);
	memset(longer, 0, sizeof(longer));
	put_code(&b, CLEAR, width);
	for (size_t i = 0; i < size;) {
		int code = in[i++];
		while (i < size && longer[code][in[i]])
			code = longer[code][in[i++]];
		put_code(&b, code, width);
		if (i < size)
			longer[code][in[i]] = next;
		next++;
		if (next == (1 << width) + 1 && width < 12)
			width++;
		if (next >= limit) {
			put_code(&b, CLEAR, width);
			memset(longer, 0, sizeof(longer));
			next = FIRST;
			width = 9;
		}
	}
	put_code(&b, END, width);
	put_code(&b, 0, 7);
}

/* ---- ThunderScan and NeXT ---- */

static void
write_thunder(File *f, const uint8_t *in, int w, int rows)
{
	const int row = (w + 1) / 2;
	for (int y = 0; y < rows; y++, in += row) {
		int last = 0;
		for (int x = 0; x < w;) {
#define PIXEL(x) ((x) < w ? in[(x) / 2] >> ((x) % 2 ? 0 : 4) & 15 : -100)
			int run = 0;
			while (run < 63 && PIXEL(x + run) == last)
				run++;
			const int a = PIXEL(x), b = PIXEL(x + 1), c = PIXEL(x + 2), kind = some(4);
			const int da = ((a - last + 8) & 15) - 8, db = ((b - a + 8) & 15) - 8, dc = ((c - b + 8) & 15) - 8;
			if (run && kind) {
				run = some(8) ? run : 1 + (int) some(run);
				append_byte(f, run);
				x += run;
			}
			else if (x + 2 < w && abs(da) < 2 && abs(db) < 2 && abs(dc) < 2) {
				append_byte(f, 0x40 | (da & 3) << 4 | (db & 3) << 2 | (dc & 3));
				last = c;
				x += 3;
			}
			else if (x + 1 < w && abs(da) < 4 && abs(db) < 4) {
				append_byte(f, 0x80 | (da & 7) << 3 | (db & 7));
				last = b;
				x += 2;
			}
			/* Fewer differences than there is room for */
			else if (abs(da) < 4 && kind) {
				append_byte(f, 0x80 | (da & 7) << 3 | 4);
				last = a;
				x++;
			}
			else {
				append_byte(f, 0xc0 | a);
				last = a;
				x++;
			}
#undef PIXEL
		}
	}
}

static void
write_next(File *f, const uint8_t *in, int w, int rows)
{
	const int row = (w + 3) / 4;
	for (int y = 0; y < rows; y++, in += row) {
		const int kind = some(3);
		if (kind == 0) {
			append_byte(f, 0);
			append(f, in, row);
			continue;
		}
		int from = 0, to = row;
		while (from < to && in[from] == 255)
			from++;
		while (from < to && in[to - 1] == 255)
			to--;
		if (kind == 1) {
			append(f, (const uint8_t[5]) { 0x40, from >> 8, from, (to - from) >> 8, to - from }, 5);
			append(f, in + from, to - from);
			continue;
		}
		for (int x = 0; x < w;) {
			const int color = in[x / 4] >> (6 - x % 4 * 2) & 3;
			int run = 1;
			while (x + run < w && run < 63 && (in[(x + run) / 4] >> (6 - (x + run) % 4 * 2) & 3) == color)
				run++;
			/* The first byte must not look like the other kinds of rows. */
			if (x == 0 && (color << 6 | run) == 0x40)
				run++;
			append_byte(f, color << 6 | run);
			x += run;
		}
	}
}

/* ---- Directories ---- */

typedef struct {
	int tag, type;
	uint32_t count;
	const void *values;            /* with the order of bytes of this computer */
} Tag;

/* Write the tags of a file whose data is already there behind the header, for which it must
 * have eight bytes. */
static void
write_directory(File *f, const Tag *tags, int count)
{
	static const int sizes[] = { 0, 1, 1, 2, 4, 8, 1 };
	uint32_t places[40];
	for (int i = 0; i < count; i++) {
		const size_t n = tags[i].count * sizes[tags[i].type];
		if (n <= 4)
			continue;
		places[i] = f->size;
		append(f, tags[i].values, n);
		if (n % 2)
			append_byte(f, 0);
	}
	if (f->size % 2)
		append_byte(f, 0);
	const uint32_t at = f->size, none = 0;
	append(f, (const uint16_t[1]) { count }, 2);
	for (int i = 0; i < count; i++) {
		const size_t n = tags[i].count * sizes[tags[i].type];
		uint8_t entry[12] = { tags[i].tag, tags[i].tag >> 8, tags[i].type };
		memcpy(entry + 4, &tags[i].count, 4);
		memcpy(entry + 8, n <= 4 ? tags[i].values : &places[i], n <= 4 ? n : 4);
		append(f, entry, 12);
	}
	append(f, &none, 4);
	memcpy(f->data, "II*", 4);
	memcpy(f->data + 4, &at, 4);
}

/* ---- Old JPEG data ---- */

typedef struct {
	int w, h, samples, across, down, quality;
	int strip_h;                   /* 0 for a single strip */
	enum { OLD_TABLES, OLD_WHOLE, OLD_HEADER, OLD_STRIP } way;
	int tile_w, tile_h, restart;   /* or tiles, which begin with their own scan. restart: the units between markers in them */
	int coefficients, listed;      /* Do the tags have their usual values? */
} OldJpeg;

/* Some rows as a JPEG file */
static File
old_jpeg_rows(const OldJpeg *o, const uint8_t *rows, int h, int interval)
{
	struct jpeg_compress_struct c;
	struct jpeg_error_mgr errors;
	c.err = jpeg_std_error(&errors);
	jpeg_create_compress(&c);
	unsigned char *out = NULL;
	unsigned long size = 0;
	jpeg_mem_dest(&c, &out, &size);
	c.image_width = o->w;
	c.image_height = h;
	c.input_components = o->samples;
	c.in_color_space = o->samples == 3 ? JCS_YCbCr : JCS_GRAYSCALE;
	jpeg_set_defaults(&c);
	jpeg_set_quality(&c, o->quality, TRUE);
	c.comp_info[0].h_samp_factor = o->across;
	c.comp_info[0].v_samp_factor = o->down;
	c.restart_interval = interval;
	jpeg_start_compress(&c, TRUE);
	while (c.next_scanline < c.image_height) {
		JSAMPROW row = (JSAMPROW) rows + (size_t) c.next_scanline * o->w * o->samples;
		jpeg_write_scanlines(&c, &row, 1);
	}
	jpeg_finish_compress(&c);
	jpeg_destroy_compress(&c);
	File f = { 0 };
	append(&f, out, size);
	free(out);
	return f;
}

/* The start of the first segment of a kind. `behind`: where the last one ends */
static size_t
find_segment(const File *f, int marker, int behind)
{
	for (size_t at = 2; at + 4 <= f->size;) {
		const size_t n = 2 + (f->data[at + 2] << 8 | f->data[at + 3]);
		if (f->data[at + 1] == marker)
			return behind ? at + n : at;
		at += n;
	}
	return 0;
}

/* How many tiles are next to each other? */
static int
old_columns(const OldJpeg *o)
{
	return o->tile_w ? (o->w + o->tile_w - 1) / o->tile_w : 1;
}

/* A tile as a JPEG file. What is outside of the picture has other colors. */
static File
old_jpeg_tile(const OldJpeg *o, const uint8_t *pixels, int i)
{
	const int n = o->samples, left = i % old_columns(o) * o->tile_w, top = i / old_columns(o) * o->tile_h;
	uint8_t *const part = malloc((size_t) o->tile_w * o->tile_h * n);
	for (int k = 0; k < o->tile_w * o->tile_h * n; k++) {
		const int x = left + k / n % o->tile_w, y = top + k / n / o->tile_w;
		const uint8_t v = pixels[((size_t) smaller(y, o->h - 1) * o->w + smaller(x, o->w - 1)) * n + k % n];
		part[k] = x < o->w && y < o->h ? v : 255 - v;
	}
	OldJpeg tile = *o;
	tile.w = o->tile_w;
	const File f = old_jpeg_rows(&tile, part, o->tile_h, o->restart);
	free(part);
	return f;
}

static File
write_old_jpeg(const OldJpeg *o, const uint8_t *pixels)
{
	enum { DQT = 0xdb, DHT = 0xc4, SOS = 0xda };
	File f = { 0 };
	append(&f, (const uint8_t[8]) { 0 }, 8);
	const int unit_w = 8 * o->across, step = o->tile_w ? o->tile_h : o->strip_h ? o->strip_h : o->h, count = (o->h + step - 1) / step * old_columns(o);
	uint32_t *const places = calloc(count, 4), *const sizes = calloc(count, 4);
	uint32_t tables[3][3] = { { 0 } }, stream = 0, stream_size = 0;
	const int interval = count > 1 ? (o->w + unit_w - 1) / unit_w * (step / (8 * o->down)) : 0;
	const int whole = o->way == OLD_WHOLE;
	for (int i = 0; i < count; i++) {
		const int rows = i < count - 1 ? step : o->h - i * step;
		File part = whole ? (File) { 0 } : o->tile_w ? old_jpeg_tile(o, pixels, i) : old_jpeg_rows(o, pixels + (size_t) i * step * o->w * o->samples, rows, 0);
		if (whole) {
			/* All strips are in one JPEG file with markers between them. */
			if (!i) {
				part = old_jpeg_rows(o, pixels, o->h, interval);
				stream = f.size;
				stream_size = part.size;
				append(&f, part.data, part.size);
				size_t at = find_segment(&part, SOS, 1), first = at;
				int strip = 0;
				for (; at + 1 < part.size; at++)
					if (part.data[at] == 0xff && part.data[at + 1] >= 0xd0 && part.data[at + 1] <= 0xd9) {
						places[strip] = stream + first;
						sizes[strip++] = at - first;
						first = at + 2;
					}
				free(part.data);
			}
			continue;
		}
		const size_t scan = find_segment(&part, SOS, 1);
		if (!i && o->way == OLD_HEADER) {
			stream = f.size;
			stream_size = scan;
			/* It is for all strips. */
			const size_t frame = find_segment(&part, 0xc0, 0);
			part.data[frame + 5] = o->h >> 8;
			part.data[frame + 6] = o->h;
			append(&f, part.data, scan);
		}
		if (!i && o->way == OLD_TABLES) {
			/* The tables of libjpeg are in the usual order: one segment for each. */
			size_t at = 2;
			int found[2] = { 0 };
			while (part.data[at + 1] != SOS) {
				const size_t n = 2 + (part.data[at + 2] << 8 | part.data[at + 3]);
				const int marker = part.data[at + 1], q = marker == DQT, number = part.data[at + 4];
				if (q || marker == DHT) {
					const int kind = q ? 0 : 1 + (number >> 4);
					tables[kind][number & 15] = f.size;
					append(&f, part.data + at + 5, n - 5);
					found[!q]++;
				}
				at += n;
			}
			for (int k = 0; k < 3; k++)
				tables[k][2] = tables[k][1];
		}
		const int complete = !i && o->way == OLD_STRIP;
		places[i] = f.size;
		sizes[i] = part.size - (complete ? 0 : scan) - 2;
		append(&f, part.data + (complete ? 0 : scan), sizes[i]);
		free(part.data);
	}
	const uint16_t bits[3] = { 8, 8, 8 }, compression = 6, colors = o->samples == 3 ? 6 : 1, samples = o->samples, planar = 1, process = 1, restart = o->restart;
	const uint16_t shared[2] = { o->across, o->down };
	const uint32_t w = o->w, h = o->h, strip = step, tile_w = o->tile_w, luma[6] = { 2125, 10000, 7154, 10000, 721, 10000 };
	const uint32_t usual[6] = { 299, 1000, 587, 1000, 114, 1000 };
	Tag tags[21];
	int n = 0;
#define TAG(...) tags[n++] = (Tag) { __VA_ARGS__ }
	TAG(256, 4, 1, &w);
	TAG(257, 4, 1, &h);
	TAG(258, 3, samples, bits);
	TAG(259, 3, 1, &compression);
	TAG(262, 3, 1, &colors);
	if (!tile_w)
		TAG(273, 4, count, places);
	TAG(277, 3, 1, &samples);
	if (!tile_w) {
		TAG(278, 4, 1, &strip);
		TAG(279, 4, count, sizes);
	}
	TAG(284, 3, 1, &planar);
	if (tile_w) {
		TAG(322, 4, 1, &tile_w);
		TAG(323, 4, 1, &strip);
		TAG(324, 4, count, places);
		TAG(325, 4, count, sizes);
	}
	if (o->way == OLD_TABLES)
		TAG(512, 3, 1, &process);
	if (stream) {
		TAG(513, 4, 1, &stream);
		TAG(514, 4, 1, &stream_size);
	}
	if (restart)
		TAG(515, 3, 1, &restart);
	if (o->way == OLD_TABLES) {
		TAG(519, 4, samples, tables[0]);
		TAG(520, 4, samples, tables[1]);
		TAG(521, 4, samples, tables[2]);
	}
	if (samples == 3) {
		if (o->coefficients || o->listed)
			TAG(529, 5, 3, o->coefficients ? luma : usual);
		TAG(530, 3, 2, shared);
	}
#undef TAG
	write_directory(&f, tags, n);
	free(places);
	free(sizes);
	return f;
}

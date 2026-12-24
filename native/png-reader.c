#include "png-reader.h"
#include <stdlib.h>
#include <string.h>
#include "bytes.h"
#include "geometry.h"
#include "png-chunks.h"
#include "simd.h"
#include "zlib-reader.h"

enum {
	/* Pictures of up to this size are kept to choose the best kernel.
	 * Larger ones go to the resizer row by row. */
	CANVAS = 512,
	/* How much to decompress at a time, besides the history */
	WINDOW = 65536,
	/* Rows to pass to the resizer at a time without a canvas */
	RING = 8,
	/* Kernels read and write this much behind a row. */
	SLACK = 16,
	CHUNK_LIMIT = 8 << 20,
};

enum { GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6 };
enum { NONE, SUB, UP, AVERAGE, PAETH };

struct PngReader {
	size_t pos, fed;               /* the current chunk, and how much of its data was read */
	int w, h, depth, type;
	int alpha;
	int profiled;                  /* there was a color profile, whether it's of use or not */
	int gamma, known;              /* a gamma other than sRGB's, and a chunk that has precedence over it */
	int moving, framed;            /* an animation with one frame, and a frame before the image data */
	int orientation;
	int keyed;                     /* pixels with these samples are transparent */
	uint8_t key[6];
	int entries;                   /* in the table of BGRA pixels, for a palette or few grays */
	uint32_t table[256];

	int direct;                    /* 8-bit RGB or RGBA */
	int step;                      /* bytes per pixel, at least 1 */
	size_t stride;                 /* a row with its filter type */
	vec order, opaque;             /* from samples to BGRA */
	/* The decompressed bytes. Those before `row` are only history. */
	ZlibReader *z;
	uint8_t *window;
	size_t row, out, end;
	/* The canvas or a ring of rows, and what is above the first one */
	uint8_t *pixels, *zeros;
	size_t pixel_stride;
	int ring;
	/* The current samples and those above, unless direct */
	uint8_t *lines, *line, *above;
	int y;
	int ended, over;               /* the zlib stream, and the last IDAT */
};

PngReader *
png_reader_new(void)
{
	return calloc(1, sizeof(PngReader));
}

void
png_reader_free(PngReader *r)
{
	if (!r)
		return;
	if (r->z)
		zlib_free(r->z);
	free(r->window);
	free(r->zeros);
	free(r->lines);
	free(r);
}

int
png_reader_rows(const PngReader *r)
{
	return r->y;
}

/* ---- Filters ---- */

INLINE vec
load_pixel(const uint8_t *p)
{
	return wasm_v128_load32_zero(p);
}

/* The predictor is what is nearest to left + up - corner. That is the corner
 * if it lies in the middle third of the range between the other two. If not,
 * it is the one at the opposite end, also for ties. */
INLINE vec
paeth(vec left, vec up, vec corner)
{
	const vec low = wasm_i16x8_min(left, up), high = wasm_i16x8_max(left, up);
	const vec t = wasm_i16x8_sub(wasm_i16x8_add(corner, wasm_i16x8_add(corner, corner)), wasm_i16x8_add(left, up));
	return wasm_v128_bitselect(low, wasm_v128_bitselect(high, corner, wasm_i16x8_le(t, low)), wasm_i16x8_ge(t, high));
}

/* From two RGB or RGBA pixels at bytes 0 and 4 to 16-bit BGRA. For RGB, the
 * alpha is garbage until the end. */
#define WIDE KEPT8(2, -1, 1, -1, 0, -1, 3, -1, 6, -1, 5, -1, 4, -1, 7, -1)

/* Undo Paeth in two rows at the same time. The first one is a pixel ahead,
 * so its last result is already above the next pixel of the second one. */
STEP void
paeth_rows(const PngReader *r, const uint8_t *in, const uint8_t *above, uint8_t *a, uint8_t *b)
{
	const int step = r->step, bytes = 4 * r->w;
	const uint8_t *second = in + r->stride;
	const vec wide = WIDE, opaque = r->opaque;
	/* The low half belongs to the first row. */
	vec corner = wasm_u16x8_extend_low_u8x16(load_pixel(above));
	vec left = wasm_i8x16_add(corner, wasm_i8x16_swizzle(load_pixel(in), wide));
	for (int x = 0; x < bytes; x += 4) {
		in += step;
		const vec raw = wasm_i8x16_swizzle(wasm_v128_load32_lane(second, load_pixel(in), 1), wide);
		second += step;
		const vec up = low_halves(wasm_u16x8_extend_low_u8x16(load_pixel(above + x + 4)), left);
		const vec next = wasm_i8x16_add(raw, paeth(left, up, corner));
		const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(left, next), opaque);
		wasm_v128_store32_lane(a + x, done, 0);
		wasm_v128_store32_lane(b + x, done, 3);
		corner = up;
		left = next;
	}
}

STEP void
chained_row(const PngReader *r, const uint8_t *in, const uint8_t *above, uint8_t *out, int filter)
{
	const int step = r->step, bytes = 4 * r->w;
	const vec wide = WIDE, opaque = r->opaque;
	vec left = wasm_i32x4_splat(0), corner = left;
	for (int x = 0; x < bytes; x += 4, in += step) {
		const vec up = wasm_u16x8_extend_low_u8x16(load_pixel(above + x));
		const vec guess = filter == PAETH ? paeth(left, up, corner) : wasm_u16x8_shr(wasm_i16x8_add(left, up), 1);
		left = wasm_i8x16_add(wasm_i8x16_swizzle(load_pixel(in), wide), guess);
		corner = up;
		wasm_v128_store32_lane(out + x, wasm_v128_or(wasm_u8x16_narrow_i16x8(left, left), opaque), 0);
	}
}

/* Undo the filter of a row of 8-bit RGB or RGBA, straight to BGRA. */
STEP void
direct_row(const PngReader *r, const uint8_t *in, const uint8_t *above, uint8_t *out, int filter)
{
	const int step = 4 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
	if (filter == UP) {
		for (int x = 0; x < bytes; x += 16, in += step)
			wasm_v128_store(out + x, wasm_v128_or(opaque, wasm_i8x16_add(wasm_v128_load(above + x),
				wasm_i8x16_swizzle(wasm_v128_load(in), order))));
	}
	else if (filter == NONE) {
		for (int x = 0; x < bytes; x += 16, in += step)
			wasm_v128_store(out + x, wasm_v128_or(opaque, wasm_i8x16_swizzle(wasm_v128_load(in), order)));
	}
	else if (filter == SUB) {
		const vec zero = wasm_i32x4_splat(0);
		vec left = zero;
		for (int x = 0; x < bytes; x += 16, in += step) {
			vec v = wasm_i8x16_swizzle(wasm_v128_load(in), order);
			v = wasm_i8x16_add(v, wasm_i32x4_shuffle(zero, v, 0, 4, 5, 6));
			v = wasm_i8x16_add(v, wasm_i32x4_shuffle(zero, v, 0, 1, 4, 5));
			v = wasm_i8x16_add(v, left);
			left = wasm_i32x4_shuffle(v, v, 3, 3, 3, 3);
			wasm_v128_store(out + x, wasm_v128_or(v, opaque));
		}
	}
	else if (filter == PAETH)
		chained_row(r, in, above, out, PAETH);
	else
		chained_row(r, in, above, out, AVERAGE);
}

INLINE void
predict(const PngReader *r, const uint8_t *in, int filter)
{
	const uint8_t *const above = r->above;
	uint8_t *const out = r->line;
	const int step = r->step, n = r->stride - 1;
	/* The bytes at the same place of each pixel form a chain. */
	for (int i = 0; i < step; i++) {
		int a = 0, c = 0;
		for (int x = i; x < n; x += step) {
			const int b = above[x];
			int guess = a;
			if (filter == AVERAGE)
				guess = (a + b) >> 1;
			else if (filter == PAETH) {
				const int low = a < b ? a : b, high = a < b ? b : a, t = 3 * c - a - b;
				guess = t <= low ? high : c;
				guess = t >= high ? low : guess;
			}
			out[x] = a = (in[x] + guess) & 255;
			c = b;
		}
	}
}

/* Undo the filter of a row of any samples. */
STEP void
sample_row(const PngReader *r, const uint8_t *in, int filter)
{
	const int n = r->stride - 1;
	if (filter == NONE)
		memcpy(r->line, in, n);
	else if (filter == UP)
		for (int x = 0; x < n; x += 16)
			wasm_v128_store(r->line + x, wasm_i8x16_add(wasm_v128_load(in + x), wasm_v128_load(r->above + x)));
	else if (filter == SUB)
		predict(r, in, SUB);
	else if (filter == AVERAGE)
		predict(r, in, AVERAGE);
	else
		predict(r, in, PAETH);
}

/* ---- Pixels ---- */

STEP void
table_row(const PngReader *r, uint8_t *out)
{
	const int depth = r->depth, last = (1 << depth) - 1;
	for (int x = 0, i = 0; x < r->w; i++) {
		const int byte = r->line[i];
		for (int shift = 8 - depth; shift >= 0 && x < r->w; shift -= depth, x++)
			memcpy(out + 4 * x, r->table + (byte >> shift & last), 4);
	}
}

/* Only the first byte of 16-bit samples counts. */
STEP void
sample_pixels(const PngReader *r, uint8_t *out)
{
	const uint8_t *in = r->line;
	const int step = 2 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
	for (int x = 0; x < bytes; x += 8, in += step)
		wasm_v128_store64_lane(out + x, wasm_v128_or(wasm_i8x16_swizzle(wasm_v128_load(in), order), opaque), 0);
}

STEP void
hide_key(const PngReader *r, uint8_t *out)
{
	for (int x = 0; x < r->w; x++, out += 4) {
		const int same = r->direct ? out[2] == r->key[0] && out[1] == r->key[1] && out[0] == r->key[2] :
			!memcmp(r->line + x * r->step, r->key, r->step);
		if (same)
			out[3] = 0;
	}
}

INLINE uint8_t *
pixel_row(const PngReader *r, int y)
{
	return y < 0 ? r->zeros : r->pixels + (r->ring ? y % RING : y) * r->pixel_stride;
}

/* Finish all rows which are decompressed. */
STEP int
finish_rows(PngReader *r, Image *img)
{
	while (r->y < r->h && r->out - r->row >= r->stride) {
		const uint8_t *const row = r->window + r->row, *const in = row + 1;
		const int filter = row[0];
		uint8_t *const out = pixel_row(r, r->y);
		int rows = 1;
		if (filter > PAETH)
			return 422;
		if (r->direct) {
			const uint8_t *const above = pixel_row(r, r->y - 1);
			/* The second row must not go to the start of the ring yet. */
			if (filter == PAETH && r->y + 1 < r->h && r->y % RING != RING - 1 &&
				r->out - r->row >= 2 * r->stride && row[r->stride] == PAETH) {
				paeth_rows(r, in, above, out, pixel_row(r, r->y + 1));
				rows = 2;
			}
			else
				direct_row(r, in, above, out, filter);
		}
		else {
			sample_row(r, in, filter);
			if (r->entries)
				table_row(r, out);
			else
				sample_pixels(r, out);
		}
		for (int i = 0; i < rows; i++, r->y++)
			if (r->keyed)
				hide_key(r, pixel_row(r, r->y));
		if (r->ring && (r->y % RING == 0 || r->y == r->h))
			resize_rows(img->filter, r->pixels, r->pixel_stride, (r->y - 1) % RING + 1, img->frame);
		r->row += rows * r->stride;
		uint8_t *const line = r->line;
		r->line = r->above;
		r->above = line;
	}
	return 0;
}

static int
read_pixels(PngReader *r, Image *img, const uint8_t *data, size_t size)
{
	/* Like other programs, ignore more data than the rows need. There are
	 * some which cut a picture by changing only its height. */
	if (r->ended)
		return 0;
	for (;;) {
		const size_t last = r->row + (r->h - r->y) * r->stride;
		const int result = zlib_read(r->z, data, size, r->window, &r->out, last < r->end ? last : r->end);
		if (result == ZLIB_ERROR)
			return 422;
		const int status = finish_rows(r, img);
		if (status)
			return status;
		r->ended = r->y == r->h;
		if (r->ended || result == ZLIB_MORE)
			return 0;
		if (result == ZLIB_END)
			return 422;
		/* Make room. Keep the history and the incomplete row. */
		const size_t from = r->out - r->row > ZLIB_HISTORY ? r->row : r->out > ZLIB_HISTORY ? r->out - ZLIB_HISTORY : 0;
		memmove(r->window, r->window + from, r->out - from);
		r->row -= from;
		r->out -= from;
	}
}

/* ---- Chunks ---- */

static int
read_header(PngReader *r, const uint8_t *data, uint32_t n)
{
	/* The sum of all depths for a type */
	static const uint8_t depths[7] = { 31, 0, 24, 15, 24, 0, 24 };
	if (n != 13)
		return 422;
	const uint32_t w = big32(data), h = big32(data + 4);
	const int depth = data[8], type = data[9];
	if (type > RGBA || !(depth & depths[type]) || depth & (depth - 1) || data[10] || data[11])
		return 422;
	if (w > 8192 || h > 8192)
		return 413;
	if (data[12])
		return 415;
	r->w = w;
	r->h = h;
	r->depth = depth;
	r->type = type;
	r->alpha = type == GRAY_ALPHA || type == RGBA;
	if (type == GRAY && depth < 8) {
		r->entries = 1 << depth;
		for (int i = 0; i < r->entries; i++)
			r->table[i] = 0xff000000 | i * (255 / (r->entries - 1)) * 0x010101;
	}
	return 0;
}

static int
read_palette(PngReader *r, const uint8_t *data, uint32_t n)
{
	/* For other types, this is only a suggestion. */
	if (r->type != PALETTE)
		return 0;
	if (r->entries || !n || n % 3 || n > 768)
		return 422;
	r->entries = n / 3 < 1u << r->depth ? n / 3 : 1u << r->depth;
	/* All other indices are black, like in libpng. */
	for (int i = 0; i < 256; i++)
		r->table[i] = 0xff000000;
	for (int i = 0; i < r->entries; i++, data += 3)
		r->table[i] |= data[0] << 16 | data[1] << 8 | data[2];
	return 0;
}

/* Like other programs, ignore this chunk if it has another size, or if the
 * pixels have their own alpha. */
static void
read_transparency(PngReader *r, const uint8_t *data, uint32_t n)
{
	if (r->alpha || (r->type == PALETTE ? !n : n != (r->type == RGB ? 6 : 2)))
		return;
	if (r->type == PALETTE)
		/* There can be more colors than indices, also here. */
		for (uint32_t i = 0; i < n && i < (uint32_t) r->entries; i++)
			r->table[i] = (r->table[i] & 0xffffff) | (uint32_t) data[i] << 24;
	else if (r->entries)
		r->table[data[1] & (r->entries - 1)] &= 0xffffff;
	else {
		/* The samples of the color, which has 16 bits for each */
		r->keyed = 1;
		if (r->depth == 16)
			memcpy(r->key, data, n);
		else
			for (uint32_t i = 0; i < n / 2; i++)
				r->key[i] = data[2 * i + 1];
	}
	r->alpha = 1;
}

/* Does this gamma change the colors? Like libpng, ignore those which differ
 * by up to 5% from 1 / 2.2, and absurd ones. */
static int
changes_colors(uint32_t gamma)
{
	return (gamma >= 1000 && gamma < 43182) || (gamma > 47847 && gamma <= 10000000);
}

/* The start of a profile says which samples it is for. A table follows, with
 * 12 bytes for each part of the profile. */
static int
fits(const PngReader *r, const uint8_t *profile, size_t size)
{
	return size >= 132 && !memcmp(profile + 16, r->type & RGB ? "RGB " : "GRAY", 4) && !memcmp(profile + 36, "acsp", 4) &&
		big32(profile + 128) <= (size - 132) / 12;
}

/* Keep a color profile. Damaged ones are ignored, like in libpng. */
static int
read_profile(PngReader *r, Image *img, const uint8_t *data, uint32_t n)
{
	const uint8_t *const name_end = memchr(data, 0, n < 80 ? n : 80);
	if (r->profiled || !name_end || name_end == data || name_end + 2 >= data + n || name_end[1])
		return 0;
	/* Several of them could take a lot of time. */
	r->profiled = 1;
	uint8_t start[4 + ZLIB_SLACK], *profile = NULL;
	ZlibReader *const z = zlib_new();
	if (!z)
		return 413;
	int status = 0;
	const uint8_t *const part = name_end + 2;
	const size_t part_size = data + n - part;
	size_t had = 0;
	/* It starts with its size. */
	if (zlib_read(z, part, part_size, start, &had, 4) == ZLIB_FULL) {
		const size_t size = big32(start);
		if (had <= size && size <= MOST_PROFILE) {
			if (!(profile = malloc(size + 1 + ZLIB_SLACK)))
				status = 413;
			else {
				memcpy(profile, start, had);
				if (zlib_read(z, part, part_size, profile, &had, size + 1) == ZLIB_END && had == size && fits(r, profile, size)) {
					r->known = 1;
					/* The spaces for gray don't fit to the output. */
					if (r->type & RGB)
						status = save_profile(img, profile, size);
				}
			}
		}
	}
	free(profile);
	zlib_free(z);
	return status;
}

/* Allocate what the first image data needs. */
static int
begin(PngReader *r, Image *img)
{
	static const uint8_t channels[7] = { 1, 0, 3, 1, 2, 0, 4 };
	const int bits = channels[r->type] * r->depth;
	if (r->type == PALETTE && !r->entries)
		return 422;
	if (r->moving && !r->framed)
		return 416;
	if (r->gamma && !r->known)
		return 415;
	r->orientation = png_orientation(img->src, img->len);
	const int orientation = r->orientation ? r->orientation : 1;
	img->transpose = orientation >= 5;
	int status = dimensions_limit(img, r->w, r->h, MOST_PNG_PIXELS);
	if (status)
		return status;
	/* The largest ones are only for small results. */
	if (r->w * r->h > MOST_PIXELS && (orientation > 1 || larger(r->w, r->h) > 4096 || larger(img->width, img->height) > 1024))
		return 413;

	r->direct = r->depth == 8 && r->type & RGB && r->type != PALETTE;
	r->step = (bits + 7) / 8;
	r->stride = 1 + (r->w * bits + 7) / 8;
	/* The channels of each pixel for blue, green, red and alpha */
	const int color = r->type & RGB ? 1 : 0, bytes = r->depth == 16 ? 2 : 1;
	int8_t order[16];
	for (int i = 0; i < 16; i++) {
		const int channel = i % 4 == 3 ? channels[r->type] - 1 : color * (2 - i % 4);
		order[i] = i / 4 * r->step + channel * bytes;
	}
	r->order = wasm_v128_load(order);
	r->opaque = wasm_i32x4_splat(r->type == GRAY_ALPHA || r->type == RGBA ? 0 : 0xff000000);

	const size_t size = r->h * r->stride, most = (r->stride > ZLIB_HISTORY ? r->stride : ZLIB_HISTORY) + WINDOW;
	const size_t room = size < most ? size : most;
	r->z = zlib_new();
	r->window = malloc(room + ZLIB_SLACK);
	r->end = room;
	r->zeros = calloc(1, 4 * r->w + SLACK);
	if (!r->z || !r->window || !r->zeros)
		return 413;
	if (!r->direct) {
		r->lines = calloc(2, r->stride + SLACK);
		if (!r->lines)
			return 413;
		r->line = r->lines;
		r->above = r->lines + r->stride + SLACK;
	}
	r->pixel_stride = 4 * r->w;
	if ((r->w <= CANVAS && r->h <= CANVAS) || (!img->resized && orientation == 1))
		img->scratch = malloc(r->h * r->pixel_stride + SLACK);
	else {
		r->ring = 1;
		r->pixel_stride += SLACK;
		img->kernel = KERNEL_AREA;
		if ((status = prepare(img, r->w, r->h, orientation, r->alpha)))
			return status;
		img->scratch = malloc(RING * r->pixel_stride);
	}
	r->pixels = img->scratch;
	return r->pixels ? 0 : 413;
}

static int
finish(const PngReader *r, Image *img)
{
	if (r->ring)
		return 0;
	/* Opaque pictures often have an alpha channel. */
	int alpha = r->alpha;
	if (alpha) {
		vec all = wasm_i32x4_splat(-1);
		const size_t n = r->h * r->pixel_stride;
		size_t i = 0;
		for (; i + 16 <= n; i += 16)
			all = wasm_v128_and(all, wasm_v128_load(img->scratch + i));
		alpha = !wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_or(all, wasm_i32x4_splat(0xffffff)), wasm_i32x4_splat(-1)));
		for (; i < n; i += 4)
			alpha |= img->scratch[i + 3] != 255;
	}
	return from_pixels(img, r->w, r->h, r->orientation ? r->orientation : 1, alpha);
}

/* Everything except IDAT */
static int
read_chunk(PngReader *r, Image *img, const uint8_t *chunk, int whole)
{
	const uint8_t *const data = chunk + 8;
	const uint32_t n = big32(chunk), type = chunk_type(chunk);
	if (!chunk_matches(chunk, n + EMPTY_CHUNK))
		return 422;
	if (type == IHDR)
		return r->pos == 8 ? read_header(r, data, n) : 422;
	if (r->z) {
		r->over = 1;
		if (!r->ended)
			return 422;
		if (type == EXIF && !r->orientation && !whole)
			return 415;
	}
	else if (type == PLTE)
		return read_palette(r, data, n);
	else if (type == TRNS)
		read_transparency(r, data, n);
	else if (type == ICCP)
		return read_profile(r, img, data, n);
	else if (type == SRGB)
		r->known |= n == 1 && data[0] <= 3;
	else if (type == GAMA && n == 4)
		r->gamma = changes_colors(big32(data));
	else if (type == ACTL) {
		/* The only frame can be this picture. */
		if (n != 8 || big32(data) != 1)
			return 416;
		r->moving = 1;
	}
	else if (type == FCTL)
		r->framed = 1;
	/* Other chunks don't matter, unless their first letter is upper case. */
	return chunk[4] & 32 ? 0 : 422;
}

int
png_reader_push(PngReader *r, Image *img, int whole)
{
	if (!r->pos)
		r->pos = 8;
	while (r->pos + EMPTY_CHUNK <= img->len) {
		const uint8_t *const chunk = img->src + r->pos;
		const size_t n = big32(chunk), have = img->len - r->pos - 8;
		const uint32_t type = chunk_type(chunk);
		if (n > CHUNK_LIMIT || (r->pos == 8 && type != IHDR))
			return 422;
		const int complete = n + 4 <= have;
		int status = 0;
		if (type == IDAT) {
			if (r->over)
				return 422;
			if (!r->z)
				status = begin(r, img);
			const size_t size = n < have ? n : have;
			if (!status)
				status = read_pixels(r, img, chunk + 8 + r->fed, size - r->fed);
			r->fed = size;
			if (!status && complete && !chunk_matches(chunk, n + EMPTY_CHUNK))
				status = 422;
		}
		else if (complete && type == IEND)
			return r->ended && !n && chunk_matches(chunk, EMPTY_CHUNK) ? finish(r, img) : 422;
		else if (complete)
			status = read_chunk(r, img, chunk, whole);
		if (status)
			return status;
		if (!complete)
			break;
		r->pos += n + EMPTY_CHUNK;
		r->fed = 0;
	}
	return whole ? 422 : PNG_MORE;
}

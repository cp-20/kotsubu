/* Read the first picture of a TIFF file. Its rows go to the resizer as soon as they are
 * complete: a few of a strip at a time, or a row of tiles. */
#include <stdlib.h>
#include <string.h>
#include "codec.h"
#include "simd.h"
#include "tiff-jpeg.h"
#include "tiff-pixels.h"
#include "tiff-rows.h"
#include "tiff-samples.h"
#include "webp-reader.h"

enum {
	BATCH = 8,                     /* rows of pixels at a time */
	BATCH_BYTES = 65536,           /* or fewer, if they are long */
	MOST_PARTS = 65536,
	MOST_RAW = 1 << 28,            /* the bytes of all rows before their conversion */
	MOST_BAND = 1 << 22,           /* the pixels of a row of tiles */
};

typedef struct {
	const Tiff *t;
	Image *img;
	TiffRows planes[TIFF_MOST_USED];
	int plane_count;
	int batch;                     /* rows of samples at a time */
	uint8_t *line;                 /* a row of samples for each plane */
	size_t chained[TIFF_MOST_USED]; /* the samples since the last start of a prediction */
	size_t line_room;
	uint8_t *joined;               /* planes: a row with all samples of a pixel */
	uint8_t *tile_row;             /* a row of pixels which is wider than it may be */
	TiffPixels pixels;
	uint16_t pixar[2048];

	/* Where the pixels go: the whole picture, or the rows from `first` on */
	uint8_t *out;
	int whole, first, taken;       /* taken: by the resizer */
	/* WebP data: the next row of this part */
	int x, y;
} Reader;

/* ---- Rows ---- */

static uint8_t *
place(const Reader *r, int x, int y)
{
	return r->out + 4 * ((size_t) (y - r->first) * r->t->w + x);
}

/* The samples of all planes for one pixel after the other. This can write three vectors behind them. */
static void
join_planes(Reader *r, const uint8_t *const found[])
{
	const int n = r->plane_count, w = r->t->part_w, bytes = r->pixels.wide ? 2 : 1;
	uint8_t *const out = r->joined;
	if (bytes == 1 && (n == 3 || n == 4)) {
		const vec dense = KEPT8(0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, -1, -1, -1, -1);
		for (int x = 0; x < w; x += 16) {
			const vec a = wasm_v128_load(found[0] + x), b = wasm_v128_load(found[1] + x), c = wasm_v128_load(found[2] + x);
			const vec d = n == 4 ? wasm_v128_load(found[3] + x) : c;
			const vec ab = zip_low8(a, b), cd = zip_low8(c, d), ab2 = zip_high8(a, b), cd2 = zip_high8(c, d);
			const vec four[4] = { zip_low16(ab, cd), zip_high16(ab, cd), zip_low16(ab2, cd2), zip_high16(ab2, cd2) };
			for (int i = 0; i < 4; i++)
				wasm_v128_store(out + n * (x + 4 * i), n == 4 ? four[i] : wasm_i8x16_swizzle(four[i], dense));
		}
		return;
	}
	for (int i = 0; i < n; i++)
		for (int x = 0; x < w; x++)
			memcpy(out + bytes * ((size_t) x * n + i), found[i] + bytes * x, bytes);
}

/* The samples of a row as bytes, from the rows of its planes */
static const uint8_t *
row_samples(Reader *r, const uint8_t *const raw[], int k)
{
	const Tiff *const t = r->t;
	const uint8_t *found[TIFF_MOST_USED];
	for (int i = 0; i < r->plane_count; i++) {
		const uint8_t *const from = raw[i] + k * r->planes[i].stride;
		uint8_t *const line = r->line + i * r->line_room;
		if (t->compression == TIFF_PIXAR) {
			tiff_pixar_samples(t, r->pixar, from, line, &r->chained[i]);
			found[i] = line;
		}
		else
			found[i] = tiff_samples(t, from, line);
	}
	if (!t->planar)
		return found[0];
	join_planes(r, found);
	return r->joined;
}

/* Convert n rows of samples, which begin at x and y in the picture. */
static void
convert_rows(Reader *r, const uint8_t *const raw[], int n, int x, int y)
{
	const Tiff *const t = r->t;
	const int left = t->w - x, w = t->part_w < left ? t->part_w : left, down = t->down_y;
	const int shared = t->across_y * down > 1;
	const uint8_t *units = NULL;
	for (int k = 0; k < n * down && y + k < t->h; k++) {
		uint8_t *const to = place(r, x, y + k), *const out = r->tile_row ? r->tile_row : to;
		if (shared) {
			if (k % down == 0)
				units = tiff_shared_samples(t, raw[0] + k / down * r->planes[0].stride, r->line, r->planes[0].stride, &r->chained[0]);
			tiff_shared_pixels(&r->pixels, units, k % down, out, w);
		}
		else
			tiff_pixels(&r->pixels, row_samples(r, raw, k), out, w);
		if (r->tile_row)
			memcpy(to, out, 4 * (size_t) w);
	}
}

/* The resizer takes the rows up to y. */
static void
finish_rows(Reader *r, int y)
{
	if (r->whole)
		return;
	resize_rows(r->img->filter, r->out, 4 * r->t->w, y - r->first, r->img->frame);
	r->first = y;
}

/* ---- Strips and tiles ---- */

/* The rows of a WebP picture. It has no order of samples, but only colors. */
static void
take_webp_rows(void *to, const uint8_t *rows, int stride, int count)
{
	Reader *const r = to;
	const Tiff *const t = r->t;
	for (int i = 0; i < count && r->y < t->h; i++, r->y++) {
		uint8_t *const in = r->planes[0].rows;
		const uint8_t *const row = rows + (ptrdiff_t) i * stride;
		for (int x = 0; x < t->part_w; x++) {
			in[t->samples * x] = row[4 * x + 2];
			in[t->samples * x + 1] = row[4 * x + 1];
			in[t->samples * x + 2] = row[4 * x];
			if (t->samples == 4)
				in[4 * x + 3] = row[4 * x + 3];
		}
		const uint8_t *const raw[1] = { in };
		convert_rows(r, raw, 1, r->x, r->y);
		if (t->columns == 1)
			finish_rows(r, r->y + 1);
	}
}

static int
read_webp_part(Reader *r, uint32_t part, int rows)
{
	TiffRows *const data = &r->planes[0];
	const int status = tiff_rows_data(data, part);
	if (status)
		return status;
	WebpFile file;
	if (webp_file(&file, data->in, data->size) || file.frames || file.still.w != r->t->part_w || file.still.h < rows || file.still.h > r->t->part_h)
		return 422;
	return webp_read(data->in, &file.still, take_webp_rows, r);
}

/* A part whose rows are ready at once. Returns 415 if libjpeg has to read it. */
static int
read_jpeg_part(Reader *r, uint32_t part, int rows)
{
	const Tiff *const t = r->t;
	const int left = t->w - r->x, w = t->part_w < left ? t->part_w : left;
	uint8_t *pixels;
	const int status = tiff_jpeg_part(r->img, t, part, rows, &pixels);
	if (status)
		return status;
	for (int y = 0; y < rows; y += BATCH) {
		const int n = rows - y < BATCH ? rows - y : BATCH;
		for (int k = 0; k < n; k++)
			memcpy(place(r, r->x, r->y + y + k), pixels + 4 * (size_t) (y + k) * t->part_w, 4 * (size_t) w);
		if (t->columns == 1)
			finish_rows(r, r->y + y + n);
	}
	free(pixels);
	return 0;
}

static int
read_part(Reader *r, int column, int row)
{
	const Tiff *const t = r->t;
	const uint32_t part = (uint32_t) row * t->columns + column, all = (uint32_t) t->rows * t->columns;
	const int x = column * t->part_w;
	int y = row * t->part_h, left = tiff_part_rows(t, y);
	r->x = x;
	r->y = y;
	if (t->compression == TIFF_WEBP)
		return read_webp_part(r, part, left);
	if (t->compression == TIFF_JPEG) {
		const int status = read_jpeg_part(r, part, left);
		if (status != 415)
			return status;
	}
	for (int i = 0; i < r->plane_count; i++) {
		const int status = tiff_rows_start(&r->planes[i], part + i * all, left);
		r->chained[i] = 0;
		if (status)
			return status;
	}
	while (left) {
		const int n = left < r->batch ? left : r->batch;
		const uint8_t *raw[TIFF_MOST_USED];
		for (int i = 0; i < r->plane_count; i++)
			if (!(raw[i] = tiff_rows_take(&r->planes[i], n)))
				return 422;
		convert_rows(r, raw, n, x, y);
		y += n * t->down_y;
		left -= n;
		if (t->columns == 1)
			finish_rows(r, y < t->h ? y : t->h);
	}
	return 0;
}

static int
read_parts(Reader *r)
{
	const Tiff *const t = r->t;
	for (int row = 0; row < t->rows; row++) {
		for (int column = 0; column < t->columns; column++) {
			const int status = read_part(r, column, row);
			if (status)
				return status;
		}
		if (t->columns > 1) {
			const int end = (row + 1) * t->part_h;
			finish_rows(r, end < t->h ? end : t->h);
		}
	}
	return 0;
}

/* ---- The start ---- */

/* Get the memory for rows. */
static int
start_rows(Reader *r)
{
	const Tiff *const t = r->t;
	const size_t row = tiff_row_bytes(t);
	const int fitting = BATCH_BYTES / row, most = BATCH / t->down_y;
	r->batch = fitting < 1 ? 1 : fitting < most ? fitting : most;
	r->plane_count = t->planar ? tiff_used(t) : 1;
	size_t turned = 0;
	for (int i = 0; i < r->plane_count; i++) {
		const int status = tiff_rows_new(&r->planes[i], t, i, r->batch);
		if (status)
			return status;
		/* This is only possible if they overlap, or if their sizes are missing. */
		turned += r->planes[i].most_data;
		if (turned > t->size)
			return 413;
	}
	/* The samples can be there with their full width and as bytes. */
	const int wide = t->bits > 16 ? 4 : 2, step = tiff_step(t);
	r->line_room = (2 * wide * (size_t) t->part_w * step + row + TIFF_SLACK + 15) & ~15;
	r->line = malloc(r->plane_count * r->line_room);
	if (t->planar)
		r->joined = malloc((size_t) wide * t->part_w * r->plane_count + TIFF_SLACK);
	if (t->columns > 1)
		r->tile_row = malloc(4 * ((size_t) t->part_w + 16));
	if (t->compression == TIFF_PIXAR)
		tiff_pixar_table(t, r->pixar);
	return r->line && (!t->planar || r->joined) && (t->columns == 1 || r->tile_row) ? 0 : 413;
}

/* Is this kind of picture often drawn, and not a photo? */
static int
is_drawn(const Tiff *t)
{
	return t->colors == TIFF_PALETTE || t->bits < 8;
}

/* For these kinds, all pixels decide about the kernel if there is memory for them. */
static int
is_mixed(const Tiff *t)
{
	const int colors = t->colors == TIFF_GRAY ? 1 : 3;
	return is_drawn(t) || t->tiled || t->planar || (t->colors != TIFF_GRAY && t->colors != TIFF_RGB) || t->jpeg_ycc ||
		t->samples > colors + 1;
}

/* Get the memory for pixels. */
static int
start_pixels(Reader *r)
{
	const Tiff *const t = r->t;
	Image *const img = r->img;
	size_t rows = t->h;
	r->whole = (!img->resized && t->orientation == 1) || (is_mixed(t) && t->w * t->h <= MOST_WHOLE_PIXELS);
	if (!r->whole) {
		if (is_drawn(t))
			img->kernel = KERNEL_AREA;
		const int status = prepare(img, t->w, t->h, t->orientation, t->alpha != TIFF_OPAQUE);
		if (status)
			return status;
		if (t->columns == 1)
			rows = BATCH;
		else if (t->part_h < t->h)
			rows = t->part_h;
		if (t->w * rows > MOST_BAND)
			return 413;
	}
	/* The conversion writes behind the last row. */
	r->out = img->scratch = malloc(4 * (t->w * rows + 16));
	return r->out ? 0 : 413;
}

static int
read_picture(Image *img, Tiff *t)
{
	uint8_t *file = NULL;
	int status;
	if (t->compression == TIFF_OLD_JPEG) {
		size_t size;
		if ((status = tiff_join_old_jpeg(t, &file, &size)))
			return status;
		t->joined = file;
		t->joined_size = size;
	}
	if (t->compression == TIFF_JPEG || t->joined) {
		status = tiff_jpeg_picture(img, t);
		if (status != 415) {
			free(file);
			return status;
		}
	}
	Reader *const r = calloc(1, sizeof(Reader));
	status = 413;
	if (r) {
		r->t = t;
		r->img = img;
		if (!(status = tiff_pixels_start(&r->pixels, t)) && !(status = start_pixels(r)) && !(status = start_rows(r)))
			status = read_parts(r);
		for (int i = 0; i < r->plane_count; i++)
			tiff_rows_free(&r->planes[i]);
		free(r->line);
		free(r->joined);
		free(r->tile_row);
		if (!status && r->whole)
			status = from_pixels(img, t->w, t->h, t->orientation, t->alpha != TIFF_OPAQUE);
	}
	free(r);
	free(file);
	return status;
}

int
decode_tiff(Image *img)
{
	Tiff t;
	int status = tiff_tags(&t, img->src, img->len);
	if (status)
		return status;
	img->general = 1;
	img->transpose = t.orientation >= 5;
	if (dimensions_limit(img, t.w, t.h, MOST_PNG_PIXELS))
		return 413;
	/* The largest ones are only for small results, like PNG files. */
	if (t.w * t.h > MOST_PIXELS && (t.orientation > 1 || larger(t.w, t.h) > 4096 || larger(img->width, img->height) > 1024))
		return 413;
	const uint64_t raw = (uint64_t) tiff_row_bytes(&t) * ((t.h + t.down_y - 1) / t.down_y) * t.columns * (t.planar ? tiff_used(&t) : 1);
	if ((uint64_t) t.rows * t.columns > MOST_PARTS || raw > MOST_RAW)
		return 413;
	if (t.profile.count && (status = save_profile(img, t.file + t.profile.at, t.profile.count)))
		return status;
	return read_picture(img, &t);
}

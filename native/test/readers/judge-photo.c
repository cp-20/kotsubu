/* What the reader of JPEG files has between a file and its result, for judge.mjs: its samples, and
 * the pixels or smaller planes that come from them. This runs the reader's own code and looks at some
 * of its calls. It says nothing about files that are left to libjpeg. */
#include <emscripten.h>
#include "../../jpeg-pixels.h"
#include "../../planes.h"
#include "../../resize.h"
#include "judge.h"

typedef struct JpegReader JpegReader;
static void see_samples(const JpegReader *r);
static void see_rows(const JpegReader *r, int i, const uint8_t *rows, size_t stride, int first, int end);
static void see_pixels(const JpegReader *r, const uint8_t *rows, size_t stride, int n);
#define color_row(out, y, u, v, n) (see_samples(r), color_row(out, y, u, v, n))
#define interleave_row(out, red, green, blue, n) (see_samples(r), interleave_row(out, red, green, blue, n))
#define plane_rows(p, rows, stride, first, end) (see_rows(r, i, rows, stride, first, end), plane_rows(p, rows, stride, first, end))
#define resize_rows(f, rows, stride, n, out) (see_pixels(r, rows, stride, n), resize_rows(f, rows, stride, n, out))
#include "../../jpeg-reader.c"

static struct {
	uint8_t *samples[4];           /* of each component, without what is behind the picture */
	uint8_t *pixels;               /* before a reduction */
} seen;

static void
see_rows(const JpegReader *r, int i, const uint8_t *rows, size_t stride, int first, int end)
{
	const Component *const c = &r->component[i];
	if (!seen.samples[i])
		seen.samples[i] = calloc(c->height, c->width);
	for (int y = first; y < end; y++)
		memcpy(seen.samples[i] + y * c->width, rows + (y - first) * stride, c->width);
}

/* Those of the current MCUs */
static void
see_samples(const JpegReader *r)
{
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		const int lines = c->v << c->scale, first = r->row * lines;
		see_rows(r, i, sample_row(r, c, 1), c->sample_stride, first, first + lines < c->height ? first + lines : c->height);
	}
}

static void
see_pixels(const JpegReader *r, const uint8_t *rows, size_t stride, int n)
{
	if (!seen.pixels)
		seen.pixels = calloc(r->out_h, 4 * r->out_w);
	for (int y = 0; y < n; y++)
		memcpy(seen.pixels + (r->rows + y) * 4 * r->out_w, rows + y * stride, 4 * r->out_w);
}

/* ---- What the reader needs from codecs.c ---- */

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	(void) img, (void) profile, (void) size;
	return 0;
}

/* The size of the result is known. */
int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	(void) w, (void) h, (void) pixels;
	img->width = img->transpose ? img->bound_h : img->bound_w;
	img->height = img->transpose ? img->bound_w : img->bound_h;
	return 0;
}

static void
turn(Image *img, int orientation)
{
	img->width = orientation >= 5 ? img->bound_w : img->width;
	img->height = orientation >= 5 ? img->bound_h : img->height;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	if (w != img->width || h != img->height || orientation != 1 || img->pad_x || img->pad_y)
		img->filter = resize_new(w, h, img->width, img->height, orientation, alpha, img->pad_x, img->pad_y, KERNEL_LANCZOS);
	turn(img, orientation);
	img->frame = malloc((size_t) 4 * img->width * img->height);
	return 0;
}

int
prepare_planes(Image *img, int orientation)
{
	turn(img, orientation);
	img->planes = malloc(planes_bytes(img));
	return 0;
}

/* ---- The pictures between ---- */

static void
put_picture(Block *b, const uint8_t *bgra, int w, int h)
{
	put_number(b, w);
	put_number(b, h);
	for (int i = 0; i < w * h; i++)
		put(b, (const uint8_t[]) { bgra[4 * i + 2], bgra[4 * i + 1], bgra[4 * i], bgra[4 * i + 3] }, 4);
}

static void
put_plane(Block *b, const uint8_t *p, int stride, int w, int h)
{
	put_number(b, w);
	put_number(b, h);
	for (int y = 0; y < h; y++)
		put(b, p + y * stride, w);
}

/* Brightness and both colors in complete squares with these sides. The last column and row go on. */
static void
put_planes(Block *b, const Image *img, int side, int color_side)
{
	const uint32_t all = planes_bytes(img), color = img->whole_colors ? all / 3 : all / 6;
	const int stride = ROUND_UP(img->width, 16);
	for (int i = 0; i < 3; i++) {
		const int half = i && !img->whole_colors, multiple = i ? color_side : side;
		put_plane(b, img->planes + (i ? all - (3 - i) * color : 0), stride >> half,
			ROUND_UP((img->width + half) >> half, multiple), ROUND_UP((img->height + half) >> half, multiple));
	}
}

static void
put_axis(Block *b, Lanczos axis)
{
	Pair *table;
	const int pairs = lanczos_table(&axis, &table);
	put_table(b, table, pairs, axis.from, axis.to);
	free(table);
}

/* A plane doesn't keep how it reduces columns in a table like that for rows. If the result is mirrored,
 * they are the other way round. */
static void
put_reduction(Block *b, const Plane *p, int flip)
{
	put_number(b, LANCZOS);
	if (p->copy) {
		for (int k = 0; k < 2; k++) {
			const int n = k ? p->h : p->w;
			put_number(b, n);
			for (int i = 0; i < n; i++) {
				put_number(b, i);
				put_number(b, 1);
				put_number(b, 1 << 14);
			}
		}
		return;
	}
	const int room = p->from + 8 * p->vectors;
	int32_t *const row = malloc(sizeof(*row) * room);
	put_number(b, p->w);
	for (int i = 0; i < p->w; i++) {
		const int to = flip ? p->w - 1 - i : i;
		memset(row, 0, sizeof(*row) * room);
		for (int k = 0; k < 8 * p->vectors; k++)
			row[p->offsets[to] / 2 + k] += p->weights[8 * p->vectors * to + k];
		put_weights(b, row, room);
	}
	free(row);
	put_table(b, p->rows, p->row_pairs, p->down.from, p->h);
}

/* Everything between a file and a result of this size: how many samples there are, all of them, the pixels, the
 * weights, and the smaller picture. The first number says whether these are planes. Then the planes for which the
 * levels of the result stand follow, because they are the same. Returns NULL if the file is left to libjpeg. */
EMSCRIPTEN_KEEPALIVE uint8_t *
photo(uint8_t *file, int size, int target, int quality, int w, int h)
{
	Image img = { .src = file, .len = size, .bound_w = w, .bound_h = h, .target = target,
		.lossless = quality == 100 && target == WEBP_OUT, .whole_colors = quality >= 90 && target != WEBP_OUT };
	memset(&seen, 0, sizeof(seen));
	JpegReader *const r = jpeg_reader_new();
	Block b = { 0 };
	if (!r || jpeg_reader_push(r, &img, 1))
		return NULL;
	put_number(&b, img.planes != NULL);
	put_number(&b, r->component[0].size);
	put_number(&b, r->components);
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		put_number(&b, c->size);
		put_number(&b, r->progressive && !last_bits_matter(r, i));
		put_number(&b, 1);
		put_number(&b, c->width);
		put_number(&b, c->height);
		for (int k = 0; k < c->width * c->height; k++)
			put(&b, (const uint8_t[]) { seen.samples[i][k], 0 }, 2);
	}
	put_number(&b, 1);
	if (img.planes) {
		const int orientation = r->orientation >= 1 && r->orientation <= 8 ? r->orientation : 1;
		put_number(&b, 0);
		put_number(&b, r->components);
		for (int i = 0; i < r->components; i++)
			put_reduction(&b, r->plane[i], 0x18c >> orientation & 1);
		put_number(&b, 1);
		put_number(&b, 1);
		put_planes(&b, &img, 1, 1);
		put_number(&b, 1);
		put_number(&b, 3);
		put_planes(&b, &img, target == WEBP_OUT ? 16 : 8, 8);
	}
	else {
		put_number(&b, 1);
		put_picture(&b, img.filter ? seen.pixels : img.frame, r->out_w, r->out_h);
		const int across = img.transpose ? h : w, down = img.transpose ? w : h, smaller = r->out_w != across || r->out_h != down || img.pad_x || img.pad_y;
		put_number(&b, smaller);
		if (smaller) {
			put_number(&b, LANCZOS);
			put_axis(&b, lanczos_axis(r->out_w, across, 8 * r->out_w - img.pad_x, 8 * across, 0, 1 << 14));
			put_axis(&b, lanczos_axis(r->out_h, down, 8 * r->out_h - img.pad_y, 8 * down, 0, 1 << 14));
		}
		put_number(&b, 1);
		put_number(&b, 0);
		put_picture(&b, img.frame, w, h);
	}
	resize_free(img.filter);
	free(img.frame);
	free(img.planes);
	jpeg_reader_free(r);
	for (int i = 0; i < 4; i++)
		free(seen.samples[i]);
	free(seen.pixels);
	return finish_block(&b);
}

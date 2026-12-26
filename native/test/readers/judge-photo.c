/* What the reader of JPEG files has between a file and its result, for judge.mjs: its samples, and
 * the pixels or smaller planes that come from them. This runs the reader's own code and looks at some
 * of its calls. */
#include <emscripten.h>
#include "../../jpeg-pixels.h"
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
/* The function for samples with 16 bits is defined between the reader's own ones. So its first
 * parameter tells whether this is the definition, which gets another name, or a call. */
#define finish_deep(first, y, out) DEEP_##first, y, out)
#define DEEP_const finish_seen(const
#define DEEP_r see_deep(r
static void see_deep(const JpegReader *r, int y, uint8_t *out);
#include "../../jpeg-reader.c"

static struct {
	uint16_t *samples[4];           /* of each component, without what is behind the picture */
	uint8_t *pixels;               /* before a reduction */
} seen;

static void
see_rows(const JpegReader *r, int i, const uint8_t *rows, size_t stride, int first, int end)
{
	const Component *const c = &r->component[i];
	if (!seen.samples[i])
		seen.samples[i] = calloc(c->height, sizeof(uint16_t) * c->width);
	for (int y = first; y < end; y++)
		for (int x = 0; x < c->width; x++) {
			const uint8_t *const row = rows + (y - first) * stride;
			seen.samples[i][y * c->width + x] = r->deep ? ((const uint16_t *) row)[x] : row[x];
		}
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
see_deep(const JpegReader *r, int y, uint8_t *out)
{
	see_samples(r);
	finish_seen(r, y, out);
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
put_picture(Evidence *b, const uint8_t *bgra, int w, int h)
{
	put_number(b, w);
	put_number(b, h);
	for (int i = 0; i < w * h; i++)
		put(b, (const uint8_t[]) { bgra[4 * i + 2], bgra[4 * i + 1], bgra[4 * i], bgra[4 * i + 3] }, 4);
}

static void
put_axis(Evidence *b, Lanczos axis)
{
	Pair *table;
	const int pairs = lanczos_table(&axis, &table);
	put_table(b, table, pairs, axis.from, axis.to);
	free(table);
}

/* From judge-jpeg.c */
void plane_behind(const uint8_t *plane, int stride, int across, int down, int quality, uint8_t *behind);

/* How far a JPEG file goes behind white and black, as one more plane */
static void
put_behind(Evidence *b, const uint8_t *planes, int w, int h, int quality)
{
	const int across = (w + 7) & ~7, down = (h + 7) & ~7;
	uint8_t *const behind = malloc((size_t) across * down);
	plane_behind(planes, (w + 15) & ~15, across, down, quality, behind);
	put_number(b, across);
	put_number(b, down);
	put(b, behind, (size_t) across * down);
	free(behind);
}

/* Everything between a file and a result of this size: how many samples there are, all of them, the pixels, the
 * weights, and the smaller picture. The first number says whether these are planes. Then the planes for which the
 * levels of the result stand follow, because they are the same, but not if it is `exact` and has none. Returns NULL
 * if the reader refuses the file. */
EMSCRIPTEN_KEEPALIVE uint8_t *
photo(uint8_t *file, int size, int target, int quality, int w, int h, int exact)
{
	Image img = { .src = file, .len = size, .bound_w = w, .bound_h = h, .target = target,
		.lossless = quality == 100 && target == WEBP_OUT, .whole_colors = quality >= 90 && target != WEBP_OUT };
	memset(&seen, 0, sizeof(seen));
	JpegReader *const r = jpeg_reader_new();
	Evidence b = { 0 };
	if (!r || jpeg_reader_push(r, &img, 1))
		return NULL;
	put_number(&b, img.planes != NULL);
	put_number(&b, r->component[0].size * r->component[0].h * SAMPLE_SPAN / (r->component[0].horizontal * r->most_h));
	put_number(&b, r->components);
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		put_number(&b, c->size);
		put_number(&b, r->progressive && !last_bits_matter(r, i));
		put_number(&b, !r->deep || (2 * c->horizontal >= SAMPLE_SPAN && 2 * c->vertical >= SAMPLE_SPAN));
		put_number(&b, c->width);
		put_number(&b, c->height);
		for (int k = 0; k < c->width * c->height; k++)
			put(&b, (const uint8_t[]) { seen.samples[i][k], seen.samples[i][k] >> 8 }, 2);
	}
	put_number(&b, 1);
	if (img.planes) {
		put_number(&b, 0);
		put_number(&b, r->components);
		for (int i = 0; i < r->components; i++)
			put_reduction(&b, r->plane[i]);
		put_number(&b, 1);
		put_number(&b, 1);
		put_planes(&b, img.planes, w, h, img.whole_colors, 1, 1);
		put_number(&b, 1);
		put_number(&b, exact ? 0 : target == WEBP_OUT ? 3 : 4);
		if (!exact)
			put_planes(&b, img.planes, w, h, img.whole_colors, target == WEBP_OUT ? 16 : 8, 8);
		if (!exact && target != WEBP_OUT)
			put_behind(&b, img.planes, w, h, quality);
	}
	else {
		put_number(&b, 1);
		put_picture(&b, img.filter ? seen.pixels : img.frame, r->out_w, r->out_h);
		const int across = img.transpose ? h : w, down = img.transpose ? w : h, smaller = r->out_w != across || r->out_h != down || img.pad_x || img.pad_y;
		put_number(&b, smaller);
		if (smaller) {
			put_number(&b, LANCZOS);
			const PixelBlock block = resize_block(r->out_w, r->out_h, across, down);
			put_axis(&b, blocks_axis(r->out_w, across, img.pad_x, block.w, LANCZOS_ONE));
			put_axis(&b, blocks_axis(r->out_h, down, img.pad_y, block.h, LANCZOS_ONE));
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

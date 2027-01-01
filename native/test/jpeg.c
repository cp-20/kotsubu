/* jpeg-reader.c against libjpeg-turbo: random files with every feature that
 * the encoder has, some of them damaged */
#include "check.h"

/* New memory has something in it, which must not matter. */
static uint8_t old_byte;

static void *
old_memory(void *p, size_t size)
{
	return p ? memset(p, old_byte, size) : p;
}

#define malloc(size) ({ const size_t size_ = size; old_memory(malloc(size_), size_); })
#define aligned_alloc(n, size) ({ const size_t size_ = size; old_memory(aligned_alloc(n, size_), size_); })
#define LANE_LIMITS
#include "../jpeg-lanes.h"
#include "../jpeg-pixels.h"
#include "../planes.h"
#include "keep.h"

/* The reader hands its coefficients and samples to these functions. The test
 * looks at both on the way. */
static void see_blocks(const void *component, const int16_t *row, int block);
static void see_row(const uint8_t *const samples[3], int n);
static void see_pixels(const uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v, int n);
static void see_interleaved(const uint8_t *out, const uint8_t *r, const uint8_t *g, const uint8_t *b, int n);
static void see_ink(uint8_t *out, const uint8_t *black, int n, int colors, int blacks);
static void see_plane(const Plane *p, const uint8_t *rows, size_t stride, int first, int end);
#define inverse_1(in, quant, n, out) (see_blocks(c, in, -1), inverse_1(in, quant, n, out))
#define inverse_2(in, quant, n, out, stride) (see_blocks(c, in, -1), inverse_2(in, quant, n, out, stride))
#define inverse_4(in, quant, n, out, stride) (see_blocks(c, in, -1), inverse_4(in, quant, n, out, stride))
#define inverse_6(in, quant, n, out, stride, folds) (see_blocks(c, in, -1), inverse_6(in, quant, n, out, stride, folds))
#define inverse_8(in, quant, out, stride, most) (see_blocks(c, in, x), inverse_8(in, quant, out, stride, most))
#define color_row(out, y, u, v, n) \
	(see_row((const uint8_t *const[]) { y, u, v }, n), color_row(out, y, u, v, n), see_pixels(out, y, u, v, n))
#define interleave_row(out, r, g, b, n) \
	(see_row((const uint8_t *const[]) { r, g, b }, n), interleave_row(out, r, g, b, n), see_interleaved(out, r, g, b, n))
#define ink_row(out, black, n, colors, blacks) see_ink(out, black, n, colors, blacks)
#define plane_rows(p, rows, stride, first, end) (see_plane(p, rows, stride, first, end), plane_rows(p, rows, stride, first, end))
static long lane_calls, lane_mcus;
static int see_lanes(int found, uint32_t bit, int restart);
#define lanes_next(data, size) ({ const uint32_t bit_ = lanes.start & 7; const int restart_ = lanes.restart; lanes.pieces = 0; \
	see_lanes(lanes_next(data, size), bit_, restart_); })
#include "../jpeg-reader.c"
#define JPEG_INTERNALS
#include <jpeglib.h>
#include <jerror.h>
#include <setjmp.h>

/* ---- What the reader needs from codecs.c ---- */

int
exif_orientation(const uint8_t *p, size_t n)
{
	return n > 6 && p[6] >= 1 && p[6] <= 8 ? p[6] : 1;
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	(void) out;
	for (int i = 0; i < count; i++)
		memcpy(f->line + (size_t) 4 * f->w * f->fed++, rows + i * stride, 4 * f->w);
}

void
resize_free(Filter *f)
{
	if (f)
		free(f->line);
	free(f);
}

/* The sum of all bytes of the last profile, and 1 */
static int profile_sum;

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	(void) img;
	profile_sum = 1;
	for (size_t i = 0; i < size; i++)
		profile_sum += profile[i];
	return 0;
}

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w > MOST_SAMPLES || h > MOST_SAMPLES || w * h > pixels)
		return 413;
	img->width = smaller(img->bound_w, w);
	img->height = smaller(img->bound_h, h);
	img->part = (Rect) { 0, 0, w, h };
	return 0;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	(void) alpha;
	img->frame = malloc((size_t) w * h * 4);
	/* Some pictures need no filter. */
	if (w == img->width && h == img->height && orientation == 1 && some(2))
		return 0;
	img->filter = malloc(sizeof(Filter));
	/* All pixels, instead of a new row */
	*img->filter = (Filter) { .w = w, .h = h, .line = malloc((size_t) w * h * 4) };
	return 0;
}

static size_t
size_of_planes(const Image *img)
{
	const size_t size = (size_t) vp8_stride(img->width) * vp8_rows(img->height);
	return img->whole_colors ? 3 * size : 3 * size / 2;
}

int
prepare_planes(Image *img, int orientation)
{
	if (orientation >= 5) {
		const int w = img->width;
		img->width = img->height;
		img->height = w;
	}
	img->planes = malloc(size_of_planes(img));
	return 0;
}

/* ---- libjpeg-turbo ---- */

typedef struct {
	struct jpeg_error_mgr manager;
	jmp_buf stop;
} Errors;

/* The coefficients of a file, and what they mean */
typedef struct {
	int fine;                      /* no complaints */
	int components, w, h;
	int most_h, most_v;            /* largest sampling factors */
	int most;                      /* the largest sample */
	uint16_t *lossless;            /* all samples of such a file instead */
	J_COLOR_SPACE space;
	int adobe;
	struct {
		int w, h;                  /* in blocks */
		int across, down;          /* sampling factors */
		JCOEF *blocks;
		uint16_t quant[64];
	} component[4];
} Reference;

/* The last complaint */
static char complaint[JMSG_LENGTH_MAX];

static void
give_up(j_common_ptr c)
{
	c->err->format_message(c, complaint);
	longjmp(((Errors *) c->err)->stop, 1);
}

static void
hear(j_common_ptr c, int level)
{
	if (level >= 0)
		return;
	/* These are harmless: the picture has all that it needs. */
	switch (c->err->msg_code) {
	case JWRN_BOGUS_ICC:
	case JWRN_JFIF_MAJOR:
	case JWRN_ADOBE_XFORM:
	case JWRN_NOT_SEQUENTIAL:
	case JWRN_EXTRANEOUS_DATA:
		return;
	}
	give_up(c);
}

static void
start_errors(Errors *e)
{
	jpeg_std_error(&e->manager);
	e->manager.error_exit = give_up;
	e->manager.emit_message = hear;
}

/* The block that deep_sample_at() has looked at. The next file can have another one at its place. */
static struct {
	const JCOEF *block;
	int n;
	uint64_t shortened;
	uint16_t samples[64];
} transformed;

static void
drop_reference(Reference *r)
{
	transformed.block = NULL;
	for (int i = 0; i < 4; i++)
		free(r->component[i].blocks);
	free(r->lossless);
	memset(r, 0, sizeof(*r));
}

/* libjpeg repeats samples of lossless files if there are fewer of them. */
static void
read_lossless(Reference *r, struct jpeg_decompress_struct *c)
{
	const size_t row = (size_t) c->image_width * c->num_components;
	uint16_t *const samples = r->lossless = malloc(row * c->image_height * sizeof(*samples));
	c->out_color_space = c->jpeg_color_space;
	jpeg_start_decompress(c);
	while (c->output_scanline < c->image_height) {
		uint16_t *const out = samples + row * c->output_scanline;
		if (c->data_precision > 12)
			jpeg16_read_scanlines(c, &(J16SAMPROW) { out }, 1);
		else if (c->data_precision > 8)
			jpeg12_read_scanlines(c, &(J12SAMPROW) { (J12SAMPLE *) out }, 1);
		else {
			jpeg_read_scanlines(c, &(JSAMPROW) { (JSAMPLE *) out }, 1);
			for (size_t i = row; i--;)
				out[i] = ((const uint8_t *) out)[i];
		}
	}
}

static void
read_reference(Reference *r, const uint8_t *file, size_t size)
{
	memset(r, 0, sizeof(*r));
	Errors errors;
	struct jpeg_decompress_struct c;
	start_errors(&errors);
	c.err = &errors.manager;
	if (setjmp(errors.stop)) {
		jpeg_destroy_decompress(&c);
		return;
	}
	jpeg_create_decompress(&c);
	jpeg_mem_src(&c, file, size);
	jpeg_read_header(&c, TRUE);
	if (c.num_components > 4 || c.num_components == 2)
		give_up((j_common_ptr) &c);
	jvirt_barray_ptr *arrays = NULL;
	if (c.master->lossless)
		read_lossless(r, &c);
	else
		arrays = jpeg_read_coefficients(&c);
	r->components = c.num_components;
	r->most_h = c.max_h_samp_factor;
	r->most_v = c.max_v_samp_factor;
	r->w = c.image_width;
	r->h = c.image_height;
	r->most = (1 << c.data_precision) - 1;
	r->space = c.jpeg_color_space;
	r->adobe = c.saw_Adobe_marker;
	for (int i = 0; arrays && i < r->components; i++) {
		const jpeg_component_info *const info = &c.comp_info[i];
		r->component[i].across = info->h_samp_factor;
		r->component[i].down = info->v_samp_factor;
		const int w = info->width_in_blocks, h = info->height_in_blocks;
		r->component[i].w = w;
		r->component[i].h = h;
		r->component[i].blocks = malloc((size_t) w * h * sizeof(JBLOCK));
		for (int y = 0; y < h; y++)
			memcpy(r->component[i].blocks + 64 * w * y,
				c.mem->access_virt_barray((j_common_ptr) &c, arrays[i], y, 1, FALSE)[0], w * sizeof(JBLOCK));
		/* A component without a scan is gray. */
		for (int k = 0; info->quant_table && k < 64; k++)
			r->component[i].quant[k] = info->quant_table->quantval[k];
	}
	jpeg_finish_decompress(&c);
	r->fine = 1;
	jpeg_destroy_decompress(&c);
}

/* ---- The look inside ---- */

static struct {
	const Reference *want;
	const JpegReader *reader;
	const uint8_t *file;
	size_t size;
	int exact;                     /* compare samples, not only coefficients */
	int deep;                      /* compare pixels, see compare_deep() */
	int lossless;                  /* the result */
	int known;                     /* `shortened` is set */
	uint64_t shortened[4];
	double *model[4];
	int rows[4];                   /* of blocks so far */
	int y;                         /* the next row of the picture */
	long wrong;
} view;

static Error errors, file_errors;     /* of samples, and the averages of files */

/* The marker behind this one and its segment */
static size_t
next_segment(const uint8_t *p, size_t at, size_t size)
{
	const int scan = p[at + 1] == 0xda;
	at += p[at + 1] == 0xff ? 1 : p[at + 1] == 1 ? 2 : 2 + read16(p + at + 2);
	return scan || at + 1 >= size || p[at] != 0xff || (p[at + 1] & 0xf8) == 0xd0 || !p[at + 1] ? skip_scan(p, smaller(at, size), size) : at;
}

/* Lossy results may do without the scans which have the last bits, if the
 * quantization steps are small. The transform keeps the sum of all squares, so
 * the squared errors of samples have a mean of up to 2 in every block then.
 * Find out which coefficients have such a scan. */
static void
find_shortened(void)
{
	const JpegReader *const r = view.reader;
	const uint8_t *const p = view.file;
	int squares[4] = { 0 };
	for (int i = 0; i < view.want->components; i++)
		for (int k = 1; k < 64; k++) {
			const int step = smaller(view.want->component[i].quant[k], 1000), n = 1 << r->component[i].scale;
			if (k / 8 < n && k % 8 < n)
				squares[i] += step * step;
		}
	for (size_t at = skip_scan(p, 2, view.size); r->progressive && at + 12 < view.size && p[at] == 0xff && p[at + 1] != 0xd9; at = next_segment(p, at, view.size)) {
		const uint8_t *const scan = p + at + 4;
		for (int i = 0; p[at + 1] == 0xda && i < r->components; i++)
			if (scan[0] == 1 && scan[1] == r->component[i].id && scan[5] >> 4 == 1 && !view.lossless && squares[i] <= 128)
				for (int k = scan[3]; k && k <= scan[4] && k < 64; k++)
					view.shortened[i] |= (uint64_t) 1 << zigzag[k];
	}
	view.known = 1;
}

static int
coefficient(int component, const JCOEF *block, int k)
{
	return view.shortened[component] >> k & 1 ? block[k] / 2 * 2 : block[k];
}

/* The coefficients for a row of blocks, or for one block of it */
static void
see_blocks(const void *component, const int16_t *row, int block)
{
	const Component *const c = component;
	if (!view.reader)
		return;
	const int i = c - view.reader->component, y = view.rows[i], n = 1 << c->scale;
	if (!view.known)
		find_shortened();
	if (block < 0 || block == c->across - 1)
		view.rows[i]++;
	if (y >= view.want->component[i].h) {
		view.wrong++;
		return;
	}
	/* Without a scan, there can be anything in the memory. Steps of 0 make it gray. */
	if (!c->seen) {
		for (int k = 0; k < 64; k++)
			view.wrong += c->quant[k] != 0;
		return;
	}
	const int16_t *const start = block < 0 ? row : row - 64 * block;
	for (int x = block < 0 ? 0 : block; x < (block < 0 ? c->across : block + 1); x++) {
		const int16_t *const got = start + n * n * x;
		const JCOEF *const want = view.want->component[i].blocks + 64 * (view.want->component[i].w * y + x);
		for (int k = 0; k < 64; k++)
			if (k / 8 < n && k % 8 < n)
				view.wrong += got[k % 8 * n + k / 8] != coefficient(i, want, k);
	}
}

/* Wave u with n samples, at sample x, for squares of samples with the same sum as the strengths */
static double
even_wave(int u, int x, int n)
{
	return sqrt((u ? 2. : 1.) / n) * cos((2 * x + 1) * u * M_PI / (2 * n));
}

/* With 6 of 8 waves: if a block becomes five pixels, wave 6 looks like some of these. */
static double
six_wave(int u, int x, int folds)
{
	return u < 6 ? even_wave(u, x, 6) : u == 6 && folds ? -0.063 * even_wave(0, x, 6) - 0.1 * even_wave(2, x, 6) - 0.267 * even_wave(4, x, 6) : 0;
}

/* The samples of a component by the definition of the transform. Only the
 * lowest frequencies count for a reduced picture. */
static void
build_model(int i)
{
	const Component *const c = &view.reader->component[i];
	const int n = c->size, w = c->width, h = c->height, blocks = view.want->component[i].w;
	double *const out = view.model[i] = malloc((size_t) w * h * sizeof(double));
	const int waves = 1 << c->scale;
	double wide[8][8], high[8][8];
	for (int k = 0; k < waves; k++)
		for (int x = 0; x < n; x++) {
			wide[k][x] = n == 6 ? six_wave(k, x, c->folds & FOLD_ACROSS) : even_wave(k, x, n);
			high[k][x] = n == 6 ? six_wave(k, x, c->folds & FOLD_DOWN) : even_wave(k, x, n);
		}
	for (int top = 0; top < h; top += n)
		for (int left = 0; left < w; left += n) {
			const JCOEF *const block = view.want->component[i].blocks + 64 * (top / n * blocks + left / n);
			double rows[8][8] = { 0 };
			for (int v = 0; v < waves; v++)
				for (int x = 0; x < n; x++)
					for (int u = 0; u < waves; u++)
						rows[v][x] += coefficient(i, block, 8 * v + u) * view.want->component[i].quant[8 * v + u] * wide[u][x];
			for (int y = 0; y < n && top + y < h; y++)
				for (int x = 0; x < n && left + x < w; x++) {
					double sum = 0;
					for (int v = 0; v < waves; v++)
						sum += rows[v][x] * high[v][y];
					out[(top + y) * w + left + x] = fmin(fmax(128 + sum * n / 8, 0), 255);
				}
		}
}

static double
sample(int i, int x, int y)
{
	const Component *const c = &view.reader->component[i];
	if (!view.model[i])
		build_model(i);
	x = x < 0 ? 0 : smaller(x, c->width - 1);
	y = y < 0 ? 0 : smaller(y, c->height - 1);
	return view.model[i][y * c->width + x];
}

/* How far a sample may be from the exact one. All sums for 6 x 6 samples have 16 bits, so they are rounded more often. */
static double
limit_for(int n)
{
	return n == 6 ? 1.25 : 1;
}

/* A mean of several samples is rounded once more. */
static void
compare_sample(int got, double want, int mean, int n)
{
	view.wrong += add_error(&errors, got - want) >= (mean ? 1.5 : limit_for(n));
}

/* A row before it becomes pixels. Colors with half the samples are
 * interpolated: three quarters come from the nearest one. */
static void
see_component(const uint8_t *samples, int i, int y, int n)
{
	const Component *const list = view.reader->component;
	const int wide = list[i].h * list[i].size < list[0].h * list[0].size, tall = list[i].v * list[i].size < list[0].v * list[0].size;
	for (int x = 0; view.exact && x < n; x++) {
		const int u = x >> wide, v = y >> tall, next_u = u + wide * (x & 1 ? 1 : -1), next_v = v + tall * (y & 1 ? 1 : -1);
		compare_sample(samples[x], (9 * sample(i, u, v) + 3 * sample(i, next_u, v) + 3 * sample(i, u, next_v) + sample(i, next_u, next_v)) / 16, wide || tall, list[i].size);
	}
}

static void
see_row(const uint8_t *const samples[3], int n)
{
	for (int i = 0; i < 3 && samples[i]; i++)
		see_component(samples[i], i, view.y, n);
	view.y++;
}

static int
is_level(int got, int want)
{
	return got == (want < 0 ? 0 : smaller(want, 255));
}

/* They must be exactly those of libjpeg, which has these factors. */
static void
see_pixels(const uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v, int n)
{
	for (int x = 0; x < n; x++, out += 4) {
		const int cb = u ? u[x] - 128 : 0, cr = u ? v[x] - 128 : 0;
		view.wrong += !is_level(out[0], y[x] + ((116130 * cb + 32768) >> 16)) ||
			!is_level(out[1], y[x] + ((-22554 * cb - 46802 * cr + 32768) >> 16)) ||
			!is_level(out[2], y[x] + ((91881 * cr + 32768) >> 16)) || out[3] != 255;
	}
}

static void
see_interleaved(const uint8_t *out, const uint8_t *r, const uint8_t *g, const uint8_t *b, int n)
{
	view.wrong += view.want->fine && view.want->space != JCS_RGB && view.want->space != JCS_CMYK;
	for (int x = 0; x < n; x++, out += 4)
		view.wrong += out[0] != b[x] || out[1] != g[x] || out[2] != r[x] || out[3] != 255;
}

/* libjpeg turns YCCK into CMYK. In files from Adobe, 255 is no ink. */
static void
see_ink(uint8_t *out, const uint8_t *black, int n, int colors, int blacks)
{
	const int light = view.want->adobe, ycck = view.want->space == JCS_YCCK;
	uint8_t *const before = malloc(4 * n);
	memcpy(before, out, 4 * n);
	(ink_row)(out, black, n, colors, blacks);
	see_component(black, 3, view.y - 1, n);
	for (int x = 0; view.want->fine && x < 4 * n; x++) {
		const int color = ycck ? 255 - before[x] : before[x], k = light ? black[x / 4] : 255 - black[x / 4];
		view.wrong += out[x] != (x % 4 == 3 ? 255 : ((light ? color : 255 - color) * k + 127) / 255);
	}
	free(before);
}

/* All rows which the plane still needs must be there. */
static void
see_plane(const Plane *p, const uint8_t *rows, size_t stride, int first, int end)
{
	int i = 0;
	while (view.reader->plane[i] != p)
		i++;
	view.wrong += plane_next(p) < first;
	for (int y = plane_next(p); view.exact && y < end; y++)
		for (int x = 0; x < view.reader->component[i].width; x++)
			compare_sample(rows[(y - first) * stride + x], sample(i, x, y), 0, view.reader->component[i].size);
}

/* ---- Pictures with more than 8 bits, or with unusual sampling factors ---- */

/* Sample x, y of component i. n: the size of its blocks. Halves can be rounded in another
 * way if columns and rows are exchanged, so they are here, too, like in the reader. */
static int
deep_sample_at(int i, int x, int y, int n)
{
	const JCOEF *const block = view.want->component[i].blocks + 64 * (y / n * view.want->component[i].w + x / n);
	if (transformed.block != block || transformed.n != n || transformed.shortened != view.shortened[i]) {
		int16_t levels[64];
		for (int k = 0; k < 64; k++)
			levels[k % 8 * 8 + k / 8] = coefficient(i, block, k);
		uint16_t steps[64];
		for (int k = 0; k < 64; k++)
			steps[k % 8 * 8 + k / 8] = view.want->component[i].quant[k];
		transformed.block = block;
		transformed.n = n;
		transformed.shortened = view.shortened[i];
		wide_samples(levels, steps, 8, n, view.want->most, transformed.samples);
	}
	return transformed.samples[x % n * n + y % n];
}

/* The sample of component i for a pixel, in whole numbers. Those of colors with half as many
 * are interpolated like in libjpeg. size: samples for a block of 8 x 8 pixels */
static int
deep_value(int i, int x, int y, int size)
{
	const Reference *const r = view.want;
	if (r->lossless)
		return r->lossless[((size_t) y * r->w + x) * r->components + i];
	/* Colors can have larger blocks instead. */
	int across = r->component[i].across, down = r->component[i].down, n = size;
	while (n < 8 && r->most_h % (2 * across) == 0 && r->most_v % (2 * down) == 0) {
		across *= 2;
		down *= 2;
		n *= 2;
	}
	const int w = view.reader->component[i].width, h = view.reader->component[i].height;
	const int u = x * across / r->most_h, v = y * down / r->most_v;
	view.wrong += w != (r->w * size * across + 8 * r->most_h - 1) / (8 * r->most_h) ||
		h != (r->h * size * down + 8 * r->most_v - 1) / (8 * r->most_v);
	const int near = deep_sample_at(i, smaller(u, w - 1), smaller(v, h - 1), n);
	if (r->most_h > 2 * across || r->most_v > 2 * down)
		return near;
	const int wide = r->most_h == 2 * across, tall = r->most_v == 2 * down;
	const int next_u = !wide ? u : x & 1 ? smaller(u + 1, w - 1) : u ? u - 1 : 0;
	const int next_v = !tall ? v : y & 1 ? smaller(v + 1, h - 1) : v ? v - 1 : 0;
	const int beside = deep_sample_at(i, next_u, v, n), above = deep_sample_at(i, u, next_v, n);
	if (wide && tall)
		return (9 * near + 3 * beside + 3 * above + deep_sample_at(i, next_u, next_v, n) + (x & 1 ? 7 : 8)) >> 4;
	return wide ? (3 * near + beside + 1 + (x & 1)) >> 2 : tall ? (3 * near + above + 1 + (y & 1)) >> 2 : near;
}

/* Whether this is the nearest level. Both neighbours of a half are. */
static int
is_nearest(int got, double want)
{
	return fabs(got - fmin(fmax(want, 0), 255)) <= 0.502;
}

/* Their pixels are the nearest ones to the exact color of samples in whole numbers. */
static void
compare_deep(const JpegReader *r, const uint8_t *out)
{
	const Reference *const want = view.want;
	const int size = want->lossless ? 8 : r->lines / r->most_v, count = want->components;
	if (!view.known)
		find_shortened();
	for (int y = 0; y < r->out_h; y++)
		for (int x = 0; x < r->out_w; x++, out += 4) {
			double v[4], unit = 255. / want->most;
			for (int i = 0; i < count; i++)
				v[i] = deep_value(i, x, y, size) * unit;
			if (count == 1)
				v[1] = v[2] = v[0];
			else if (want->space == JCS_YCbCr || want->space == JCS_YCCK) {
				const double light = v[0], middle = (want->most + 1) / 2 * unit, blue = v[1] - middle, red = v[2] - middle;
				v[0] = light + 1.402 * red;
				v[1] = light - 0.114 * 1.772 / 0.587 * blue - 0.299 * 1.402 / 0.587 * red;
				v[2] = light + 1.772 * blue;
			}
			int fine = out[3] == 255;
			for (int i = 0; i < 3; i++) {
				const int got = out[2 - i];
				if (count < 4) {
					fine &= is_nearest(got, v[i]);
					continue;
				}
				/* Inks and black are levels before they are multiplied. */
				const int black = want->adobe ? floor(v[3] + 0.5) : 255 - floor(v[3] + 0.5);
				const double light = (want->space == JCS_YCCK) == want->adobe ? 255 - v[i] : v[i];
				int same = 0;
				for (int level = 0; level < 256; level++)
					same |= is_nearest(level, light) && got == (level * black + 127) / 255;
				fine &= same;
			}
			view.wrong += !fine;
		}
}

/* Read a block of the given part of an MCU, one code after the other. Returns
 * the bit behind it, or 0 if it's wrong. */
static uint32_t
block_behind(uint32_t bit, int part, int *change)
{
	uint32_t e = long_dc(dc_of(part), lane_bits(bit));
	if (!e)
		return 0;
	*change = difference(e, lane_bits(bit));
	bit += e & 63;
	for (int left = 63; left > 0;) {
		if (!(e = slow_code(ac_of(part), lane_bits(bit), 0)))
			return 0;
		bit += e & 63;
		left += STEP_OF(e);
		if (left < 0 && left > STEP_SLOW)
			return 0;
	}
	return bit;
}

/* Whether a marker follows. Less than a byte is left in front of it then, in
 * which there is no MCU. */
static int
marker_follows(uint32_t bit, uint32_t mark)
{
	if (mark == lanes.marks || lanes.mark[mark] * 8 - bit > 7)
		return 0;
	int change;
	uint32_t part = 0;
	while (part < lanes.parts && bit && bit <= lanes.mark[mark] * 8)
		bit = block_behind(bit, part++, &change);
	return part < lanes.parts || !bit || bit > lanes.mark[mark] * 8;
}

/* What the lanes have found has to be what one gets from reading one code
 * after the other, from this bit on, whatever the data is. passed: whether
 * the restart marker in front of it belongs to what was before. */
static int
see_lanes(int found, uint32_t bit, int passed)
{
	const char *wrong = NULL;
	int all = 0;
	uint32_t mark = 0;
	for (const Span *s = lanes.span; found && !wrong && s <= lanes.span + lanes.spans; s++, passed = 0) {
		const int last = s == lanes.span + lanes.spans, restart = last ? lanes.restart : s->restart;
		while (mark < lanes.marks && lanes.mark[mark] * 8 < bit)
			mark++;
		if (passed) {
			if (!restart)
				wrong = "a marker was forgotten";
		}
		else if (restart) {
			if (mark && lanes.mark[mark - 1] * 8 == bit)
				;
			else if (!marker_follows(bit, mark))
				wrong = "there is no marker";
			else
				bit = lanes.mark[mark++] * 8;
			/* In a damaged file, there can be several in a row. The lanes can take them for one. */
			while (mark < lanes.marks && lanes.mark[mark] * 8 == bit)
				mark++;
		}
		if (last) {
			/* This can also be the end of the byte in front of the next marker. */
			if (all != found || (lanes.start != bit && (restart || !marker_follows(bit, mark) || lanes.start != lanes.mark[mark] * 8)))
				wrong = "the end";
			break;
		}
		const uint32_t stop = mark < lanes.marks ? lanes.mark[mark] * 8 : lanes.filled * 8;
		int16_t got[MCU_BLOCKS + 7];
		for (uint32_t i = 0; i < s->left * lanes.parts && !wrong; i++) {
			int change;
			if (bit_of(lane_lists[s->list + i]) != bit)
				wrong = "a block doesn't start here";
			else if (!(bit = block_behind(bit, i % lanes.parts, &change)) || bit > stop)
				wrong = "this is no block";
			else {
				/* It takes whole MCUs. */
				if (i % lanes.parts == 0)
					lanes_changes(s->list + i, lanes.parts, got);
				if (got[i % lanes.parts] != change)
					wrong = "a first coefficient";
			}
		}
		all += s->left;
	}
	for (const LanePiece *a = lanes.piece; a < lanes.piece + lanes.pieces; a++) {
		int i = LANES - 1;
		while (a->list < list_start(i))
			i--;
		if (a->list + a->n >= list_start(i) + lanes_list())
			wrong = "too many blocks";
	}
	if (wrong)
		fail("lanes: %s", wrong);
	lane_calls++;
	lane_mcus += found;
	return found;
}

/* ---- One file ---- */

typedef struct {
	uint8_t *data;
	unsigned long size;
	int w, h;
	int damaged;
	int made_up;                   /* The coefficients don't come from a picture. */
} File;

typedef struct {
	int status, incomplete;
	int arithmetic, deep;          /* see JpegReader */
	uint8_t *data;
	size_t size;
} Result;

static long files, accepted, arithmetic, deep, by_planes, in_bands, sample_files, sizes[9];

/* The result of a valid file has to be the same for any limits of the lanes, and
 * without them. The same goes for the tables with several codes of progressive files. */
static void
choose_limits(int lanes)
{
	table_limits = !lanes ? (TableLimits) { .first = INT32_MAX, .fine = INT32_MAX, .rough = INT32_MAX } : (TableLimits) { .first = some(4) ? 0 : some(300), .fine = some(4) ? 0 : some(300), .rough = some(4) ? 0 : some(300) };
	lane_limits = !lanes ? (LaneLimits) { .blocks = INT32_MAX } : (LaneLimits) {
		.blocks = some(300), .bytes = some(300), .short_blocks = { some(32), some(32) }, .long_blocks = some(4) ? 1 << 20 : 1 + some(60),
		.interval = some(20), .few = some(10), .apart = { some(100), some(100) }, .loss = some(4) ? 1 << 30 : some(1000000),
		.least = LANES + some(200), .share = 4 + some(200), .first = 1 + some(500), .most = 1 + some(some(2) ? LANE_BYTES : 500),
		.list = some(2) ? LANE_BLOCKS : 2 * ROUNDS + some(200), .marks = some(2) ? MOST_MARKS : 1 + some(20),
		.cuts = some(2) ? PIECE_CUTS : 1 + some(5), .pieces = LANES + some(MOST_PIECES - LANES + 1),
	};
}

/* memory: for coefficients, or 0 for the usual limit */
static Result
convert(const uint8_t *file, size_t size, Image img, int lanes, size_t memory)
{
	JpegReader *const r = jpeg_reader_new();
	if (memory)
		r->memory = memory;
	choose_limits(lanes);
	Result out = { 0 };
	view.reader = r;
	view.file = file;
	view.size = size;
	view.known = view.y = 0;
	memset(view.rows, 0, sizeof(view.rows));
	memset(view.shortened, 0, sizeof(view.shortened));
	/* Nothing is behind the file in memory. */
	img.src = malloc(size);
	memcpy(img.src, file, size);
	img.len = size;
	out.status = jpeg_reader_read(r, &img);
	in_bands += r->kept != NULL;
	out.arithmetic = r->arithmetic;
	out.deep = r->scans && r->deep;
	sizes[r->scans ? r->component[0].size : 0]++;
	if (img.planes) {
		by_planes++;
		out.data = img.planes;
		out.size = size_of_planes(&img);
		for (int i = 0; i < r->components; i++)
			out.incomplete |= plane_next(r->plane[i]) != r->component[i].height;
	}
	if (img.filter) {
		out.data = img.filter->line;
		out.size = (size_t) img.filter->w * img.filter->h * 4;
		out.incomplete = img.filter->fed != img.filter->h;
	}
	else if (img.frame) {
		out.data = img.frame;
		out.size = (size_t) img.width * img.height * 4;
		out.incomplete = r->rows != img.height;
		img.frame = NULL;
	}
	if (view.deep && out.deep && !out.status && !out.incomplete)
		compare_deep(r, out.data);
	for (int i = 0; i < 4; i++) {
		free(view.model[i]);
		view.model[i] = NULL;
	}
	free(img.filter);
	free(img.frame);
	free(img.src);
	jpeg_reader_free(r);
	return out;
}

/* The rows of samples for TIFF files, with little memory or the usual one. Returns a status. */
static int
read_sample_rows(JpegReader *r, const uint8_t *file, size_t size, int ycc, uint8_t **out)
{
	*out = NULL;
	int status = jpeg_samples_start(r, file, size, ycc);
	if (status)
		return status;
	const size_t row = (size_t) r->w * r->components;
	*out = malloc(row * r->h);
	for (int y = 0; y < r->h && !status; y++)
		status = jpeg_samples_row(r, file, size, *out + row * y);
	return status;
}

/* Those that the TIFF reader gets are the nearest to the exact ones, or for the fast
 * functions less than 1 away. Interpolation and colors are rounded once more. */
static void
check_sample_rows(const char *name, const File *f, int valid)
{
	const Reference *const want = view.want;
	const int ycc = some(2);
	JpegReader *const r = jpeg_reader_new();
	if (some(3))
		r->memory = 1 + some(1 << 14);
	view.reader = r;
	view.known = 1;
	memset(view.rows, 0, sizeof(view.rows));
	memset(view.shortened, 0, sizeof(view.shortened));
	uint8_t *out;
	const int got = read_sample_rows(r, f->data, f->size, ycc, &out);
	/* So many scans don't fit. */
	if (valid && got && got != 413)
		fail("%s: status %d for samples", name, got);
	int most = 0;
	for (int y = 0; !got && want->fine && y < r->h; y++)
		for (int x = 0; x < r->w; x++) {
			double v[4];
			for (int i = 0; i < r->components; i++)
				v[i] = deep_value(i, x, y, 8) * 255. / want->most;
			const uint8_t *const at = out + ((size_t) y * r->w + x) * r->components;
			if (ycc && r->components == 3) {
				const double light = v[0], middle = (want->most + 1) / 2 * 255. / want->most, blue = v[1] - middle, red = v[2] - middle;
				v[0] = light + 1.402 * red;
				v[1] = light - 0.114 * 1.772 / 0.587 * blue - 0.299 * 1.402 / 0.587 * red;
				v[2] = light + 1.772 * blue;
			}
			for (int i = 0; i < r->components; i++)
				if (r->deep ? !is_nearest(at[i], v[i]) : fabs(at[i] - fmin(fmax(v[i], 0), 255)) > (ycc ? 4.5 : 1.5))
					most = larger(most, 1 + abs(at[i] - (int) v[i]));
		}
	if (most)
		fail("%s: a sample is %d away", name, most - 1);
	in_bands += r->kept != NULL;
	sample_files += !got;
	free(out);
	jpeg_reader_free(r);
}

/* Whether a second conversion with the same limits gives the same bytes. Its memory
 * had something else in it before. */
static void
check_leftovers(const char *name, const File *f, Image img, int lanes, size_t memory)
{
	const uint64_t before = seed;
	const Result one = convert(f->data, f->size, img, lanes, memory);
	old_byte ^= 1 + some(255);
	seed = before;
	const Result two = convert(f->data, f->size, img, lanes, memory);
	if (one.status != two.status || (!one.status && (one.size != two.size || memcmp(one.data, two.data, one.size))))
		fail("%s: something in the result was in the memory before (lanes %d, memory %zu)", name, lanes, memory);
	accepted += !one.status;
	free(one.data);
	free(two.data);
}

/* What a damaged file gives doesn't matter, not even whether it's an error. */
static void
check_damaged(const char *name, const File *f, Image img)
{
	Reference none = { 0 };
	view.want = &none;
	view.exact = view.deep = 0;
	files++;
	for (int lanes = 0; lanes < 2; lanes++)
		check_leftovers(name, f, img, lanes, some(2) ? 1 + some(some(2) ? 1 << 20 : 1 << 14) : 0);
	check_sample_rows(name, f, 0);
}

static void
check(const char *name, const File *f, int w, int h)
{
	/* Lossy WebP and JPEG files get planes, all others pixels. */
	const int kind = some(6);
	const Image img = { .bound_w = w, .bound_h = h, .target = kind == 0 ? PNG_OUT : kind < 4 ? WEBP_OUT : kind == 4 ? JPEG_OUT : BASELINE_OUT,
		.lossless = kind == 1, .whole_colors = kind > 3 && some(2), .kernel = some(2) ? KERNEL_SHORT : KERNEL_LANCZOS };
	if (f->damaged) {
		check_damaged(name, f, img);
		return;
	}
	const uint8_t *const file = f->data;
	const size_t size = f->size;
	Reference want;
	read_reference(&want, file, size);
	view.want = &want;
	/* Made up samples would be far out of range. */
	view.exact = !f->made_up;
	view.deep = want.fine;
	view.lossless = img.lossless || img.target == PNG_OUT;
	view.wrong = 0;
	const Error before = errors;
	keep_file(file, size);
	const Result whole = convert(file, size, img, 0, 0);
	if (errors.count > before.count)
		add_error(&file_errors, sqrt((errors.squares - before.squares) / (errors.count - before.count)));
	files++;
	accepted += !whole.status;
	arithmetic += !whole.status && whole.arithmetic;
	deep += !whole.status && whole.deep;
	if (whole.status)
		fail("%s: status %d", name, whole.status);
	else if (whole.incomplete)
		fail("%s: rows are missing", name);
	/* Conditions for arithmetic coding only matter in scans that use them. */
	if (!want.fine && !strstr(complaint, "DAC"))
		fail("%s: libjpeg finds an error: %s", name, complaint);
	if (want.fine && view.wrong)
		fail("%s: %ld coefficients or samples are different", name, view.wrong);
	view.exact = 0;
	check_sample_rows(name, f, 1);
	view.deep = 0;

	/* With lanes, and with less memory */
	for (int way = 0; way < 2; way++) {
		const Result other = convert(file, size, img, 1, way ? 1 + some(some(2) ? 1 << 20 : 1 << 14) : 0);
		const char *const how = way ? "with less memory" : "with lanes";
		if (other.status)
			fail("%s: status %d %s", name, other.status, how);
		else if (!whole.status && (other.size != whole.size || memcmp(other.data, whole.data, whole.size)))
			fail("%s: different %s", name, how);
		free(other.data);
	}
	free(whole.data);
	drop_reference(&want);
}

/* ---- Files ---- */

enum { MOST_INFO = 4 * 64 + 60 };

/* Add n bytes to a new file. Its memory grows to powers of two. */
static void
append(File *f, const void *p, size_t n)
{
	size_t room = 1;
	while (room < f->size + n)
		room *= 2;
	if (!f->data || f->size <= room / 2)
		f->data = realloc(f->data, room);
	memcpy(f->data + f->size, p, n);
	f->size += n;
}

/* Send bits and frequencies in a random order. Returns the number of scans. */
static int
choose_scans(jpeg_scan_info scans[MOST_INFO], int components)
{
	jpeg_scan_info *s = scans;
	/* Some have a scan for each coefficient. */
	const int low = some(3), together = components == 1 || some(2), unfinished = !some(12), single = !some(12);
	for (int i = 0; i < (together ? 1 : components); i++)
		*s++ = (jpeg_scan_info) { together ? components : 1, { i, 1, 2, 3 }, 0, 0, 0, low };
	int lows[4];
	for (int i = 0; i < components; i++) {
		lows[i] = some(4);
		for (int first = 1, last; first < 64; first = last + 1) {
			last = single ? first : some(3) && s - scans < 20 ? first + (int) some(64 - first) : 63;
			*s++ = (jpeg_scan_info) { 1, { i }, first, last, 0, lows[i] };
		}
	}
	for (int bit = low; bit > 0; bit--)
		*s++ = (jpeg_scan_info) { components, { 0, 1, 2, 3 }, 0, 0, bit, bit - 1 };
	for (int i = 0; i < components; i++)
		for (int bit = lows[i]; bit > unfinished; bit--) {
			const int last = some(3) ? 63 : 1 + some(62);
			*s++ = (jpeg_scan_info) { 1, { i }, 1, last, bit, bit - 1 };
			if (last < 63)
				*s++ = (jpeg_scan_info) { 1, { i }, last + 1, 63, bit, bit - 1 };
		}
	return s - scans;
}

/* A random code for all symbols, with up to 16 bits for each. longest: the
 * last ones get the longest codes. */
static void
choose_codes(JHUFF_TBL *t, int symbols, const uint8_t *symbol, int longest)
{
	int counts[17] = { 1 };
	const int steep = longest || some(2);
	for (int codes = 1; codes <= symbols;) {
		int bits = steep && some(8) ? 15 : (int) some(16);
		while (bits && !counts[bits])
			bits--;
		if (!counts[bits])
			continue;
		counts[bits]--;
		counts[bits + 1] += 2;
		codes++;
	}
	int last = 16;
	while (!counts[last])
		last--;
	counts[last]--;                /* the one with only ones */
	for (int i = 0; i <= 16; i++)
		t->bits[i] = counts[i];
	for (int i = 0; i < symbols; i++) {
		const int k = longest ? i : (int) some(i + 1);
		t->huffval[i] = t->huffval[k];
		t->huffval[k] = symbol[i];
	}
}

static void
choose_tables(struct jpeg_compress_struct *c, int longest)
{
	/* The first four symbols aren't for samples of eight bits. */
	uint8_t dc[16], ac[162] = { 0x00, 0xf0 };
	for (int i = 0; i < 16; i++)
		dc[i] = (i + 12) % 16;
	for (int i = 0; i < 160; i++)
		ac[2 + i] = i / 10 << 4 | (i % 10 + 1);
	for (int i = 0; i < 2; i++) {
		const int skip = longest || some(2) ? 0 : 4;
		choose_codes(c->dc_huff_tbl_ptrs[i], 16 - skip, dc + skip, longest);
		choose_codes(c->ac_huff_tbl_ptrs[i], 162, ac, 0);
	}
}

enum Kind { NOISE, SLOPE, CHECKS, WAVES, DISTANT_BLOCKS, NEARLY_EMPTY, EMPTY_BELOW };

static void
draw(uint8_t *p, int w, int h, int channels, enum Kind kind)
{
	const double x_step = some(100) / 100., y_step = some(100) / 100.;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++)
			for (int c = 0; c < channels; c++)
				switch (kind) {
				case NOISE: *p++ = some(256); break;
				case SLOPE: *p++ = 3 * x + 2 * y + 60 * c; break;
				case CHECKS: *p++ = (((x >> 3) + (y >> 2) + c) & 1) * 255; break;
				case WAVES: *p++ = 128 + 100 * sin(x * x_step + c) * cos(y * y_step); break;
				/* The averages of blocks are far apart. */
				case DISTANT_BLOCKS: *p++ = (((x >> 3) * 7919 + (y >> 3) * 104729 + c) >> 2 & 1) * 245 + some(10); break;
				case NEARLY_EMPTY: *p++ = some(500000) ? 100 : 0; break;
				/* This makes a long code for the many empty blocks. */
				case EMPTY_BELOW: *p++ = y < 200 ? some(256) : 100;
				}
}

/* Coefficients as pictures seldom have them. first: the largest first one. most: bits of
 * a value, or 0 for almost none. run: up to as many zeros between them, or 64 for any
 * number, often up to the end */
static void
make_block(JCOEF *block, int first, int most, int run)
{
	memset(block, 0, 64 * sizeof(*block));
	if (most || !some(100))
		block[0] = (int) some(2 * first + 1) - first;
	if (!most || !some(8))
		return;
	/* None of some blocks are zero, or only the last one isn't. */
	const int kind = some(12), zeros = kind ? run : 0;
	for (int k = kind == 1 ? 63 : 1 + some(zeros + 1); k < 64; k += 1 + some(zeros + 1)) {
		const int size = 1 + some(most), least = 1 << (size - 1), value = least + some(least);
		block[zigzag[k]] = some(2) ? value : -value;
	}
}

static void
make_blocks(struct jpeg_compress_struct *c)
{
	jvirt_barray_ptr arrays[4];
	int w[4], h[4], most_h = 1, most_v = 1;
	for (int i = 0; i < c->num_components; i++) {
		most_h = larger(most_h, c->comp_info[i].h_samp_factor);
		most_v = larger(most_v, c->comp_info[i].v_samp_factor);
	}
	for (int i = 0; i < c->num_components; i++) {
		const jpeg_component_info *const info = &c->comp_info[i];
		/* whole MCUs */
		w[i] = (c->image_width + 8 * most_h - 1) / (8 * most_h) * info->h_samp_factor;
		h[i] = (c->image_height + 8 * most_v - 1) / (8 * most_v) * info->v_samp_factor;
		arrays[i] = c->mem->request_virt_barray((j_common_ptr) c, JPOOL_IMAGE, TRUE, w[i], h[i], info->v_samp_factor);
	}
	jpeg_write_coefficients(c, arrays);
	/* The kind can change below some row. */
	const int bits = c->data_precision + 2, first = (1 << bits) - 1;
	const int most[2] = { some(bits + 1), some(3) ? 0 : some(bits + 1) }, run = some(2) ? 64 : some(8), top = some(2) ? 1 + some(20) : 100;
	for (int i = 0; i < c->num_components; i++)
		for (int y = 0; y < h[i]; y++) {
			const JBLOCKROW row = *c->mem->access_virt_barray((j_common_ptr) c, arrays[i], y, 1, TRUE);
			for (int x = 0; x < w[i]; x++)
				make_block(row[x], first, most[y >= top * c->comp_info[i].v_samp_factor], run);
		}
}

/* Sampling factors of the first three components. In some files, colors have more samples. */
enum { USUAL_FACTORS = 9, INTEGRAL_FACTORS = 20, ALL_FACTORS = 26 };
static const uint8_t factors[ALL_FACTORS][6] = {
	{ 2, 2, 1, 1, 1, 1 }, { 2, 2, 1, 1, 1, 1 }, { 2, 1, 1, 1, 1, 1 }, { 1, 2, 1, 1, 1, 1 }, { 1, 1, 1, 1, 1, 1 },
	{ 2, 2, 2, 1, 1, 2 }, { 2, 2, 1, 2, 1, 2 }, { 2, 1, 2, 1, 1, 1 }, { 2, 1, 1, 1, 2, 1 },
	{ 4, 1, 1, 1, 1, 1 }, { 1, 4, 1, 1, 1, 1 }, { 4, 2, 1, 1, 1, 1 }, { 4, 1, 2, 1, 2, 1 }, { 3, 1, 1, 1, 1, 1 }, { 1, 3, 1, 1, 1, 1 },
	{ 3, 2, 1, 1, 1, 1 }, { 1, 1, 2, 2, 1, 1 }, { 1, 2, 2, 2, 1, 1 }, { 1, 1, 1, 1, 4, 1 }, { 1, 1, 2, 1, 1, 2 },
	/* libjpeg only writes these directly from blocks. */
	{ 3, 1, 2, 1, 1, 1 }, { 1, 2, 1, 1, 1, 3 }, { 4, 1, 3, 1, 1, 1 }, { 1, 2, 3, 1, 1, 3 }, { 2, 2, 1, 3, 1, 1 },
	{ 4, 1, 3, 1, 3, 1 },
};

/* Choose some, also for black, which often has as few samples as a color. An MCU has up to
 * ten blocks. */
static void
choose_factors(int channels, int h[4], int v[4], int blocks_only)
{
	int blocks;
	do {
		const uint8_t *const f = factors[some(some(3) ? USUAL_FACTORS : blocks_only ? ALL_FACTORS : INTEGRAL_FACTORS)];
		const int black = some(2);
		blocks = 0;
		for (int i = 0; i < channels; i++) {
			const int k = i < 3 ? i : black;
			h[i] = channels > 1 ? f[2 * k] : 1 + (int) some(4);
			v[i] = channels > 1 ? f[2 * k + 1] : 1 + (int) some(4);
			blocks += h[i] * v[i];
		}
	} while (channels > 1 && blocks > 10);
}

/* Arithmetic coding, with other limits than the usual ones for its places */
static void
use_arithmetic_coding(struct jpeg_compress_struct *c)
{
	c->arith_code = TRUE;
	for (int i = 0; some(2) && i < 4; i++) {
		c->arith_dc_U[i] = some(16);
		c->arith_dc_L[i] = some(c->arith_dc_U[i] + 1);
		c->arith_ac_K[i] = 1 + some(63);
	}
}

static void
write_row(struct jpeg_compress_struct *c, uint8_t *row, int n)
{
	if (c->data_precision == 8) {
		jpeg_write_scanlines(c, &(JSAMPROW) { row }, 1);
		return;
	}
	J12SAMPLE *const deep = malloc(n * sizeof(*deep));
	for (int i = 0; i < n; i++)
		deep[i] = row[i] * 4095 / 255;
	jpeg12_write_scanlines(c, &(J12SAMPROW) { deep }, 1);
	free(deep);
}

/* A random file, or a large one of the given kind. */
static File
make(enum Kind huge)
{
	/* One kind has the longest codes for the first coefficients. */
	const int large = !some(6), made_up = !huge && some(2), channels = huge ? 1 : some(5) ? 3 : some(2) ? 4 : 1, longest = !some(20) && !huge && !made_up;
	File f = { .w = 1 + some(large ? 400 : made_up ? 150 : 70), .h = 1 + some(large ? 300 : made_up ? 150 : 70), .made_up = made_up };
	if (huge) {
		/* One code can end up to 32767 blocks. */
		f.w += 2000;
		f.h += 1000;
	}
	else if (!some(12)) {
		/* Some are as long as possible, but narrow. */
		const int turned = some(2), side = 1 + some(20), length = MOST_SAMPLES - (some(2) ? some(500) : 0);
		f.w = turned ? side : length;
		f.h = turned ? length : side;
	}
	uint8_t *const pixels = malloc((size_t) f.w * f.h * channels);
	draw(pixels, f.w, f.h, channels, huge ? huge : longest ? DISTANT_BLOCKS : some(5));
	Errors errors;
	struct jpeg_compress_struct c;
	jpeg_scan_info scans[MOST_INFO];
	start_errors(&errors);
	c.err = &errors.manager;
	if (setjmp(errors.stop)) {
		fail("libjpeg cannot write a file");
		exit(finish());
	}
	jpeg_create_compress(&c);
	jpeg_mem_dest(&c, &f.data, &f.size);
	c.image_width = f.w;
	c.image_height = f.h;
	c.input_components = channels;
	c.in_color_space = channels == 4 ? JCS_CMYK : channels == 3 ? JCS_RGB : JCS_GRAYSCALE;
	if (!huge && !longest && !some(12))
		c.data_precision = 12;
	jpeg_set_defaults(&c);
	jpeg_set_quality(&c, longest ? 100 : some(4) ? 40 + some(61) : 1 + some(100), some(2));
	c.optimize_coding = c.data_precision > 8 || (!longest && some(2));
	c.restart_interval = some(3) || huge ? 0 : 1 + some(30);
	if (longest || (!c.optimize_coding && !some(3)))
		choose_tables(&c, longest);
	if (!some(8))
		use_arithmetic_coding(&c);
	if (channels == 3 && !some(15))
		jpeg_set_colorspace(&c, JCS_RGB);
	else if (channels == 4) {
		if (some(2))
			jpeg_set_colorspace(&c, JCS_YCCK);
		/* Without the marker it's ink instead of light. */
		else
			c.write_Adobe_marker = some(2);
	}
	else if (!some(8)) {
		c.write_JFIF_header = FALSE;
		c.write_Adobe_marker = some(2);
	}
	int across[4], down[4];
	choose_factors(channels, across, down, f.made_up);
	for (int i = 0; i < channels; i++) {
		c.comp_info[i].h_samp_factor = across[i];
		c.comp_info[i].v_samp_factor = down[i];
		if (c.arith_code) {
			c.comp_info[i].dc_tbl_no = some(4);
			c.comp_info[i].ac_tbl_no = some(4);
		}
	}
	const int order = huge ? 0 : longest ? 4 : some(5);
	if (order == 0)
		jpeg_simple_progression(&c);
	else if (order == 1) {
		c.scan_info = scans;
		c.num_scans = choose_scans(scans, channels);
	}
	else if (order == 2 && channels > 1) {
		/* Sequential, but not all components at once */
		const int pair = some(2);
		for (int i = 0; i < 3; i++)
			scans[i] = (jpeg_scan_info) { 1, { i }, 0, 63, 0, 0 };
		if (pair) {
			scans[0] = (jpeg_scan_info) { 2, { 0, 1 }, 0, 63, 0, 0 };
			scans[1] = scans[2];
		}
		c.num_scans = pair ? 2 : 3;
		if (channels == 4)
			scans[c.num_scans++] = (jpeg_scan_info) { 1, { 3 }, 0, 63, 0, 0 };
		c.scan_info = scans;
	}
	if (f.made_up)
		make_blocks(&c);
	else
		jpeg_start_compress(&c, TRUE);
	if (!some(4)) {
		uint8_t exif[20] = "Exif\0\0";
		exif[6] = some(10);
		jpeg_write_marker(&c, JPEG_APP0 + 1, exif, sizeof(exif));
	}
	if (!some(6))
		jpeg_write_icc_profile(&c, pixels, 1 + some(smaller(f.w * f.h, 300)));
	if (!some(6))
		jpeg_write_marker(&c, JPEG_COM, (const uint8_t *) "comment", 7);
	while (!f.made_up && c.next_scanline < c.image_height)
		write_row(&c, pixels + (size_t) c.next_scanline * f.w * channels, f.w * channels);
	jpeg_finish_compress(&c);
	jpeg_destroy_compress(&c);
	free(pixels);
	/* Some files go on behind the picture. */
	if (!some(4)) {
		const int more = 1 + some(2000);
		f.data = realloc(f.data, f.size + more);
		for (int i = 0; i < more; i++)
			f.data[f.size++] = some(256);
	}
	return f;
}

/* Whether a frame with blocks starts here */
static int
is_frame(int marker)
{
	return (marker >= 0xc0 && marker <= 0xc2) || marker == 0xc9 || marker == 0xca;
}

/* ---- Lossless files ----
 *
 * libjpeg writes only some of them, so this is an encoder of its own. */

/* The bits at the end of a new file, less than 8 */
typedef struct {
	File file;
	uint64_t bits;
	int count;
} Writer;

static void
write_bits(Writer *w, uint32_t bits, int n)
{
	w->bits = w->bits << n | (bits & ((1ull << n) - 1));
	for (w->count += n; w->count >= 8; w->count -= 8) {
		const uint8_t p[2] = { w->bits >> (w->count - 8) };
		append(&w->file, p, p[0] == 0xff ? 2 : 1);
	}
}

/* Fill the last byte with ones. */
static void
end_bits(Writer *w)
{
	write_bits(w, 127, 7);
	w->count = 0;
}

typedef struct {
	int h, v, w;                   /* factors, and the samples of a row with whole MCUs */
	uint16_t *samples;
} Channel;

/* The sample that is expected here (T.81, H.1.2). start: whether nothing is known yet */
static int
expected(const Channel *c, int x, int y, int start, int predictor, int middle)
{
	const uint16_t *const p = c->samples + y * c->w + x;
	if (start)
		return x ? p[-1] : middle;
	if (!x)
		return p[-c->w];
	const int a = p[-1], b = p[-c->w], between = p[-c->w - 1];
	switch (predictor) {
	case 1: return a;
	case 2: return b;
	case 3: return between;
	case 4: return a + b - between;
	case 5: return a + ((b - between) >> 1);
	case 6: return b + ((a - between) >> 1);
	default: return (a + b) >> 1;
	}
}

#include "jpeg-arithmetic.h"

/* A scan with n channels. rows: rows of MCUs between restart markers, or 0.
 * If requested, also write the same scan with arithmetic coding. */
static void
write_lossless_scan(Writer *w, const Channel *c, int n, int across, int down, int predictor, int middle, int rows, const JHUFF_TBL *t, File *other, int bounds)
{
	Interval a = { .range = 65536 };
	uint16_t code[17];
	uint8_t bits[17];
	for (int length = 1, next = 0, i = 0; length <= 16; length++, next <<= 1)
		for (int k = 0; k < t->bits[length]; k++, i++) {
			code[t->huffval[i]] = next++;
			bits[t->huffval[i]] = length;
		}
	for (int row = 0; row < down; row++) {
		if (rows && row && row % rows == 0) {
			end_bits(w);
			const uint8_t marker[2] = { 0xff, 0xd0 + (row / rows - 1) % 8 };
			append(&w->file, marker, 2);
			if (other) {
				end_interval(&a, other);
				append(other, marker, 2);
			}
		}
		const int first = rows ? row % rows == 0 : !row;
		for (int x = 0; x < across; x++)
			for (int i = 0; i < n; i++) {
				const int h = n > 1 ? c[i].h : 1, v = n > 1 ? c[i].v : 1;
				for (int k = 0; k < h * v; k++) {
					const int u = x * h + k % h, y = row * v + k / h;
					const int16_t change = c[i].samples[y * c[i].w + u] - expected(&c[i], u, y, first && k < h, predictor, middle);
					const int size = change ? 32 - __builtin_clz(abs(change)) : 0;
					write_bits(w, code[size], bits[size]);
					if (size && size < 16)
						write_bits(w, change - (change < 0), size);
					if (other) {
						const int start = rows ? row / rows * rows * v : 0;
						const int left = category(c + i, u - 1, y, start, predictor, middle, bounds);
						const int above = category(c + i, u, y - 1, start, predictor, middle, bounds);
						write_change(&a, change, left, above);
					}
				}
			}
	}
	end_bits(w);
	if (other)
		end_interval(&a, other);
}

static File
make_lossless(File *other)
{
	Writer w = { .file = { .w = 1 + some(80), .h = 1 + some(60) } };
	File *const f = &w.file;
	const int n = some(4) ? 3 : some(2) ? 4 : 1, depth = 2 + some(15), together = some(3);
	int h[4], v[4], most_h = 1, most_v = 1;
	choose_factors(n, h, v, 0);
	for (int i = 0; i < n; i++) {
		if (some(2))
			h[i] = v[i] = 1;
		most_h = larger(most_h, h[i]);
		most_v = larger(most_v, v[i]);
	}
	for (int i = 0; i < n; i++)
		if (most_h % h[i] || most_v % v[i])
			h[i] = v[i] = 1;
	const int across = (f->w + most_h - 1) / most_h, down = (f->h + most_v - 1) / most_v;
	append(f, "\377\330", 2);
	/* The space of the colors */
	const int space = some(3);
	if (space == 0)
		append(f, "\377\340\0\020JFIF\0\1\1\0\0\1\0\1\0\0", 18);
	else if (space == 1)
		append(f, (const uint8_t[]) { 0xff, 0xee, 0, 14, 'A', 'd', 'o', 'b', 'e', 0, 0, 0, 0, 0, 0, n == 1 ? 0 : some(2) * (n - 2) }, 16);
	const size_t frame = f->size;
	append(f, (const uint8_t[]) { 0xff, 0xc3, 0, 8 + 3 * n, depth, 0, f->h, 0, f->w, n }, 10);
	const uint8_t *const ids = (const uint8_t *) (some(4) ? "\1\2\3\4" : "RGBK");
	for (int i = 0; i < n; i++)
		append(f, (const uint8_t[]) { ids[i], h[i] << 4 | v[i], 0 }, 3);
	if (other) {
		*other = (File) { .w = f->w, .h = f->h };
		append(other, f->data, f->size);
		other->data[frame + 1] = 0xcb;
	}
	uint8_t symbols[17];
	for (int i = 0; i < 17; i++)
		symbols[i] = i;
	JHUFF_TBL codes = { 0 };
	choose_codes(&codes, 17, symbols, some(2));
	codes.bits[0] = some(4);     /* the number before the counts in DHT */
	append(f, "\377\304\0\044", 4);
	append(f, codes.bits, 17);
	append(f, codes.huffval, 17);
	Channel c[4];
	/* Each scan chooses its own predictor, point transform and restart interval (T.81 H.1). */
	for (int first = 0; first < n; ) {
		const int parts = together == 2 ? n : together ? 1 + some(n - first) : 1;
		const int shift = some(3) ? 0 : some(depth), predictor = 1 + some(7), rows = some(3) ? 0 : 1 + some(5);
		const int top = 1 << (depth - shift), noise = some(3) ? 1 + some(smaller(top, 20)) : top;
		for (int i = first; i < first + parts; i++) {
			c[i] = (Channel) { h[i], v[i], across * h[i], calloc(across * h[i] * down * v[i], 2) };
			for (int k = 0; k < c[i].w * down * v[i]; k++)
				c[i].samples[k] = k ? (c[i].samples[k - 1] + some(noise)) % top : some(top);
		}
		/* A scan of one component has only the samples that the picture needs. */
		/* libjpeg forgets restart markers inside of a row of whole MCUs. */
		const int restart = rows * (parts > 1 ? 1 : v[first]);
		const int wide = parts > 1 ? across : (f->w * h[first] + most_h - 1) / most_h, tall = parts > 1 ? down : (f->h * v[first] + most_v - 1) / most_v;
		const size_t header = f->size;
		append(f, (const uint8_t[]) { 0xff, 0xdd, 0, 4, restart * wide >> 8, restart * wide }, 6);
		append(f, (const uint8_t[]) { 0xff, 0xda, 0, 6 + 2 * parts, parts }, 5);
		for (int i = first; i < first + parts; i++)
			append(f, (const uint8_t[]) { ids[i], codes.bits[0] << 4 }, 2);
		append(f, (const uint8_t[]) { predictor, 0, shift }, 3);
		int bounds = 0x10;
		if (other) {
			const int high = some(16);
			bounds = high << 4 | some(high + 1);
			append(other, (const uint8_t[]) { 0xff, 0xcc, 0, 4, codes.bits[0], bounds }, 6);
			append(other, f->data + header, f->size - header);
		}
		write_lossless_scan(&w, c + first, parts, wide, tall, predictor, top / 2, restart, &codes, other, bounds);
		first += parts;
	}
	append(f, "\377\331", 2);
	if (other)
		append(other, "\377\331", 2);
	for (int i = 0; i < n; i++)
		free(c[i].samples);
	return w.file;
}

/* A quantization table can come as late as the first scan which uses it. Move
 * one there, and leave another one in its place. */
static void
move_quantization(File *f)
{
	int table[256] = { 0 }, seen = 0;
	size_t at = 2, start[4] = { 0 };
	while (at + 12 < f->size && f->data[at + 1] != 0xd9) {
		const uint8_t *const p = f->data + at + 4;
		const int marker = f->data[at + 1], n = read16(f->data + at + 2) - 2;
		for (int i = 0; marker == 0xdb && i < n; i += p[i] >> 4 ? 129 : 65)
			start[p[i] & 3] = at + 4 + i;
		for (int i = 0; is_frame(marker) && i < p[5]; i++)
			table[p[6 + 3 * i]] = p[8 + 3 * i];
		if (marker == 0xda) {
			int slot = -1;
			for (int i = 0; i < p[0]; i++)
				if (!(seen >> table[p[1 + 2 * i]] & 1))
					slot = table[p[1 + 2 * i]];
			if (seen && slot >= 0) {
				const int wide = f->data[start[slot]] >> 4, size = wide ? 129 : 65, steps = some(2) ? 3 : 60;
				f->data = realloc(f->data, f->size + size + 4);
				uint8_t *const new = f->data + at, *const old = f->data + start[slot];
				memmove(new + size + 4, new, f->size - at);
				f->size += size + 4;
				memcpy(new, (const uint8_t[]) { 0xff, 0xdb, 0, size + 2 }, 4);
				memcpy(new + 4, old, size);
				for (int i = 0; i < 64; i++) {
					old[1 + i * (1 + wide)] = 0;
					old[1 + wide + i * (1 + wide)] = 1 + some(steps);
				}
				return;
			}
			for (int i = 0; i < p[0]; i++)
				seen |= 1 << table[p[1 + 2 * i]];
		}
		at += 4 + n;
		if (marker == 0xda)
			at = skip_scan(f->data, at, f->size);
	}
}

/* The place of the segment with this marker behind so many others of its kind, or
 * the end */
static size_t
find_segment(const File *f, int marker, int others)
{
	const uint8_t *const p = f->data;
	for (size_t at = skip_scan(p, smaller(2, f->size), f->size); at + 4 < f->size && p[at] == 0xff && p[at + 1] != 0xd9; at = next_segment(p, at, f->size))
		if (p[at + 1] == marker && !others--)
			return at;
	return f->size;
}

/* Bytes that mean nothing. Often there are few, and seldom more than the reader
 * loads at a time. */
static void
add_rest(File *f)
{
	for (int more = some(8) ? 1 + some(9) : INPUT_ROOM + some(5000); more > 0; more--) {
		const uint8_t p[2] = { some(4) ? some(255) : 0xff };
		append(f, p, p[0] == 0xff ? 2 : 1);
	}
}

/* Segments that change nothing. h: the height of the picture, if they are right behind
 * the first scan. arithmetic: whether the file has this kind of codes */
static void
add_empty_segments(File *f, int h, int arithmetic, int unused)
{
	if (h && !some(3))
		append(f, (const uint8_t[]) { 0xff, 0xdc, 0, 4, h >> 8, h }, 6);
	if (!some(6))
		append(f, (const uint8_t[]) { 0xff, some(2) ? 0x01 : 0xd0 + some(8) }, 2);
	/* Limits for arithmetic coding */
	if (!arithmetic && !some(6))
		append(f, (const uint8_t[]) { 0xff, 0xcc, 0, 4, 0, 0x10 }, 6);
	if (!some(6))
		append(f, (const uint8_t[]) { 0xff, 0xfe, 0, 4, 'h', 'i' }, 6);
	/* Codes for lossless files, which no scan uses */
	if (!some(6))
		append(f, (const uint8_t[]) { 0xff, 0xc4, 0, 20, unused, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16 }, 22);
}

/* What old or careless programs do. It doesn't matter to the picture. */
static void
add_oddities(File *f)
{
	const uint8_t *const p = f->data;
	const int extra = some(3), filled = some(3), segments = some(2), headers = some(2);
	/* If there is only one scan, all components can have the same name. */
	const int named = !some(4) && find_segment(f, 0xda, 1) == f->size && find_segment(f, 0xc2, 0) == f->size && find_segment(f, 0xca, 0) == f->size;
	const int arithmetic = find_segment(f, 0xc9, 0) < f->size || find_segment(f, 0xca, 0) < f->size;
	/* libjpeg uses Huffman tables 0 and 1. The lossless writer uses just one, with any number. */
	const size_t codes = find_segment(f, 0xc4, 0);
	const int unused = codes < f->size && p[codes + 4] == 3 ? 2 : 3;
	int scans = 0, needed = 0;     /* whether the end of a scan's header means something */
	File new = { 0 };
	append(&new, p, 2);
	for (size_t at = 2; at < f->size;) {
		if (p[at] != 0xff || at + 1 == f->size || !p[at + 1]) {
			append(&new, p + at, p[at] == 0xff && at + 1 < f->size ? 2 : 1);
			at += p[at] == 0xff && at + 1 < f->size ? 2 : 1;
			continue;
		}
		const int marker = p[at + 1], alone = marker >= 0xd0 && marker <= 0xd9;
		/* With arithmetic coding, all bytes in front of a marker count. */
		if (!extra && !some(3) && !(arithmetic && scans))
			add_rest(&new);
		if (segments && (!alone || marker == 0xd9))
			add_empty_segments(&new, scans == 1 && p[at - 1] != 0xda ? f->h : 0, arithmetic, unused);
		scans = scans == 1 ? 2 : scans;
		for (int more = filled || some(3) ? 0 : 1 + some(3); more > 0; more--)
			append(&new, "\377", 1);
		const size_t n = alone ? 2 : 2 + read16(p + at + 2), to = new.size;
		append(&new, p + at, n);
		at += n;
		uint8_t *const data = new.data + to + 4;
		needed |= marker == 0xc2 || marker == 0xc3 || marker == 0xca;
		if (marker == 0xd9) {
			append(&new, p + at, f->size - at);
			break;
		}
		if (headers && marker == 0xe0)
			data[5] = some(4);
		if (headers && marker == 0xee)
			data[11] = data[11] ? 1 + some(255) : 0;
		if (marker == 0xda) {
			scans += !scans;
			if (headers && !needed)
				for (int i = 1; i < 4; i++)
					data[2 * data[0] + i] = some(256);
		}
		if (named && (is_frame(marker) || marker == 0xc3) && data[5] == 3 && data[6] != 'R')
			for (int i = 0; i < 3; i++)
				data[6 + 3 * i] = 1;
		if (named && marker == 0xda && data[0] == 3 && data[1] != 'R')
			for (int i = 0; i < 3; i++)
				data[1 + 2 * i] = 1;
	}
	free(f->data);
	f->data = new.data;
	f->size = new.size;
}

/* Change a symbol in one of the tables of codes, often to one that does not
 * exist for the first coefficients. Or make one of the longest codes shorter,
 * which leaves no room for an unused code. */
static void
damage_table(File *f)
{
	size_t tables[16];
	int n = 0;
	for (size_t i = 2; i + 4 < f->size && f->data[i] == 0xff && n < 16; i += 2 + read16(f->data + i + 2))
		if (f->data[i + 1] == 0xc4)
			tables[n++] = i;
	if (!n)
		return;
	const size_t at = tables[some(n)], from = at + 21, to = at + 2 + read16(f->data + at + 2);
	if (from >= to || to > f->size)
		return;
	uint8_t *const counts = f->data + at + 4;
	int last = 16;
	while (last > 1 && !counts[last])
		last--;
	if (last > 1 && !some(3)) {
		counts[last]--;
		counts[last - 1]++;
	}
	else
		f->data[from + some(to - from)] = some(3) ? 12 + some(4) : some(256);
}

/* Remove one of the restart markers, repeat it, move it by some bytes, or change its number, so that they come in another order. It can also
 * become data, or the end of the picture. */
static void
damage_marker(File *f)
{
	size_t place = 0;
	int n = 0;
	for (size_t i = 2; i + 1 < f->size; i++)
		if (f->data[i] == 0xff && (f->data[i + 1] & 0xf8) == 0xd0 && !some(++n))
			place = i;
	if (!n)
		return;
	uint8_t *const at = f->data + place;
	const size_t behind = f->size - place - 2;
	switch (some(5)) {
	case 0:
		memmove(at, at + 2, behind);
		f->size -= 2;
		break;
	case 1:
		f->data = realloc(f->data, f->size + 2);
		memmove(f->data + place + 2, f->data + place, behind + 2);
		f->size += 2;
		break;
	case 2: {
		const size_t far = 1 + some(12);
		if (far <= behind) {
			memmove(at, at + 2, far);
			at[far] = 0xff;
			at[far + 1] = 0xd0 + some(8);
		}
		break;
	}
	case 3:
		at[1] = some(4) ? 0xd0 + some(8) : some(2) ? 0 : 0xd9;
		break;
	default:
		at[0] = some(256);
	}
}

static void
damage(File *f)
{
	f->damaged = 1;
	for (int i = 1 + some(3); i > 0; i--) {
		const size_t at = some(f->size), n = 1 + some(8);
		switch (some(9)) {
		case 0:
			f->data[at] ^= 1 << some(8);
			break;
		case 1:
			f->data[at] = some(256);
			break;
		case 2:
			f->size = 1 + at;
			break;
		case 3:
			if (at + n < f->size) {
				memmove(f->data + at, f->data + at + n, f->size - at - n);
				f->size -= n;
			}
			break;
		case 4:
			f->data = realloc(f->data, f->size + 1);
			memmove(f->data + at + 1, f->data + at, f->size - at);
			f->data[at] = some(4) ? some(256) : 255;
			f->size++;
			break;
		case 5:
			/* The headers are at the start. */
			f->data[some(smaller(f->size, 700))] = some(256);
			break;
		case 6:
		case 7:
			for (int k = 1 + some(6); k > 0; k--)
				damage_marker(f);
			break;
		default:
			damage_table(f);
		}
	}
}

/* A progressive file in which each first coefficient is as much larger than the
 * one before it as possible. Shifted to their places, these changes add up to
 * more than 32 bits. */
static void
check_large_sums(void)
{
	enum { ACROSS = 256, DOWN = 263, SIZE = 11, LOW = 4 };
	static const uint8_t frame[] = { 8, DOWN * 8 >> 8, DOWN * 8 & 255, ACROSS * 8 >> 8, ACROSS * 8 & 255, 1, 1, 0x11, 0 };
	static const uint8_t scan[] = { 1, 1, 0, 0, 0, LOW }, codes[17 + 1] = { 0, 1, [17] = SIZE }, steps[1 + 64] = { 0, [1 ... 64] = 1 };
	static const struct { int marker, size; const uint8_t *bytes; } segments[] = {
		{ 0xdb, sizeof(steps), steps }, { 0xc2, sizeof(frame), frame }, { 0xc4, sizeof(codes), codes }, { 0xda, sizeof(scan), scan },
	};
	File f = { .data = malloc(ACROSS * DOWN * 3 + 1000), .size = 2, .w = ACROSS * 8, .h = DOWN * 8, .made_up = 1 };
	uint8_t *const data = f.data;
	data[0] = 0xff;
	data[1] = 0xd8;
	for (int i = 0; i < 4; i++) {
		memcpy(data + f.size, (const uint8_t[]) { 0xff, segments[i].marker, 0, segments[i].size + 2 }, 4);
		memcpy(data + f.size + 4, segments[i].bytes, segments[i].size);
		f.size += 4 + segments[i].size;
	}
	/* The only code is a zero. Ones follow. */
	uint32_t bits = 0;
	int count = 0;
	for (int i = 0; i < ACROSS * DOWN; i++) {
		bits = bits << (1 + SIZE) | ((1 << SIZE) - 1);
		for (count += 1 + SIZE; count >= 8; count -= 8)
			if ((data[f.size++] = bits >> (count - 8)) == 0xff)
				data[f.size++] = 0;
	}
	data[f.size++] = 0xff;
	data[f.size++] = 0xd9;
	check("large sums", &f, ACROSS, DOWN);
	check("large sums at full size", &f, f.w, f.h);
	free(f.data);
}

/* ---- The transforms alone ---- */

/* Wave u with n samples, at sample x */
static double
wave(int u, int x, int n)
{
	return u ? cos((2 * x + 1) * u * M_PI / (2 * n)) / 2 : sqrt(1. / 8);
}

/* The sizes of blocks in samples, and how many levels they have across and down */
static const int block_sizes[] = { 1, 2, 4, 6, 8 };
enum { BLOCK_SIZES = sizeof(block_sizes) / sizeof(*block_sizes) };
static int
levels_of(int n)
{
	return n == 6 ? 8 : n;
}

/* A row of blocks with n x n samples. They have to be close to the exact
 * ones, see limit_for(), and the nearest ones in a block that has only a first level. */
static void
check_row(const char *name, const int16_t *levels, const uint16_t *steps, int n, int blocks)
{
	static Error errors[9];
	const int across = levels_of(n), scale = __builtin_ctz(across), stride = UP(blocks, 8);
	Component c = { .size = n, .scale = scale, .folds = some(4), .across = blocks, .stride = stride, .sample_stride = ((size_t) stride << scale) + SLACK };
	double wide[8][8], high[8][8];
	for (int i = 0; i < 64; i++) {
		const int k = i / 8, x = i % 8;
		c.quant[i] = x < across && k < across ? steps[k * across + x] : some(1 << 16);
		/* The strengths are 8 times as large as samples. */
		wide[k][x] = n == 6 ? six_wave(k, x, c.folds & FOLD_ACROSS) * sqrt(6. / 8) : wave(k, x, n);
		high[k][x] = n == 6 ? six_wave(k, x, c.folds & FOLD_DOWN) * sqrt(6. / 8) : wave(k, x, n);
	}
	const size_t size = ROW_BYTES(stride, scale);
	int16_t *const row = aligned_alloc(16, size);
	uint8_t *const out = malloc(c.sample_stride << scale);
	memset(row, 0, size);
	memcpy(row, levels, sizeof(*levels) * across * across * blocks);
	inverse_row(&c, (const uint8_t *) row, out);
	for (int b = 0; b < blocks; b++, levels += across * across) {
		double rows[8][8] = { 0 };
		int flat = 1;
		for (int i = 0; i < across * across; i++) {
			flat &= !i || !levels[i];
			for (int x = 0; x < n && levels[i]; x++)
				rows[i % across][x] += (double) levels[i] * steps[i] * wide[i / across][x];
		}
		for (int i = 0; i < n * n; i++) {
			double v = 128;
			for (int k = 0; k < across; k++)
				v += rows[k][i % n] * high[k][i / n];
			const int got = out[i / n * c.sample_stride + n * b + i % n];
			const double d = add_error(&errors[n], got - fmin(fmax(v, 0), 255));
			if (flat ? d > 0.5001 : d >= limit_for(n))
				fail("%s: sample %d of a block with %d x %d is %f away", name, i, n, n, d);
		}
	}
	free(row);
	free(out);
	if (!strcmp(name, "all"))
		printf("samples of transforms: up to %.3f, %.3f, %.3f, %.3f and %.3f wrong\n", errors[1].most, errors[2].most, errors[4].most, errors[6].most, errors[8].most);
}

/* Steps of 16 bits at all sizes, and a block with one among ordinary blocks. */
static void
check_wide_steps(void)
{
	static const uint16_t values[] = { 256, 32767, 32768, 65535 };
	static int16_t levels[64 * 8];
	uint16_t steps[64];
	for (int k = 0; k < BLOCK_SIZES; k++) for (int s = 0; s < 4; s++) {
		const int n = block_sizes[k], all = levels_of(n) * levels_of(n);
		for (int i = 0; i < 64; i++)
			steps[i] = values[s];
		const int positions[] = { 0, n == 1 ? 0 : 1, all - 1 };
		for (int p = 0; p < 3; p++) {
			if (p && positions[p] == positions[p - 1])
				continue;
			for (int level = -2; level <= 2; level++) {
				if (!level)
					continue;
				memset(levels, 0, sizeof(levels));
				for (int b = 0; b < 8; b++)
					levels[all * b + positions[p]] = level;
				check_row("steps of 16 bits", levels, steps, n, 8);
			}
		}
	}
	for (int k = 0; k < BLOCK_SIZES; k++) for (int s = 0; s < 4; s++) {
		const int n = block_sizes[k], all = levels_of(n) * levels_of(n), positions[] = { 0, n == 1 ? 0 : 1, all - 1 };
		for (int p = 0; p < 3; p++) {
			if (p && positions[p] == positions[p - 1])
				continue;
			for (int i = 0; i < 64; i++)
				steps[i] = 1 + (i * 3 + 2) % 7;
			steps[positions[p]] = values[s];
			for (int level = -1; level <= 1; level += 2) {
				memset(levels, 0, sizeof(levels));
				for (int b = 0; b < 8; b++) {
					levels[all * b] = 2;
					if (b == 3)
						levels[all * b + positions[p]] += level;
				}
				check_row("a wide step between ordinary ones", levels, steps, n, 8);
			}
		}
	}
}

/* Blocks from pictures, and with levels and steps which no picture has. Those next
 * to what the usual transforms can do are the most difficult ones. */
static void
check_transforms(int count)
{
	enum { BLOCKS = 40 };
	static int16_t levels[64 * 4096];
	uint16_t steps[64];
	/* First levels alone, with all strengths up to some that are far out of range */
	for (int size = 0; size < BLOCK_SIZES; size++)
		for (int step = 1; step < 1 << 16; step = step < 6 ? step + 1 : 7 * step) {
			const int n = block_sizes[size], all = levels_of(n) * levels_of(n);
			memset(levels, 0, sizeof(levels));
			for (int i = 0; i < 64; i++)
				steps[i] = step;
			for (int i = 0; i < 4096; i++)
				levels[all * i] = i - 2048;
			for (int i = 0; i < 4096; i += 512)
				check_row("a first level", levels + all * i, steps, n, 512);
		}
	for (int round = 0; round < count; round++) {
		const int samples = block_sizes[some(BLOCK_SIZES)], n = levels_of(samples), kind = some(4), wide = !some(4), low = some(2) ? smaller(n, 4) : n, blocks = 1 + some(BLOCKS);
		for (int i = 0; i < 64; i++)
			steps[i] = 1 + some(wide ? 65535 : some(2) ? 255 : 8);
		for (int b = 0; b < blocks; b++) {
			int16_t *const block = levels + n * n * b;
			/* What remains of the largest sum of strengths */
			int left = MOST_STRENGTH(samples) * (samples == 8 ? 1 + some(4) : 1) + some(3) - 1;
			const int strongest = kind == 3 && some(2) ? some(2) ? 2 : 100 : 0;
			for (int i = 0; i < n * n; i++) {
				const int k = i * 27 % (n * n), step = steps[k], used = k % n < low && k / n < low && !strongest;
				int level = 0;
				if (kind == 0)
					level = some(3) ? 0 : (int) some(2 * 300 / step + 2) - 300 / step;
				else if (kind == 1)
					level = (int) some(4095) - 2047;
				else if (used && some(8)) {
					/* The signs of a wave that adds up in some corner, or any */
					level = smaller(left / step, 2047);
					if (kind == 2)
						level = some(level + 1);
					left -= level * step;
					level = some(2) ? -level : level;
				}
				block[k] = k % n < low && k / n < low ? level : 0;
			}
			/* A checkerboard as bright and as dark as possible, and more */
			if (strongest)
				for (int i = 0; i < n * n; i++) {
					double sum = 0;
					for (int k = 0; k < n * n; k++)
						sum += ((k / n + k % n) & 1 ? 128 : -128) * wave(i / n, k % n, n) * wave(i % n, k / n, n);
					block[i] = fmin(fmax(sum * 64 / (n * n) * strongest / 2 / steps[i], -2047), 2047);
				}
		}
		check_row(round == count - 1 ? "all" : "a block", levels, steps, samples, blocks);
	}
}

/* If a lossless file ends before the scan of its last component, those samples are 0. */
static void
check_missing_scan(void)
{
	File f = make_lossless(NULL);
	size_t at = f.size - 5;
	while (at && memcmp(f.data + at, "\377\332\0\10\1", 5))
		at--;
	const size_t first = find_segment(&f, 0xda, 0);
	if (at && first < at) {
		memcpy(f.data + at, "\377\331", 2);
		JpegReader *const r = jpeg_reader_new();
		uint8_t *out;
		if (read_sample_rows(r, f.data, at + 2, 0, &out))
			fail("a file without its last scan is refused");
		else
			for (int i = 0; i < r->w * r->h; i++)
				if (out[(i + 1) * r->components - 1]) {
					fail("a sample that isn't in the file is %d", out[(i + 1) * r->components - 1]);
					break;
				}
		free(out);
		jpeg_reader_free(r);
	}
	free(f.data);
}

/* ---- What segments mean ---- */

enum { MOST_CHANNELS = 4 };

/* A small file with a scan for each component, or for all at once */
static File
make_small(int channels, int scans, int progressive)
{
	enum { W = 40, H = 30 };
	static uint8_t pixels[W * H * MOST_CHANNELS];
	draw(pixels, W, H, channels, WAVES);
	File f = { .w = W, .h = H };
	Errors errors;
	struct jpeg_compress_struct c;
	start_errors(&errors);
	c.err = &errors.manager;
	if (setjmp(errors.stop)) {
		fail("libjpeg cannot write a small file");
		exit(finish());
	}
	jpeg_create_compress(&c);
	jpeg_mem_dest(&c, &f.data, &f.size);
	c.image_width = W;
	c.image_height = H;
	c.input_components = channels;
	c.in_color_space = JCS_UNKNOWN;
	jpeg_set_defaults(&c);
	/* No application says anything yet. */
	jpeg_set_colorspace(&c, JCS_UNKNOWN);
	for (int i = 0; i < channels; i++)
		c.comp_info[i].component_id = i + 1;
	static jpeg_scan_info info[2 * MOST_CHANNELS];
	c.num_scans = 0;
	for (int i = 0; i < (progressive ? 2 : 1) * scans; i++)
		info[c.num_scans++] = (jpeg_scan_info) { scans > 1 ? 1 : channels, { scans > 1 ? i % scans : 0, 1, 2, 3 }, i >= scans, progressive && i < scans ? 0 : 63, 0, 0 };
	c.scan_info = info;
	jpeg_start_compress(&c, TRUE);
	while (c.next_scanline < c.image_height) {
		JSAMPROW row = pixels + (size_t) c.next_scanline * W * channels;
		jpeg_write_scanlines(&c, &row, 1);
	}
	jpeg_finish_compress(&c);
	jpeg_destroy_compress(&c);
	return f;
}

/* The same file with something at this place */
static File
with(const File *f, size_t at, const void *p, size_t n)
{
	File new = { .w = f->w, .h = f->h };
	append(&new, f->data, at);
	if (n)
		append(&new, p, n);
	append(&new, f->data + at, f->size - at);
	return new;
}

/* Both files have to become the same picture. */
static void
expect_same(const char *name, File a, File b)
{
	const File *const file[2] = { &a, &b };
	Result result[2];
	int sum[2];
	view.want = &(Reference) { 0 };
	view.exact = 0;
	const int kind = some(3);
	for (int i = 0; i < 2; i++) {
		const File *const f = file[i];
		const Image img = { .bound_w = f->w, .bound_h = f->h, .target = kind == 0 ? PNG_OUT : kind == 1 ? WEBP_OUT : JPEG_OUT };
		profile_sum = 0;
		result[i] = convert(f->data, f->size, img, 0, 0);
		sum[i] = profile_sum;
	}
	if (result[0].status || result[1].status)
		fail("%s: status %d and %d", name, result[0].status, result[1].status);
	else if (result[0].size != result[1].size || memcmp(result[0].data, result[1].data, result[0].size) || sum[0] != sum[1])
		fail("%s: another picture", name);
	for (int i = 0; i < 2; i++)
		free(result[i].data);
	free(a.data);
	free(b.data);
}

static void
expect_status(const char *name, File f, int status)
{
	view.want = &(Reference) { 0 };
	view.exact = 0;
	const Result r = convert(f.data, f.size, (Image) { .bound_w = f.w, .bound_h = f.h, .target = some(2) ? PNG_OUT : WEBP_OUT }, 0, 0);
	if (r.status != status)
		fail("%s: status %d, not %d", name, r.status, status);
	free(r.data);
	free(f.data);
}

/* A segment of Adobe's programs with this transform, or one that has a similar name */
static const uint8_t *
adobe(int transform, int other)
{
	static uint8_t p[16] = { 0xff, 0xee, 0, 14, 'A', 'd', 'o', 'b', 'e' };
	p[9] = other;
	p[15] = transform;
	return p;
}

/* Part i of n of a color profile */
static const uint8_t *
profile_part(int i, int n)
{
	static uint8_t p[21] = "\377\342\0\023ICC_PROFILE";
	p[16] = i;
	p[17] = n;
	p[18] = 7 * i;
	return p;
}

/* What a segment means in front of the first scan, between two scans and behind
 * the last one */
static void
check_places(int channels, int progressive)
{
	const File f = make_small(channels, channels, progressive);
	const size_t first = find_segment(&f, 0xda, 0), last = find_segment(&f, 0xda, channels - 1);
	size_t behind = skip_scan(f.data, last + 4, f.size);
	while (f.data[behind + 1] != 0xd9)
		behind = skip_scan(f.data, behind + 2, f.size);
	for (int transform = 0; transform < 4; transform++) {
		const uint8_t *const p = adobe(transform, 0);
		expect_same("a transform between scans", with(&f, last, p, 16), with(&f, first, p, 16));
		expect_same("a transform behind the last scan", with(&f, behind, p, 16), with(&f, 0, NULL, 0));
		expect_same("another name", with(&f, first, adobe(transform, 'X'), 16), with(&f, 0, NULL, 0));
		const File other = with(&f, first, adobe(3 - transform, 0), 16);
		expect_same("two transforms", with(&other, last + 16, adobe(transform, 0), 16), with(&f, first, adobe(transform, 0), 16));
		free(other.data);
	}
	expect_same("a large transform", with(&f, first, adobe(9, 0), 16), with(&f, first, adobe(1, 0), 16));
	expect_same("a profile between scans", with(&f, last, profile_part(1, 1), 21), with(&f, first, profile_part(1, 1), 21));
	expect_same("a profile behind the last scan", with(&f, behind, profile_part(1, 1), 21), with(&f, 0, NULL, 0));
	expect_same("a part of a profile between scans", with(&f, last, profile_part(1, 2), 21), with(&f, 0, NULL, 0));
	const File one = with(&f, first, profile_part(1, 2), 21), two = with(&f, last, profile_part(1, 1), 21);
	expect_same("another part between scans", with(&one, last + 21, profile_part(2, 2), 21), with(&f, 0, NULL, 0));
	expect_same("two profiles between scans", with(&two, last, profile_part(1, 1), 21), with(&f, 0, NULL, 0));
	free(one.data);
	free(two.data);
	free(f.data);
}

/* DNL segments behind the first scan, and heights in the header of the frame */
static void
check_heights(int channels, int scans, int progressive)
{
	const File f = make_small(channels, scans, progressive);
	const size_t frame = find_segment(&f, progressive ? 0xc2 : 0xc0, 0), behind = skip_scan(f.data, find_segment(&f, 0xda, 0) + 4, f.size);
	const uint8_t lines[6] = { 0xff, 0xdc, 0, 4, 0, f.h };
	expect_same("the same height again", with(&f, behind, lines, 6), with(&f, 0, NULL, 0));
	/* With each of these, the first scan is too long or too short, or seems to be right. */
	static const int others[] = { 0, 1, 8, 9, 24, 25, 32, 33, 500, 8192 };
	for (int i = 0; i < 10; i++) {
		File other = with(&f, behind, lines, 6);
		other.data[frame + 5] = others[i] >> 8;
		other.data[frame + 6] = others[i];
		expect_status("another height behind the first scan", other, 415);
	}
	File none = with(&f, 0, NULL, 0);
	none.data[frame + 5] = none.data[frame + 6] = 0;
	expect_status("no height", none, 422);
	free(f.data);
}

/* Without its codes, a sequential file has the typical ones. */
static void
check_typical_codes(void)
{
	const File f = make_small(3, 3, 0), progressive = make_small(3, 3, 1);
	File new[2] = { with(&f, 0, NULL, 0), with(&progressive, 0, NULL, 0) };
	for (int i = 0; i < 2; i++)
		for (size_t at; (at = find_segment(&new[i], 0xc4, 0)) < new[i].size;) {
			const size_t n = 2 + read16(new[i].data + at + 2);
			memmove(new[i].data + at, new[i].data + at + n, new[i].size - at - n);
			new[i].size -= n;
		}
	expect_same("typical codes", new[0], with(&f, 0, NULL, 0));
	expect_status("no codes in a progressive file", new[1], 422);
	free(f.data);
	free(progressive.data);
}

/* Factors outside the range of 1 to 4 */
static void
check_odd_factors(void)
{
	static const uint8_t odd[][3] = { { 0x51, 0x11, 0x11 }, { 0x11, 0x01, 0x11 } };
	const File f = make_small(3, 3, 0);
	for (int i = 0; i < 2; i++) {
		const File other = with(&f, 0, NULL, 0);
		for (int k = 0; k < 3; k++)
			other.data[find_segment(&f, 0xc0, 0) + 11 + 3 * k] = odd[i][k];
		expect_status("odd factors", other, 422);
	}
	free(f.data);
}

/* The last byte of a scan's header doesn't belong to the data: 0xff there and a zero
 * behind it aren't a byte of data. All blocks of this picture are gray, with two bits. */
static void
check_header_end(void)
{
	enum { SIDE = 400, BLOCKS = SIDE / 8 * SIDE / 8 };
	static const uint8_t data[BLOCKS / 4];
	uint8_t steps[69] = { 0xff, 0xdb, 0, 67 };
	memset(steps + 5, 1, 64);
	/* One code with one bit for the first coefficients, and one for the others */
	const uint8_t codes[4 + 2 * 18] = { 0xff, 0xc4, 0, 2 + 2 * 18, [5] = 1, [4 + 18] = 0x10, 1 };
	File f = { .w = SIDE, .h = SIDE };
	append(&f, "\377\330", 2);
	append(&f, steps, sizeof(steps));
	append(&f, (const uint8_t[]) { 0xff, 0xc0, 0, 11, 8, SIDE >> 8, SIDE & 255, SIDE >> 8, SIDE & 255, 1, 1, 0x11, 0 }, 13);
	append(&f, codes, sizeof(codes));
	append(&f, (const uint8_t[]) { 0xff, 0xda, 0, 8, 1, 1, 0, 0, 63, 0xff }, 10);
	append(&f, data, sizeof(data));
	append(&f, "\377\331", 2);
	for (int i = 0; i < 60; i++)
		check("a header that ends with 255", &f, SIDE, SIDE);
	free(f.data);
}

/* A block with all its coefficients has no code that ends it. Here the code
 * behind such a block looks like one, because the same bits mean that the next
 * first coefficient stays the same. FAR_VALUES: there are larger values behind many
 * zeros instead of zeros alone, also at the end of such a block. For a smaller
 * picture, not all of them are needed. LONG_RESTS: the blocks are almost empty, and
 * in front of restart markers there can be so many bytes without a meaning that
 * the input is filled several times with nothing else. */
enum { FULL_BLOCKS, FAR_VALUES, LONG_RESTS, BLOCK_KINDS };

static void
check_full_blocks(int kind)
{
	enum { BLOCKS = 20 };
	const int channels = some(2) ? 3 : 1, factor = channels == 3 ? 1 + (int) some(2) : 1, side = BLOCKS / factor * factor * 8;
	const int lumas = factor * factor, mcu = lumas + channels - 1, full = kind == LONG_RESTS ? 0 : some(100);
	const int far = kind == FAR_VALUES, run = far ? 8 + some(7) : 15, size = far ? 1 + some(9) : 0;
	const int interval = kind == LONG_RESTS || some(2) ? 1 + some(4) : 0;
	uint8_t steps[69] = { 0xff, 0xdb, 0, 67 };
	memset(steps + 5, 1, 64);
	Writer w = { .file = { .w = side, .h = side, .made_up = far } };
	File *const f = &w.file;
	append(f, "\377\330", 2);
	append(f, steps, sizeof(steps));
	append(f, (const uint8_t[]) { 0xff, 0xc0, 0, 8 + 3 * channels, 8, side >> 8, side & 255, side >> 8, side & 255, channels, 1, factor * 0x11, 0 }, 13);
	if (channels == 3)
		append(f, (const uint8_t[]) { 2, 0x11, 0, 3, 0x11, 0 }, 6);
	for (int table = 0; table < 2; table++) {
		/* 0: no change, 10: one of 1, 110: one of up to 3 */
		append(f, (const uint8_t[]) { 0xff, 0xc4, 0, 22, table, 1, 1, 1 }, 8);
		append(f, (const uint8_t[16]) { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2 } , 16);
		/* 0: the end of a block, 10: a coefficient of 1, 110: the same behind a zero, 1110: 16 zeros or a far one */
		append(f, (const uint8_t[]) { 0xff, 0xc4, 0, 23, 0x10 | table, 1, 1, 1, 1 }, 9);
		append(f, (const uint8_t[16]) { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x11, run << 4 | size }, 16);
	}
	append(f, (const uint8_t[]) { 0xff, 0xdd, 0, 4, 0, interval }, 6);
	append(f, (const uint8_t[]) { 0xff, 0xda, 0, 6 + 2 * channels, channels, 1, 0 }, 7);
	if (channels == 3)
		append(f, (const uint8_t[]) { 2, 0x11, 3, 0x11 }, 4);
	append(f, (const uint8_t[]) { 0, 63, 0 }, 3);
	int restarts = 0;
	for (int i = 0; i < BLOCKS / factor * (BLOCKS / factor) * mcu; i++) {
		if (i && interval && i % (interval * mcu) == 0) {
			end_bits(&w);
			if (!some(kind == LONG_RESTS ? 8 : 20))
				add_rest(f);
			append(f, (const uint8_t[]) { 0xff, 0xd0 + (restarts++ & 7) }, 2);
		}
		const int change = some(3);
		write_bits(&w, (4 << change >> 1) - 2, change + 1);
		write_bits(&w, some(4), change);
		int left = some(100) < (unsigned) full ? 63 : some(kind == LONG_RESTS ? 3 : 64);
		const int ends = left < 63;
		while (left > 0) {
			const int zero = left > 1 && !some(6), zeros = left > run && !some(far ? 4 : 20);
			write_bits(&w, zeros ? 14 : zero ? 6 : 2, zeros ? 4 : 2 + zero);
			write_bits(&w, some(1 << 16), zeros ? size : 1);
			left -= zeros ? run + 1 : 1 + zero;
		}
		if (ends)
			write_bits(&w, 0, 1);
	}
	end_bits(&w);
	append(f, "\377\331", 2);
	const int eighths = 1 + some(8);
	check(kind == LONG_RESTS ? "many bytes in front of markers" : "blocks with all coefficients", f, (side * eighths + 7) / 8, (side * eighths + 7) / 8);
	free(f->data);
}

static void
check_segments(void)
{
	check_header_end();
	for (int i = 0; i < 150; i++)
		check_full_blocks(i % BLOCK_KINDS);
	check_odd_factors();
	for (int i = 0; i < 4; i++) {
		check_places(3 + (i & 1), i >> 1);
		check_heights(3 + (i & 1), 3 + (i & 1), i >> 1);
	}
	check_heights(1, 1, 0);
	check_heights(3, 1, 0);
	check_typical_codes();
}

/* Often exactly the size of a reduced picture, and sometimes much less */
static int
choose_side(int side, int eighths)
{
	return some(5) ? (side * eighths + 7) / 8 : 1 + (int) some(some(3) ? side : smaller(side, 12));
}

/* A black picture of 8 x 8 pixels with as many scans as possible: one for each bit of each
 * coefficient. Further ones repeat the last coefficient. */
static File
many_scans(int more)
{
	static const uint8_t start[] = {
		0xff, 0xd8, 0xff, 0xc2, 0, 11, 8, 0, 8, 0, 8, 1, 1, 0x11, 0,
		/* Each code has a single symbol: the size 0, and the end of a block. */
		0xff, 0xc4, 0, 20, 0x00, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
		0xff, 0xc4, 0, 20, 0x10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
		0xff, 0xdb, 0, 67, 0,
	};
	File f = { .w = 8, .h = 8 };
	append(&f, start, sizeof(start));
	for (int i = 0; i < 64; i++)
		append(&f, &(uint8_t) { 1 }, 1);
	for (int i = 0; i < 64 * 14 + more; i++) {
		const int k = smaller(i / 14, 63), low = i < 64 * 14 ? 13 - i % 14 : 0, high = i < 64 * 14 && low < 13 ? low + 1 : 0;
		append(&f, (const uint8_t[]) { 0xff, 0xda, 0, 8, 1, 1, 0, k, k, high << 4 | low, 0x7f }, 11);
	}
	append(&f, (const uint8_t[]) { 0xff, 0xd9 }, 2);
	return f;
}

static void
check_many_scans(void)
{
	for (int more = 0; more < 2; more++) {
		File f = many_scans(more);
		Reference want;
		read_reference(&want, f.data, f.size);
		view.want = &want;
		const Result out = convert(f.data, f.size, (Image) { .bound_w = 8, .bound_h = 8, .target = PNG_OUT }, 0, 0);
		if (out.status != (more ? 422 : 0))
			fail("status %d for %d scans", out.status, 64 * 14 + more);
		free(out.data);
		drop_reference(&want);
		free(f.data);
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 3000);
	check_wide_steps();
	check_transforms(20 * n);
	check_large_sums();
	check_segments();
	check_many_scans();
	for (int i = 0; i < 50; i++)
		check_missing_scan();
	for (int i = 0; i < n; i++) {
		File f = i % 16 == 14 || i % 16 == 15 ? make_lossless(NULL) : make(i % 1000 == 500 ? NEARLY_EMPTY : i % 1000 == 900 ? EMPTY_BELOW : 0);
		if (!some(3))
			move_quantization(&f);
		if (!some(3))
			add_oddities(&f);
		if (i % 2)
			damage(&f);
		const int eighths = 1 + some(8), w = choose_side(f.w, eighths), h = choose_side(f.h, eighths);
		char name[100];
		snprintf(name, sizeof(name), "round %d, %dx%d to %dx%d%s", i, f.w, f.h, w, h, f.damaged ? ", damaged" : "");
		check(name, &f, w, h);
		free(f.data);
	}
	for (int i = 0; i <= n / 16; i++) {
		File other;
		const File f = make_lossless(&other);
		check("lossless with Huffman coding", &f, f.w, f.h);
		expect_same("lossless with arithmetic coding", other, f);
	}
	if (!sizes[6])
		fail("no file has blocks with 6 x 6 samples");
	/* It's 0.29 if all fractions are as frequent. */
	if (root_mean_square(&file_errors) > 0.33)
		fail("too many small errors");
	printf("jpeg: %ld files, %ld accepted, %ld with arithmetic coding, %ld with deep samples, others up to %.2f wrong (%.3f on average)\n",
		files, accepted, arithmetic, deep, errors.most, root_mean_square(&file_errors));
	printf("%ld as samples, %ld with planes, %ld in bands; blocks with 1, 2, 4, 6 and 8 samples: %ld %ld %ld %ld %ld; %ld MCUs from lanes in %ld calls\n",
		sample_files, by_planes, in_bands, sizes[1], sizes[2], sizes[4], sizes[6], sizes[8], lane_mcus, lane_calls);
	return finish();
}

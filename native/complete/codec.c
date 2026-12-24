/* Entry points of the module that both bundles share. The AVIF and HEIC codecs
 * are modules of their own. */
#include "../animation.h"
#include "../areas.h"
#include "../codec.h"
#include "flow.h"
#include "../jpeg-reader.h"
#include "../png-reader.h"
#include "../shrink.h"
#include "../svg/picture.h"
#include "../svg/svg.h"
#include "../webp.h"
#include <emscripten/emscripten.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jpeglib.h>
#include <jerror.h>
#include <png.h>

/* The last conversion, until free_output() */
typedef struct {
	int status;
	int w, h, source_w, source_h, frames, general;
	Output out;
	/* Only for SVG files: the cleaned file, and whether it is the same as the
	 * source */
	char *vector;
	size_t length;
	int safe;
} Result;
_Static_assert(sizeof(Result) == 52, "Update core.mjs when changing the wasm32 result ABI");
static Result last;

static void
swap_rb(uint8_t *pixels, size_t length)
{
	for (size_t i = 0; i < length; i += 4) {
		uint8_t t = pixels[i];
		pixels[i] = pixels[i + 2];
		pixels[i + 2] = t;
	}
}

int
save_profile(Image *img, const uint8_t *p, size_t n)
{
	/* Only RGB profiles describe the decoded BGRA frame. Never attach
	 * a gray or CMYK profile to an RGB result. Bound opaque metadata.
	 * libpng refuses to write a profile whose size does not fit. */
	if (n < 132 || n > MOST_PROFILE || memcmp(p + 16, "RGB ", 4) ||
		memcmp(p + 36, "acsp", 4) || png_get_uint_32(p) != n || (p[8] > 3 && n & 3) || img->profile.size)
		return 0;
	WebPData profile = { p, n };
	return WebPDataCopy(&profile, &img->profile) ? 0 : 413;
}

/* The coefficients of a component. libjpeg asks its memory manager for them. */
struct jvirt_barray_control {
	size_t start;                /* in a row of MCUs, in bytes */
	int across, down;            /* blocks in a row of MCUs */
	JBLOCKROW row[2];
};

typedef struct {
	struct jpeg_error_mgr err;
	jmp_buf env;
	struct jpeg_compress_struct c;
	struct jpeg_destination_mgr to;
	Output *out;
	size_t room;                 /* of its last piece */
	uint8_t *blocks[1024];       /* the coefficients of each row of MCUs */
	int extra;                   /* the rows of these with their own memory */
	struct jvirt_barray_control array[3];
	int arrays;
	uint8_t *row;
} JpegWriter;

static void
jpeg_error(j_common_ptr c)
{
	JpegWriter *w = (JpegWriter *) c->err;
	longjmp(w->env, 1);
}

static void
jpeg_open_piece(j_compress_ptr c)
{
	JpegWriter *w = (JpegWriter *) c->err;
	w->to.next_output_byte = output_space(w->out, 1, &w->room);
	if (!w->to.next_output_byte)
		ERREXIT(c, JERR_OUT_OF_MEMORY);
	w->to.free_in_buffer = w->room;
}

static boolean
jpeg_next_piece(j_compress_ptr c)
{
	JpegWriter *w = (JpegWriter *) c->err;
	output_used(w->out, w->room);
	jpeg_open_piece(c);
	return TRUE;
}

static void
jpeg_close_piece(j_compress_ptr c)
{
	JpegWriter *w = (JpegWriter *) c->err;
	output_used(w->out, w->room - w->to.free_in_buffer);
}

/* All coefficients of a row of MCUs follow each other. */
static jvirt_barray_ptr
jpeg_array(j_common_ptr c, int pool, boolean zero, JDIMENSION across, JDIMENSION rows, JDIMENSION down)
{
	JpegWriter *w = (JpegWriter *) c->err;
	struct jvirt_barray_control *const a = &w->array[w->arrays], *const before = w->arrays++ ? a - 1 : NULL;
	*a = (struct jvirt_barray_control) { .across = across, .down = down,
		.start = before ? before->start + before->across * before->down * sizeof(JBLOCK) : 0 };
	return a;
}

static JBLOCKARRAY
jpeg_blocks(j_common_ptr c, jvirt_barray_ptr a, JDIMENSION row, JDIMENSION rows, boolean writable)
{
	const JpegWriter *w = (JpegWriter *) c->err;
	a->row[0] = (JBLOCKROW) (w->blocks[row / a->down] + a->start);
	a->row[1] = a->row[0] + a->across;
	return a->row;
}

/* Choose where the coefficients go. They need more memory than the pixels, so
 * the first rows of MCUs get their own. The others replace pixels. It's proven
 * that they never reach one which is still needed, see InPlace in Claims.lean. */
static int
place_blocks(JpegWriter *w, const Image *img, int unit)
{
	const int row = coefficient_row(img->width, unit), extra = extra_rows(img->width, img->height, unit);
	for (; w->extra < extra; w->extra++)
		if (!(w->blocks[w->extra] = malloc(row)))
			return 0;
	for (int i = extra; i < mcu_rows(img->height, unit); i++)
		w->blocks[i] = img->frame + (i - extra) * row;
	return 1;
}

static int
write_jpeg(Image *img, int q, JpegWriter *w)
{
	const int width = img->width, height = img->height;
	/* The side of an MCU. The colors have half the size below quality 90. */
	const int unit = q < 90 ? 16 : 8;
	if (!place_blocks(w, img, unit))
		return 413;
	struct jpeg_compress_struct *c = &w->c;
	c->err = jpeg_std_error(&w->err);
	c->err->error_exit = jpeg_error;
	if (setjmp(w->env))
		return c->err->msg_code == JERR_OUT_OF_MEMORY ? 413 : 500;
	jpeg_create_compress(c);
	w->to.init_destination = jpeg_open_piece;
	w->to.empty_output_buffer = jpeg_next_piece;
	w->to.term_destination = jpeg_close_piece;
	c->dest = &w->to;
	c->mem->request_virt_barray = jpeg_array;
	c->mem->access_virt_barray = jpeg_blocks;
	c->image_width = width;
	c->image_height = height;
	c->input_components = 3;
	c->in_color_space = JCS_EXT_BGR;
	jpeg_set_defaults(c);
	jpeg_set_quality(c, q, TRUE);
	if (unit == 8)
		c->comp_info[0].h_samp_factor = c->comp_info[0].v_samp_factor = 1;
	if (img->target == JPEG_OUT)
		jpeg_simple_progression(c);
	c->optimize_coding = TRUE;
	w->row = malloc(3 * width);
	if (!w->row)
		return 413;
	jpeg_start_compress(c, TRUE);
	if (img->profile.size)
		jpeg_write_icc_profile(c, img->profile.bytes, img->profile.size);
	while (c->next_scanline < c->image_height) {
		const uint8_t *p = img->frame + c->next_scanline * 4 * width;
		/* JPEG has no alpha. Composite onto opaque white. */
		for (int x = 0; x < width; x++, p += 4)
			for (int j = 0; j < 3; ++j)
				w->row[3 * x + j] = 255 - ((255 - p[j]) * p[3] + 127) / 255;
		jpeg_write_scanlines(c, &w->row, 1);
	}
	jpeg_finish_compress(c);
	return 0;
}

static void
append_png(png_structp png, png_bytep block, size_t size)
{
	if (!output_write(png_get_io_ptr(png), block, size))
		png_error(png, "Out of memory");
}

/* libpng has no other reason to fail than a lack of memory. */
static int
write_png(Image *img, png_structp png, png_infop info, Output *out)
{
	if (setjmp(png_jmpbuf(png)))
		return 413;
	png_set_write_fn(png, out, append_png, NULL);
	int opaque = img->target != PNG_FRAME;
	for (int i = 3; opaque && i < img->width * img->height * 4; i += 4)
		opaque = img->frame[i] == 255;
	png_set_IHDR(png, info, img->width, img->height, 8,
		opaque ? PNG_COLOR_TYPE_RGB : PNG_COLOR_TYPE_RGB_ALPHA,
		PNG_INTERLACE_NONE, PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
	if (img->profile.size)
		png_set_iCCP(png, info, "ICC", 0, img->profile.bytes, img->profile.size);
	png_write_info(png, info);
	if (opaque)
		png_set_filler(png, 0, PNG_FILLER_AFTER);
	png_set_bgr(png);
	for (int y = 0; y < img->height; y++)
		png_write_row(png, img->frame + 4 * y * img->width);
	png_write_end(png, NULL);
	return 0;
}

int
encode_still(Image *img, WebPConfig *config, Output *out)
{
	free_source(img);
	if (img->target == WEBP_OUT) {
		if (!img->planes)
			prepare_encoding(img, config);
		return encode_webp(config, img, out);
	}
	if (img->target == RGBA_OUT) {
		const size_t size = 4 * img->width * img->height;
		uint8_t *const pixels = img->frame;
		swap_rb(pixels, size);
		img->frame = NULL;
		return output_take(out, pixels, size) ? 0 : 413;
	}
	if (img->target == PNG_OUT || img->target == PNG_FRAME) {
		png_structp png = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
		if (!png)
			return 413;
		png_infop info = png_create_info_struct(png);
		const int status = info ? write_png(img, png, info, out) : 413;
		png_destroy_write_struct(&png, &info);
		return status;
	}
	JpegWriter w = { .out = out };
	const int status = write_jpeg(img, (int) config->quality, &w);
	jpeg_destroy_compress(&w.c);
	free(w.row);
	while (w.extra)
		free(w.blocks[--w.extra]);
	return status;
}

static int
configuration(WebPConfig *config, int quality, int effort, int lossless)
{
	if (quality < 1 || quality > 100 || effort < 0 || effort > 6)
		return 400;
	static const float search[] = { 1, 20, 30, 40, 50, 75, 100 };
	if (!WebPConfigPreset(config, WEBP_PRESET_DEFAULT, lossless ? search[effort] : quality))
		return 500;
	config->method = effort;
	config->lossless = config->exact = lossless;
	if (lossless && effort == 0 && !WebPConfigLosslessPreset(config, 0))
		return 500;
	return 0;
}

/* Free everything except for the result. */
static const Result *
finish(Image *img, Output *out, int status)
{
	free_source(img);
	free_frame(img);
	free(img->planes);
	if (!status && img->profile.size && img->target == WEBP_OUT)
		status = add_rgb_profile(&img->profile, img->width, img->height, out);
	WebPDataClear(&img->profile);
	if (!status && img->budget && out->size >= img->budget)
		status = 204;
	if (status)
		output_clear(out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h,
		img->frames, img->general, .out = *out };
	return &last;
}

EMSCRIPTEN_KEEPALIVE
void
free_output(void)
{
	output_clear(&last.out);
	free(last.vector);
	last.vector = NULL;
}

/* RGBA pixels in the place of a file */
static int
convert_pixels(Image *img, int w, int h, int orientation, int kernel, WebPConfig *config, Output *out)
{
	if (orientation < 1 || orientation > 8 || kernel < KERNEL_LANCZOS || kernel > KERNEL_GRID)
		return 400;
	img->kernel = kernel;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	/* Frames of animations have averages, or points if those can't be calculated,
	 * like in WebP files. */
	if (kernel == KERNEL_AREA && !areas_fit(h, img->height))
		img->kernel = KERNEL_GRID;
	if (img->len != (size_t) w * h * 4)
		return 422;
	img->scratch = img->src;
	img->src = NULL;
	swap_rb(img->scratch, img->len);
	status = from_pixels(img, w, h, orientation, 1);
	return status ? status : encode_still(img, config, out);
}

static int convert_animation(Image *img, WebPConfig *config, Output *out);

static int
convert_file(Image *img, WebPConfig *config, Output *out)
{
	const uint8_t *const data = img->src;
	const size_t len = img->len;
	if (len >= 6 && (!memcmp(data, "GIF89a", 6) || !memcmp(data, "GIF87a", 6)))
		return convert_gif(img, config, out);
	int status;
	if (len >= 4 && ((data[0] == 'I' && data[1] == 'I') || (data[0] == 'M' && data[1] == 'M')))
		status = decode_tiff(img);
	else
		status = decode_still(img);
	if (status == 416)
		return convert_animation(img, config, out);
	return status ? status : encode_still(img, config, out);
}

/* Convert a file, or pixels with these sides. The data comes from malloc()
 * and is freed. If this fails because memory ran out, a careful attempt in
 * another instance succeeds. */
EMSCRIPTEN_KEEPALIVE
const Result *
proxy_convert(uint8_t *data, size_t len, int x, int y, int quality, int effort, int target,
	int rw, int rh, size_t budget, int orientation, int kernel, int careful)
{
	Image img = { .src = data, .len = len, .type = rw || !len ? 0 : data[0],
		.bound_w = x, .bound_h = y, .frames = 1, .target = target, .budget = budget, .general = !!rw, .careful = careful,
		.lossless = quality == 100 && target == WEBP_OUT };
	WebPConfig config;
	Output out = { 0 };
	int status = configuration(&config, quality, effort, img.lossless);
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || target < WEBP_OUT || target > PNG_FRAME)
		status = 400;
	if (!status && !rw && len > MOST_FILE)
		status = 413;
	if (!status)
		status = rw ? convert_pixels(&img, rw, rh, orientation, kernel, &config, &out) : convert_file(&img, &config, &out);
	return finish(&img, &out, status);
}

EMSCRIPTEN_KEEPALIVE
Flow *
flow_new(int x, int y, int quality)
{
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || quality < 1 || quality > 100)
		return NULL;
	Flow *f = calloc(1, sizeof(*f));
	if (!f)
		return NULL;
	f->quality = quality;
	f->image = (Image) { .bound_w = x, .bound_h = y,
		.frames = 1, .target = WEBP_OUT, .lossless = quality == 100 };
	return f;
}

EMSCRIPTEN_KEEPALIVE
uint8_t *
flow_reserve(Flow *f, size_t size)
{
	Image *img = &f->image;
	if (size == 0 || size > MOST_FILE - img->len)
		return NULL;
	if (img->len + size > f->capacity) {
		size_t next = f->capacity ? 2 * f->capacity : 16384;
		if (next < img->len + size)
			next = img->len + size;
		if (next > MOST_FILE)
			next = MOST_FILE;
		uint8_t *src = realloc(img->src, next);
		if (!src)
			return NULL;
		img->src = src;
		f->capacity = next;
	}
	return img->src + img->len;
}

static int
push_png(Flow *f)
{
	if (!f->decoder && !(f->decoder = png_reader_new()))
		return 413;
	const int status = png_reader_push(f->decoder, &f->image, 0);
	f->rows = png_reader_rows(f->decoder);
	f->ready = !status;
	return status == PNG_MORE ? 0 : status;
}

static int
push_jpeg(Flow *f)
{
	if (!f->decoder && !(f->decoder = jpeg_reader_new()))
		return 413;
	const int status = jpeg_reader_push(f->decoder, &f->image, 0);
	f->rows = jpeg_reader_rows(f->decoder);
	f->ready = !status;
	return status == JPEG_MORE ? 0 : status;
}

EMSCRIPTEN_KEEPALIVE
int
flow_push(Flow *f, size_t size)
{
	Image *img = &f->image;
	if (!size || size > f->capacity - img->len)
		return -1;
	img->len += size;
	img->type = img->src[0];
	/* JPEG and PNG files can go on after the end of the image, for example
	 * with a gain map. */
	if (f->ready)
		return img->type == 'G' ? -1 : f->rows;
	if (img->len < 13)
		return 0;
	int status;
	if (img->type == 0x89)
		status = push_png(f);
	else if (img->type == 0xff)
		status = push_jpeg(f);
	else if (!memcmp(img->src, "GIF89a", 6) || !memcmp(img->src, "GIF87a", 6)) {
		if (!f->decoder && configuration(&f->config, f->quality, img->lossless ? 1 : 2, img->lossless))
			return -1;
		status = push_gif(f);
	}
	else
		return -1;
	return status ? -1 : f->rows;
}

static void
flow_release(Flow *f)
{
	if (!f->decoder)
		return;
	switch (f->image.type) {
	case 0x89: png_reader_free(f->decoder); break;
	case 0xff: jpeg_reader_free(f->decoder); break;
	case 'G': drop_gif(f->decoder); break;
	}
	f->decoder = NULL;
}

EMSCRIPTEN_KEEPALIVE
const Result *
flow_finish(Flow *f, int effort)
{
	Image *img = &f->image;
	Output out = { 0 };
	int status = f->ready ? 0 : 422;
	flow_release(f);
	img->budget = img->len;
	if (!status && img->animated) {
		out = f->movie;
		f->movie = (Output) { 0 };
	}
	else if (!status) {
		status = configuration(&f->config, f->quality, effort, img->lossless);
		if (!status)
			status = encode_still(img, &f->config, &out);
	}
	finish(img, &out, status);
	*img = (Image) { 0 };
	f->capacity = 0;
	f->ready = 0;
	return &last;
}

EMSCRIPTEN_KEEPALIVE
void
flow_drop(Flow *f)
{
	if (f) {
		flow_release(f);
		free_source(&f->image);
		free_frame(&f->image);
		free(f->image.planes);
		WebPDataClear(&f->image.profile);
		output_clear(&f->movie);
		free(f);
	}
}

/* Animations except for GIF files are uncommon. Accept a stream
 * of composed canvases and never queue the uncompressed animation. */
typedef struct {
	Image img;
	WebPConfig config;
	Movie *movie;
	int index;
	unsigned loops;
} Sequence;

static int
sequence_init(Sequence *s, int w, int h, int frames, unsigned loops, uint32_t background, int orientation)
{
	Image *img = &s->img;
	if (orientation < 1 || orientation > 8)
		return 400;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	if (!acceptable_frames(frames, w, h, img->width, img->height))
		return 413;
	img->general = img->animated = 1;
	img->frames = frames;
	/* The plan for animations has no memory for a Lanczos filter. */
	img->kernel = areas_fit(h, img->height) ? KERNEL_AREA : KERNEL_GRID;
	if ((status = prepare(img, w, h, orientation, 1)))
		return status;
	s->loops = loops;
	s->movie = movie_new(img, &s->config, background);
	return s->movie ? 0 : 413;
}

static int
sequence_add(Sequence *s, const uint8_t *bgra, int duration)
{
	Image *img = &s->img;
	if (s->index >= img->frames || duration < 0 || duration > 0xffffff)
		return 422;
	++s->index;
	if (!movie_remember(s->movie))
		return 413;
	const Rect all = { 0, 0, img->width, img->height };
	const Rect changed = img->filter ? resize_update(img->filter, bgra, img->frame)
		: copy_update(bgra, img->width, all, img->frame);
	return movie_add(s->movie, duration, changed, 0);
}

static int
sequence_finish(Sequence *s, Output *out)
{
	if (s->index != s->img.frames)
		return 422;
	return movie_finish(s->movie, s->loops, out);
}

static int
animation_open(Animation *a, const uint8_t *src, size_t len, int rgba)
{
	return src[0] == 0x89 ? apng_open(a, src, len, rgba) : webp_open(a, src, len, rgba);
}

static int
animation_next(Animation *a, int *duration)
{
	return a->data[0] == 0x89 ? apng_next(a, duration) : webp_next(a, duration);
}

static void
animation_close(Animation *a)
{
	if (a->data[0] == 0x89)
		apng_close(a);
	else
		webp_close(a);
}

/* An animation with only one frame is a still picture. */
static int
only_frame(Animation *a, Image *img)
{
	img->transpose = a->orientation >= 5;
	img->general = 1;
	int duration, status = dimensions(img, a->w, a->h);
	if (!status)
		status = animation_next(a, &duration);
	if (status)
		return status;
	img->scratch = (uint8_t *) a->canvas;
	a->canvas = NULL;
	return from_pixels(img, a->w, a->h, a->orientation, 1);
}

static int
all_frames(Animation *a, Image *img, const WebPConfig *config, Output *out)
{
	Sequence s = { .img = *img, .config = *config };
	int status = sequence_init(&s, a->w, a->h, a->frames, a->plays, a->background, a->orientation);
	for (int i = 0, duration; !status && i < a->frames; i++) {
		status = animation_next(a, &duration);
		/* It counts for the size of the result, but still belongs to the animation. */
		s.img.profile = a->profile;
		if (!status)
			status = sequence_add(&s, (const uint8_t *) a->canvas, duration);
	}
	if (!status)
		status = sequence_finish(&s, out);
	movie_free(s.movie);
	*img = s.img;
	return status;
}

static int
convert_animation(Image *img, WebPConfig *config, Output *out)
{
	Animation a;
	int status = animation_open(&a, img->src, img->len, 0);
	const int still = a.frames == 1;
	if (!status && !still && img->target != WEBP_OUT)
		status = 409;
	if (!status)
		status = still ? only_frame(&a, img) : all_frames(&a, img, config, out);
	img->profile = a.profile;
	WebPDataInit(&a.profile);
	animation_close(&a);
	return status || !still ? status : encode_still(img, config, out);
}

EMSCRIPTEN_KEEPALIVE
void
sequence_free(Sequence *s)
{
	if (!s)
		return;
	free_source(&s->img);
	free_frame(&s->img);
	movie_free(s->movie);
	free(s);
}

EMSCRIPTEN_KEEPALIVE
Sequence *
sequence_new(int w, int h, int n, unsigned loops, int x, int y, int q, int effort, int orientation, int careful)
{
	Sequence *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	s->img.bound_w = x;
	s->img.bound_h = y;
	s->img.lossless = q == 100;
	s->img.careful = careful;
	if (x < 0 || y < 0 || x > 8192 || y > 8192 ||
		configuration(&s->config, q, effort, q == 100) ||
		sequence_init(s, w, h, n, loops, 0, orientation)) {
		sequence_free(s);
		return NULL;
	}
	return s;
}

EMSCRIPTEN_KEEPALIVE
int
sequence_push(Sequence *s, uint8_t *data, size_t size, int duration)
{
	if (size != s->img.source_w * s->img.source_h * 4)
		return 422;
	swap_rb(data, size);
	return sequence_add(s, data, duration);
}

EMSCRIPTEN_KEEPALIVE
const Result *
sequence_output(Sequence *s)
{
	const Image *img = &s->img;
	Output out = { 0 };
	const int status = sequence_finish(s, &out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h, img->frames, 1, .out = out };
	return &last;
}

/* Convert an SVG file. `needed` is from svg.h. Without DRAW_PIXELS, there is no
 * output but the size and the cleaned file. The data comes from malloc() and is
 * freed. */
EMSCRIPTEN_KEEPALIVE
const Result *
svg_convert(uint8_t *data, size_t len, int x, int y, int quality, int effort, int target, int needed)
{
	Image img = { .type = '<', .frames = 1, .target = target, .general = 1, .lossless = quality == 100 && target == WEBP_OUT };
	WebPConfig config;
	Output out = { 0 };
	Drawing g;
	int status = open_drawing(&g, (char *) data, len, x, y, needed);
	if (!status && needed != DRAW_VECTOR)
		status = g.status;
	img.width = g.width;
	img.height = g.height;
	img.source_w = g.original_width;
	img.source_h = g.original_height;
	if (!status && needed & DRAW_PIXELS) {
		img.frame = (uint8_t *) g.pixels;
		g.pixels = NULL;
		status = configuration(&config, quality, effort, img.lossless);
		if (!status)
			status = encode_still(&img, &config, &out);
	}
	finish(&img, &out, status);
	last.vector = g.vector;
	last.length = g.length;
	last.safe = g.safe;
	g.vector = NULL;
	close_drawing(&g);
	return &last;
}

/* A picture inside of an SVG file, see picture.h */
int
decode_picture(uint8_t *file, size_t length, int across, int down, Picture *p)
{
	Image img = { .src = file, .len = length, .bound_w = across, .bound_h = down, .frames = 1, .target = RGBA_OUT };
	int status = length && file[0] == 'G' ? read_first_frame(&img) : decode_still(&img);
	if (status == 416) {
		Animation a;
		status = animation_open(&a, img.src, img.len, 0);
		if (!status)
			status = only_frame(&a, &img);
		animation_close(&a);
	}
	free_source(&img);
	WebPDataClear(&img.profile);
	if (status) {
		free_frame(&img);
		return status;
	}
	p->pixels = (uint32_t *) img.frame;
	p->across = img.width;
	p->down = img.height;
	return 0;
}

/* Like gif_open() and gif_next(): draw the frames on an RGBA canvas. */
EMSCRIPTEN_KEEPALIVE
Animation *
movie_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
{
	Animation *a = malloc(sizeof(*a));
	if (!a) {
		meta[0] = 413;
		return NULL;
	}
	Image img = { .bound_w = x, .bound_h = y };
	int status = animation_open(a, src, len, 1);
	if (!status) {
		img.transpose = a->orientation >= 5;
		status = dimensions(&img, a->w, a->h);
		if (!status && !acceptable_frames(a->frames, a->w, a->h, img.width, img.height))
			status = 413;
		memcpy(meta, (const uint32_t[]) { a->w, a->h, a->frames, a->plays, 0, 0, a->orientation }, 7 * sizeof(*meta));
	}
	if (status) {
		meta[0] = status;
		animation_close(a);
		free(a);
		return NULL;
	}
	return a;
}

EMSCRIPTEN_KEEPALIVE
const uint32_t *
movie_next(Animation *a, unsigned index, uint32_t *time)
{
	int duration = 0;
	const int status = index != (unsigned) a->index ? 500 : animation_next(a, &duration);
	time[0] = status ? status : duration;
	return status ? NULL : a->canvas;
}

EMSCRIPTEN_KEEPALIVE
void
movie_close(Animation *a)
{
	animation_close(a);
	free(a);
}

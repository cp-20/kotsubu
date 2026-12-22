/* Shared raster codec entry point for both Kotsubu bundles. The general
 * readers and AVIF/HEIC codecs are independent WebAssembly modules. */
#include "../codec.h"
#include "flow.h"
#include <emscripten/emscripten.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jpeglib.h>
#include <png.h>
#include <webp/demux.h>
#include <webp/mux.h>

typedef struct {
	uint8_t *data;
	size_t size;
	int w, h, source_w, source_h, frames, general, orientation;
} Result;
_Static_assert(sizeof(Result) == 36, "Update core.mjs when changing the wasm32 result ABI");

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
	 * a gray or CMYK profile to an RGB result. Bound opaque metadata. */
	if (n < 132 || n > 256 * 1024 || memcmp(p + 16, "RGB ", 4) ||
		memcmp(p + 36, "acsp", 4) || png_get_uint_32(p) != n || img->profile.size)
		return 0;
	WebPData profile = { p, n };
	return WebPDataCopy(&profile, &img->profile) ? 0 : 413;
}

typedef struct {
	struct jpeg_error_mgr err;
	jmp_buf env;
	struct jpeg_compress_struct c;
	uint8_t *row, *buffer;
	unsigned long size;
} JpegWriter;

static void
jpeg_error(j_common_ptr c)
{
	JpegWriter *w = (JpegWriter *) c->err;
	longjmp(w->env, 1);
}

static int
write_jpeg(Image *img, int q, JpegWriter *w)
{
	struct jpeg_compress_struct *c = &w->c;
	c->err = jpeg_std_error(&w->err);
	c->err->error_exit = jpeg_error;
	if (setjmp(w->env))
		return 422;
	jpeg_create_compress(c);
	jpeg_mem_dest(c, &w->buffer, &w->size);
	c->image_width = img->width;
	c->image_height = img->height;
	c->input_components = 3;
	c->in_color_space = JCS_EXT_BGR;
	jpeg_set_defaults(c);
	jpeg_set_quality(c, q, TRUE);
	if (q >= 90)
		c->comp_info[0].h_samp_factor = c->comp_info[0].v_samp_factor = 1;
	if (img->target == JPEG_OUT)
		jpeg_simple_progression(c);
	c->optimize_coding = TRUE;
	w->row = malloc(3 * img->width);
	if (!w->row)
		return 413;
	jpeg_start_compress(c, TRUE);
	if (img->profile.size)
		jpeg_write_icc_profile(c, img->profile.bytes, img->profile.size);
	while (c->next_scanline < c->image_height) {
		const uint8_t *p = img->frame + c->next_scanline * 4 * img->width;
		/* JPEG has no alpha. Composite onto opaque white. */
		for (int x = 0; x < img->width; x++, p += 4)
			for (int j = 0; j < 3; ++j)
				w->row[3 * x + j] = 255 - ((255 - p[j]) * p[3] + 127) / 255;
		if (jpeg_write_scanlines(c, &w->row, 1) != 1)
			return 422;
	}
	jpeg_finish_compress(c);
	return 0;
}

typedef struct {
	uint8_t *data;
	size_t capacity, used;
} PngWriter;

static void
append_png(png_structp png, png_bytep block, size_t size)
{
	PngWriter *w = png_get_io_ptr(png);
	if (size > (12u << 20) - w->used)
		png_error(png, "PNG too large");
	if (w->used + size > w->capacity) {
		w->capacity = (w->used + size) * 3 / 2 + 512;
		uint8_t *more = realloc(w->data, w->capacity);
		if (!more)
			png_error(png, "PNG allocation failed");
		w->data = more;
	}
	memcpy(w->data + w->used, block, size);
	w->used += size;
}

static int
write_png(Image *img, png_structp png, png_infop info, PngWriter *w)
{
	if (setjmp(png_jmpbuf(png)))
		return 422;
	png_set_write_fn(png, w, append_png, NULL);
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
encode_still(Image *img, WebPConfig *config, WebPData *out)
{
	if (img->target == WEBP_OUT) {
		prepare_encoding(img, config, 0);
		return encode_rect(config, img->frame, img->width * 4,
			img->width, img->height, &img->frame, out);
	}
	if (img->target == RGBA_OUT) {
		out->size = img->width * img->height * 4;
		swap_rb(img->frame, out->size);
		out->bytes = img->frame;
		img->frame = NULL;
		return 0;
	}
	if (img->target == PNG_OUT || img->target == PNG_FRAME) {
		PngWriter w = { 0 };
		png_structp png = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
		if (!png)
			return 413;
		png_infop info = png_create_info_struct(png);
		int status = info ? write_png(img, png, info, &w) : 413;
		png_destroy_write_struct(&png, &info);
		out->bytes = w.data;
		out->size = w.used;
		return status;
	}
	JpegWriter w = { 0 };
	int status = write_jpeg(img, (int) config->quality, &w);
	jpeg_destroy_compress(&w.c);
	free(w.row);
	out->bytes = w.buffer;
	out->size = w.size;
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

static int
finish(Image *img, WebPData *encoded, int status, Result *result)
{
	resize_free(img->filter);
	free(img->scratch);
	free(img->frame);
	if (!status && img->profile.size && img->target == WEBP_OUT)
		status = add_rgb_profile(&img->profile, encoded);
	WebPDataClear(&img->profile);
	if (!status && img->budget && encoded->size >= img->budget)
		status = 204;
	if (status)
		WebPDataClear(encoded);
	*result = (Result) { (uint8_t *) encoded->bytes, encoded->size, img->width,
		img->height, img->source_w, img->source_h, img->frames, img->general, img->orientation };
	return status;
}

/* A decoded input pixel buffer is RGBA. A compressed input has rw=rh=0.
 * This function never borrows an input pointer beyond the call. */
EMSCRIPTEN_KEEPALIVE
int
proxy_convert(uint8_t *data, size_t len, int x, int y, int quality, int effort, int target,
	int rw, int rh, size_t budget, Result *result, int orientation, int kernel)
{
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || target < WEBP_OUT || target > PNG_FRAME)
		return 400;
	if (!len || (!rw && len > (8u << 20)))
		return 413;
	Image img = { .src = data, .len = len, .size = x == y ? x : 0, .bound_w = x, .bound_h = y,
		.frames = 1, .target = target, .budget = budget, .lossless = quality == 100 && target == WEBP_OUT };
	WebPConfig config;
	int status = configuration(&config, quality, effort, img.lossless);
	if (status)
		return status;
	WebPData out = { 0 };
	if (!rw && len >= 6 && (!memcmp(data, "GIF89a", 6) || !memcmp(data, "GIF87a", 6))) {
		status = convert_gif(&img, &config, &out);
		return finish(&img, &out, status, result);
	}
	if (rw) {
		img.general = 1;
		if (orientation < 1 || orientation > 8 || kernel < KERNEL_LANCZOS || kernel > KERNEL_GRID)
			return 400;
		img.kernel = kernel;
		img.transpose = orientation >= 5;
		status = dimensions(&img, rw, rh);
		if (!status && len != (size_t) rw * rh * 4)
			status = 422;
		if (!status) {
			img.scratch = malloc(len);
			if (!img.scratch)
				status = 413;
			else {
				memcpy(img.scratch, data, len);
				swap_rb(img.scratch, len);
				status = from_pixels(&img, rw, rh, orientation, 1);
			}
		}
	}
	else if (len >= 4 && ((data[0] == 'I' && data[1] == 'I') ||
		(data[0] == 'M' && data[1] == 'M')))
		status = decode_tiff(&img);
	else {
		status = decode_still(&img);
		if (status == 415 && len >= 12 && !memcmp(data, "RIFF", 4) &&
			!memcmp(data + 8, "WEBP", 4)) {
			status = decode_webp_animation(&img, &config, &out);
			return finish(&img, &out, status, result);
		}
	}
	resize_free(img.filter);
	img.filter = NULL;
	free(img.scratch);
	img.scratch = NULL;
	if (!status)
		status = encode_still(&img, &config, &out);
	return finish(&img, &out, status, result);
}

enum { FLOW_LIMIT = 8u << 20 };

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
	f->image = (Image) { .size = x == y ? x : 0, .bound_w = x, .bound_h = y,
		.frames = 1, .target = WEBP_OUT, .lossless = quality == 100 };
	return f;
}

EMSCRIPTEN_KEEPALIVE
uint8_t *
flow_reserve(Flow *f, size_t size)
{
	Image *img = &f->image;
	if (size == 0 || size > FLOW_LIMIT - img->len)
		return NULL;
	if (img->len + size > f->capacity) {
		size_t next = f->capacity ? 2 * f->capacity : 16384;
		if (next < img->len + size)
			next = img->len + size;
		if (next > FLOW_LIMIT)
			next = FLOW_LIMIT;
		uint8_t *src = realloc(img->src, next);
		if (!src)
			return NULL;
		img->src = src;
		f->capacity = next;
	}
	return img->src + img->len;
}

EMSCRIPTEN_KEEPALIVE
int
flow_push(Flow *f, size_t size)
{
	Image *img = &f->image;
	if (!size || size > f->capacity - img->len)
		return -1;
	img->len += size;
	/* Match jpeg_mem_src, which reads the primary image through its
	 * first EOI. A gain map in an MPF JPEG can arrive in later reads. */
	if (f->ready)
		return img->src[0] == 0xff ? f->rows : -1;
	if (img->len < 13)
		return 0;
	int status;
	if (img->src[0] == 0x89)
		status = push_png(f);
	else if (img->src[0] == 0xff)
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
	switch (f->image.src[0]) {
	case 0x89: drop_png(f->decoder); break;
	case 0xff: drop_jpeg(f->decoder); break;
	case 'G': drop_gif(f->decoder); break;
	}
	f->decoder = NULL;
}

EMSCRIPTEN_KEEPALIVE
int
flow_finish(Flow *f, int effort, Result *result)
{
	if (!f->ready)
		return 422;
	flow_release(f);
	Image *img = &f->image;
	img->budget = img->len;
	WebPData encoded = f->movie;
	WebPDataInit(&f->movie);
	int status = 0;
	if (!img->animated) {
		resize_free(img->filter);
		img->filter = NULL;
		free(img->scratch);
		img->scratch = NULL;
		status = configuration(&f->config, f->quality, effort, img->lossless);
		if (!status)
			status = encode_still(img, &f->config, &encoded);
	}
	status = finish(img, &encoded, status, result);
	free(img->src);
	*img = (Image) { 0 };
	f->capacity = 0;
	f->ready = 0;
	return status;
}

EMSCRIPTEN_KEEPALIVE
void
flow_drop(Flow *f)
{
	if (f) {
		flow_release(f);
		Image *img = &f->image;
		resize_free(img->filter);
		free(img->scratch);
		free(img->frame);
		free(img->src);
		WebPDataClear(&img->profile);
		WebPDataClear(&f->movie);
		free(f);
	}
}

/* APNG, animated WebP and AVIF sequences are uncommon. Accept a stream
 * of composed canvases and never queue the uncompressed animation. */
typedef struct {
	Image img;
	WebPConfig config;
	WebPMux *mux;
	int index;
	size_t encoded;
} Sequence;

static int
sequence_init(Sequence *s, int w, int h, int frames, int loops, uint32_t background, int orientation)
{
	Image *img = &s->img;
	if (orientation < 1 || orientation > 8)
		return 400;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	if (loops < 0 || loops > 65535 || frames < 1 || frames > 1000 ||
		frames > (64u << 20) / (w * h) ||
		frames > (16u << 20) / (img->width * img->height))
		return 413;
	img->general = img->animated = 1;
	img->frames = frames;
	img->kernel = KERNEL_AREA;
	if ((status = prepare(img, w, h, orientation, 1)))
		return status;
	s->mux = WebPMuxNew();
	if (!s->mux)
		return 413;
	WebPMuxAnimParams params = { .bgcolor = background, .loop_count = loops };
	if (WebPMuxSetAnimationParams(s->mux, &params) != WEBP_MUX_OK ||
		WebPMuxSetCanvasSize(s->mux, img->width, img->height) != WEBP_MUX_OK)
		return 422;
	return 0;
}

static int
sequence_add(Sequence *s, uint8_t *bgra, int duration)
{
	Image *img = &s->img;
	if (s->index >= img->frames || duration < 0 || duration > 0xffffff)
		return 422;
	if (img->filter) {
		int rows = img->transpose ? img->source_w : img->source_h;
		if (!resize_frame(img->filter, bgra, img->frame, 0, rows))
			return 422;
	}
	else
		memcpy(img->frame, bgra, img->width * img->height * 4);
	WebPMuxFrameInfo frame = { .duration = duration, .id = WEBP_CHUNK_ANMF,
		.dispose_method = WEBP_MUX_DISPOSE_NONE, .blend_method = WEBP_MUX_NO_BLEND };
	int status = encode_rect(&s->config, img->frame, img->width * 4,
		img->width, img->height, NULL, &frame.bitstream);
	if (status)
		return status;
	s->encoded += frame.bitstream.size;
	if (s->encoded > (12u << 20))
		status = 413;
	else if (WebPMuxPushFrame(s->mux, &frame, 1) != WEBP_MUX_OK)
		status = 422;
	WebPDataClear(&frame.bitstream);
	++s->index;
	return status;
}

static int
sequence_finish(Sequence *s, WebPData *out)
{
	if (s->index != s->img.frames)
		return 422;
	return WebPMuxAssemble(s->mux, out) == WEBP_MUX_OK ? 0 : 422;
}

static int
webp_orientation(WebPAnimDecoder *d)
{
	WebPChunkIterator it;
	if (!WebPDemuxGetChunk(WebPAnimDecoderGetDemuxer(d), "EXIF", 1, &it))
		return 1;
	int orientation = exif_orientation(it.chunk.bytes, it.chunk.size);
	WebPDemuxReleaseChunkIterator(&it);
	return orientation;
}

int
decode_webp_animation(Image *img, WebPConfig *config, WebPData *out)
{
	WebPData input = { img->src, img->len };
	WebPBitstreamFeatures f;
	if (WebPGetFeatures(img->src, img->len, &f) != VP8_STATUS_OK || !f.has_animation)
		return 422;
	if (img->target != WEBP_OUT)
		return 409;
	if (f.width > 8192 || f.height > 8192 || f.width * f.height > 6000000)
		return 413;
	WebPAnimDecoderOptions options;
	if (!WebPAnimDecoderOptionsInit(&options))
		return 500;
	options.color_mode = MODE_BGRA;
	WebPAnimDecoder *d = WebPAnimDecoderNew(&input, &options);
	if (!d)
		return 422;
	WebPAnimInfo info;
	Sequence s = { .img = *img, .config = *config };
	int status = 422;
	if (!WebPAnimDecoderGetInfo(d, &info))
		goto done;
	status = sequence_init(&s, info.canvas_width, info.canvas_height, info.frame_count,
		info.loop_count, info.bgcolor, webp_orientation(d));
	if (status)
		goto done;
	WebPChunkIterator it;
	if (WebPDemuxGetChunk(WebPAnimDecoderGetDemuxer(d), "ICCP", 1, &it)) {
		status = save_profile(&s.img, it.chunk.bytes, it.chunk.size);
		WebPDemuxReleaseChunkIterator(&it);
		if (status)
			goto done;
	}
	int prev = 0, t;
	while (WebPAnimDecoderHasMoreFrames(d)) {
		uint8_t *pixels;
		if (!WebPAnimDecoderGetNext(d, &pixels, &t) || t < prev) {
			status = 422;
			goto done;
		}
		if ((status = sequence_add(&s, pixels, t - prev)))
			goto done;
		prev = t;
	}
	status = sequence_finish(&s, out);
done:
	WebPAnimDecoderDelete(d);
	WebPMuxDelete(s.mux);
	*img = s.img;
	return status;
}

EMSCRIPTEN_KEEPALIVE
void
sequence_free(Sequence *s)
{
	if (!s)
		return;
	resize_free(s->img.filter);
	free(s->img.frame);
	WebPMuxDelete(s->mux);
	free(s);
}

EMSCRIPTEN_KEEPALIVE
Sequence *
sequence_new(int w, int h, int n, int loops, int x, int y, int q, int effort, int orientation)
{
	Sequence *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	s->img.bound_w = x;
	s->img.bound_h = y;
	s->img.lossless = q == 100;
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
int
sequence_output(Sequence *s, Result *result)
{
	WebPData out = { 0 };
	int status = sequence_finish(s, &out);
	if (status) {
		WebPDataClear(&out);
		return status;
	}
	Image *img = &s->img;
	*result = (Result) { (uint8_t *) out.bytes, out.size, img->width, img->height,
		img->source_w, img->source_h, img->frames, 1, 1 };
	return 0;
}

/* Like gif_open/gif_next. Return the decoder's composited RGBA canvas.
 * libwebp reports timestamps at the end of each frame. */
EMSCRIPTEN_KEEPALIVE
WebPAnimDecoder *
wp_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
{
	WebPBitstreamFeatures f;
	WebPData data = { src, len };
	Image img = { .bound_w = x, .bound_h = y };
	if (WebPGetFeatures(src, len, &f) != VP8_STATUS_OK || !f.has_animation ||
		f.width > 8192 || f.height > 8192 || f.width * f.height > 6000000)
		return NULL;
	WebPAnimDecoder *d = WebPAnimDecoderNew(&data, NULL);
	WebPAnimInfo info;
	if (!d)
		return NULL;
	meta[6] = webp_orientation(d);
	img.transpose = meta[6] >= 5;
	if (dimensions(&img, f.width, f.height) ||
		!WebPAnimDecoderGetInfo(d, &info) || info.canvas_width != f.width ||
		info.canvas_height != f.height || !info.frame_count || info.frame_count > 1000 ||
		info.frame_count > (64u << 20) / (f.width * f.height) ||
		info.frame_count > (16u << 20) / (img.width * img.height)) {
		WebPAnimDecoderDelete(d);
		return NULL;
	}
	meta[0] = info.canvas_width;
	meta[1] = info.canvas_height;
	meta[2] = info.frame_count;
	meta[3] = info.loop_count;
	meta[5] = 0;
	return d;
}

EMSCRIPTEN_KEEPALIVE
uint8_t *
wp_next(WebPAnimDecoder *d, unsigned index, uint32_t *time)
{
	uint8_t *pixels;
	int end;
	if (!WebPAnimDecoderGetNext(d, &pixels, &end) || end < 0 || (uint32_t) end < time[1])
		return NULL;
	time[0] = end - time[1];
	time[1] = end;
	return pixels;
}

EMSCRIPTEN_KEEPALIVE
void
wp_close(WebPAnimDecoder *d)
{
	WebPAnimDecoderDelete(d);
}

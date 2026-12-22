/* Lazy, single-threaded libavif module. Keep the AV1 bitstream and
 * reference frames out of the common worker heap. */
#include <avif/avif.h>
#include <emscripten/emscripten.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
	avifDecoder *decoder;
	uint8_t *pixels, *scratch;
	avifCropRect crop;
	uint32_t width, height, coded_w, coded_h;
	int angle, mirror, timestamp;
} Reader;

typedef struct {
	uint32_t width, height, frames, loops;
	uint8_t *rgba;
	uint32_t duration;
} Frame;

EMSCRIPTEN_KEEPALIVE
void
av_close(Reader *r)
{
	if (r) {
		if (r->decoder)
			avifDecoderDestroy(r->decoder);
		free(r->pixels);
		free(r->scratch);
		free(r);
	}
}

EMSCRIPTEN_KEEPALIVE
Reader *
av_open(const uint8_t *data, size_t size, Frame *frame)
{
	Reader *r = calloc(1, sizeof(*r));
	if (!r)
		return NULL;
	avifDecoder *d = r->decoder = avifDecoderCreate();
	if (!d)
		goto fail;
	d->maxThreads = 1;
	d->imageSizeLimit = 4096u * 1024;
	d->imageDimensionLimit = 8192;
	d->imageCountLimit = 1000;
	d->ignoreExif = d->ignoreXMP = AVIF_TRUE;
	if (avifDecoderSetIOMemory(d, data, size) != AVIF_RESULT_OK ||
		avifDecoderParse(d) != AVIF_RESULT_OK)
		goto fail;
	avifImage *im = d->image;
	if (!im || !im->width || !im->height || d->imageCount < 1 ||
		im->width > 8192 || im->height > 8192 || im->width * im->height > d->imageSizeLimit ||
		d->imageCount > (64u << 20) / (im->width * im->height) ||
		d->repetitionCount >= 65535)
		goto fail;
	r->coded_w = im->width;
	r->coded_h = im->height;
	r->crop = (avifCropRect) { 0, 0, im->width, im->height };
	if ((im->transformFlags & AVIF_TRANSFORM_CLAP) &&
		!avifCropRectFromCleanApertureBox(&r->crop, &im->clap, im->width, im->height, &d->diag))
		goto fail;
	r->angle = (im->transformFlags & AVIF_TRANSFORM_IROT) ? im->irot.angle : 0;
	r->mirror = (im->transformFlags & AVIF_TRANSFORM_IMIR) ? im->imir.axis : -1;
	r->width = r->angle & 1 ? r->crop.height : r->crop.width;
	r->height = r->angle & 1 ? r->crop.width : r->crop.height;
	if (r->angle || r->mirror >= 0 || im->width != r->width || im->height != r->height) {
		r->scratch = malloc(im->width * im->height * 4);
		if (!r->scratch)
			goto fail;
	}
	r->pixels = malloc(r->width * r->height * 4);
	if (!r->pixels)
		goto fail;
	*frame = (Frame) { r->width, r->height, d->imageCount,
		d->repetitionCount < 0 ? 0 : d->repetitionCount + 1, r->pixels, 0 };
	return r;
fail:
	av_close(r);
	return NULL;
}

static void
orient(Reader *r)
{
	for (uint32_t y = 0; y < r->height; ++y) {
		for (uint32_t x = 0; x < r->width; ++x) {
			uint32_t u = r->mirror == 1 ? r->width - 1 - x : x;
			uint32_t v = r->mirror == 0 ? r->height - 1 - y : y;
			uint32_t a = r->angle & 1 ? v : u, b = r->angle & 1 ? u : v;
			if (r->angle == 1 || r->angle == 2)
				a = r->crop.width - 1 - a;
			if (r->angle == 2 || r->angle == 3)
				b = r->crop.height - 1 - b;
			memcpy(r->pixels + 4 * (y * r->width + x),
				r->scratch + 4 * ((b + r->crop.y) * r->coded_w + a + r->crop.x), 4);
		}
	}
}

EMSCRIPTEN_KEEPALIVE
int
av_next(Reader *r, Frame *frame)
{
	avifDecoder *d = r->decoder;
	if (avifDecoderNextImage(d) != AVIF_RESULT_OK ||
		d->image->width != r->coded_w || d->image->height != r->coded_h)
		return 422;
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, d->image);
	rgb.depth = 8;
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.pixels = r->scratch ? r->scratch : r->pixels;
	rgb.rowBytes = 4 * r->coded_w;
	if (avifImageYUVToRGB(d->image, &rgb) != AVIF_RESULT_OK)
		return 422;
	if (r->scratch)
		orient(r);
	if (d->imageCount > 1) {
		/* Rounding individual frame intervals accumulates drift. */
		double t = round((d->imageTiming.pts + d->imageTiming.duration) * 1000.0);
		if (!(t >= r->timestamp && t <= INT32_MAX && t - r->timestamp <= 0xffffff))
			return 422;
		frame->duration = (int) t - r->timestamp;
		r->timestamp = (int) t;
	}
	return 0;
}

typedef struct {
	avifImage *image;
	avifEncoder *encoder;
	avifRWData data;
} Writer;

EMSCRIPTEN_KEEPALIVE
void
av_writer_close(Writer *s)
{
	if (s) {
		if (s->image)
			avifImageDestroy(s->image);
		if (s->encoder)
			avifEncoderDestroy(s->encoder);
		avifRWDataFree(&s->data);
		free(s);
	}
}

EMSCRIPTEN_KEEPALIVE
Writer *
av_writer(uint32_t w, uint32_t h, int quality, uint32_t loops)
{
	if (!w || !h || w > 8192 || h > 8192 || w * h > 2048 * 1024 || quality < 1 || quality > 100)
		return NULL;
	Writer *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	avifImage *im = s->image = avifImageCreate(w, h, 8, AVIF_PIXEL_FORMAT_YUV444);
	avifEncoder *e = s->encoder = avifEncoderCreate();
	if (!im || !e || loops > 65536) {
		av_writer_close(s);
		return NULL;
	}
	im->colorPrimaries = AVIF_COLOR_PRIMARIES_BT709;
	im->transferCharacteristics = AVIF_TRANSFER_CHARACTERISTICS_SRGB;
	im->yuvRange = AVIF_RANGE_FULL;
	if (quality == 100)
		im->matrixCoefficients = AVIF_MATRIX_COEFFICIENTS_IDENTITY;
	e->maxThreads = 1;
	e->quality = quality;
	e->qualityAlpha = AVIF_QUALITY_LOSSLESS;
	e->speed = 9;
	e->timescale = 1000;
	e->repetitionCount = loops ? (int) loops - 1 : AVIF_REPETITION_COUNT_INFINITE;
	return s;
}

EMSCRIPTEN_KEEPALIVE
int
av_push(Writer *s, uint8_t *pixels, uint32_t duration)
{
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, s->image);
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.pixels = pixels;
	rgb.rowBytes = s->image->width * 4;
	/* The sequence API also accepts a single picture. At speed 9 this
	 * selects libaom's realtime encoder, avoiding unused all-intra code. */
	if (avifImageRGBToYUV(s->image, &rgb) != AVIF_RESULT_OK ||
		avifEncoderAddImage(s->encoder, s->image, duration, AVIF_ADD_IMAGE_FLAG_NONE) != AVIF_RESULT_OK)
		return 413;
	return 0;
}

EMSCRIPTEN_KEEPALIVE
int
av_finish(Writer *s, avifRWData *out)
{
	if (avifEncoderFinish(s->encoder, &s->data) != AVIF_RESULT_OK ||
		!s->data.size || s->data.size > (12u << 20))
		return 413;
	*out = s->data;
	return 0;
}

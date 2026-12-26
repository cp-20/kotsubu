/* Lazy, single-threaded libavif module. Keep the AV1 bitstream and
 * reference frames out of the common worker heap. */
#include <avif/avif.h>
#include <emscripten/emscripten.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* The most pixels. What the decoder needs depends on the file: photos take
 * less than half as much memory as pictures with transparency, 12 bits, and
 * colors at full size. Those always fit up to 1 << 20 pixels. A still result
 * always fits, and an animation up to 512 x 512. */
enum {
	MOST_TO_READ = 4 << 20,
	MOST_TO_WRITE = 1200000,     /* with complete blocks */
};

typedef struct {
	avifDecoder *decoder;
	uint8_t *pixels, *scratch;
	avifCropRect crop;
	uint32_t width, height, coded_w, coded_h;
	int angle, mirror;
	uint64_t shown;              /* the time of all frames so far, in ms */
} Reader;

/* For JavaScript. If av_open() fails, width is the status instead. */
typedef struct {
	uint32_t width, height, frames, loops;
	uint8_t *rgba;
	uint32_t duration;
} Frame;

static int
status_of(avifResult result)
{
	switch (result) {
	case AVIF_RESULT_OK:
		return 0;
	case AVIF_RESULT_OUT_OF_MEMORY:
		return 413;
	case AVIF_RESULT_NOT_IMPLEMENTED:
	case AVIF_RESULT_UNSUPPORTED_DEPTH:
	case AVIF_RESULT_NO_CODEC_AVAILABLE:
		return 415;
	default:
		return 422;
	}
}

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

static int
open_reader(Reader *r, const uint8_t *data, size_t size, Frame *frame)
{
	avifDecoder *d = r->decoder = avifDecoderCreate();
	if (!d)
		return 413;
	/* Refuse large pictures below, to tell them from damaged ones. */
	d->maxThreads = 1;
	d->imageSizeLimit = 8192 * 8192;
	d->imageDimensionLimit = d->imageCountLimit = 0;
	d->ignoreExif = d->ignoreXMP = AVIF_TRUE;
	/* Some programs leave out what is not needed to show the picture. */
	d->strictFlags = AVIF_STRICT_DISABLED;
	int status = status_of(avifDecoderSetIOMemory(d, data, size));
	if (!status)
		status = status_of(avifDecoderParse(d));
	if (status)
		return status;
	avifImage *im = d->image;
	if (!im || !im->width || !im->height || d->imageCount < 1)
		return 422;
	if (im->width > 8192 || im->height > 8192 || im->width * im->height > MOST_TO_READ ||
		d->imageCount > 1000 || d->imageCount > (64 << 20) / (int) (im->width * im->height))
		return 413;
	r->coded_w = im->width;
	r->coded_h = im->height;
	r->crop = (avifCropRect) { 0, 0, im->width, im->height };
	/* Like in browsers, a damaged one has no effect. */
	avifCropRect crop;
	if ((im->transformFlags & AVIF_TRANSFORM_CLAP) &&
		avifCropRectFromCleanApertureBox(&crop, &im->clap, im->width, im->height, &d->diag))
		r->crop = crop;
	r->angle = (im->transformFlags & AVIF_TRANSFORM_IROT) ? im->irot.angle : 0;
	r->mirror = (im->transformFlags & AVIF_TRANSFORM_IMIR) ? im->imir.axis : -1;
	r->width = r->angle & 1 ? r->crop.height : r->crop.width;
	r->height = r->angle & 1 ? r->crop.width : r->crop.height;
	if (r->angle || r->mirror >= 0 || im->width != r->width || im->height != r->height) {
		r->scratch = malloc(im->width * im->height * 4);
		if (!r->scratch)
			return 413;
	}
	r->pixels = malloc(r->width * r->height * 4);
	if (!r->pixels)
		return 413;
	*frame = (Frame) { .width = r->width, .height = r->height, .frames = d->imageCount, .rgba = r->pixels,
		.loops = d->repetitionCount < 0 ? 0 : (uint32_t) d->repetitionCount + 1 };
	return 0;
}

EMSCRIPTEN_KEEPALIVE
Reader *
av_open(const uint8_t *data, size_t size, Frame *frame)
{
	Reader *r = calloc(1, sizeof(*r));
	const int status = r ? open_reader(r, data, size, frame) : 413;
	if (!status)
		return r;
	av_close(r);
	frame->width = status;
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
	int status = status_of(avifDecoderNextImage(d));
	if (status)
		return status;
	if (d->image->width != r->coded_w || d->image->height != r->coded_h)
		return 422;
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, d->image);
	rgb.depth = 8;
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.pixels = r->scratch ? r->scratch : r->pixels;
	rgb.rowBytes = 4 * r->coded_w;
	if ((status = status_of(avifImageYUVToRGB(d->image, &rgb))))
		return status;
	if (r->scratch)
		orient(r);
	if (d->imageCount > 1) {
		/* The end of the frame in units of 1 / timescale seconds, and then the
		 * nearest ms. Rounding individual frame intervals would add up. */
		const avifImageTiming *const t = &d->imageTiming;
		const uint64_t end = t->ptsInTimescales + t->durationInTimescales, second = t->timescale;
		if (second > UINT32_MAX || end > 1ull << 53)
			return 422;
		const uint64_t shown = second ? (end * 1000 + second / 2) / second : 0, duration = shown - r->shown;
		/* WebP cannot show a frame for more than four hours. */
		frame->duration = duration < 0xffffff ? duration : 0xffffff;
		r->shown = shown;
	}
	return 0;
}

typedef struct {
	avifImage *image;
	avifEncoder *encoder;
	avifRWData data;
	uint8_t *pixels;             /* of the next frame */
	uint32_t left;               /* frames */
	int single;
	uint64_t time;               /* of all frames together, in ms */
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
		free(s->pixels);
		free(s);
	}
}

/* The encoder needs memory for whole blocks. */
static uint32_t
padded(uint32_t side)
{
	return (side + 63) & ~63;
}

EMSCRIPTEN_KEEPALIVE
Writer *
av_writer(uint32_t w, uint32_t h, int quality, uint32_t frames, uint32_t loops)
{
	if (!w || !h || w > 8192 || h > 8192 || quality < 1 || quality > 100 || !frames ||
		padded(w) * padded(h) > MOST_TO_WRITE)
		return NULL;
	Writer *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	avifImage *im = s->image = avifImageCreate(w, h, 8, AVIF_PIXEL_FORMAT_YUV444);
	avifEncoder *e = s->encoder = avifEncoderCreate();
	s->pixels = malloc(w * h * 4);
	if (!im || !e || !s->pixels) {
		av_writer_close(s);
		return NULL;
	}
	s->left = frames;
	s->single = frames == 1;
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
	/* Without a time, the library asks the clock, and the same picture would
	 * give another file each second. */
	e->creationTime = e->modificationTime = 1;
	/* The library adds one to it. */
	e->repetitionCount = !loops ? AVIF_REPETITION_COUNT_INFINITE : (int) (loops < INT32_MAX ? loops : INT32_MAX) - 1;
	return s;
}

/* Where the RGBA pixels of the next frame go, or NULL after the last one */
EMSCRIPTEN_KEEPALIVE
uint8_t *
av_pixels(const Writer *s)
{
	return s->pixels;
}

EMSCRIPTEN_KEEPALIVE
int
av_push(Writer *s, uint32_t duration)
{
	if (!s->left)
		return 500;
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, s->image);
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.pixels = s->pixels;
	rgb.rowBytes = s->image->width * 4;
	avifResult result = avifImageRGBToYUV(s->image, &rgb);
	if (!--s->left) {
		free(s->pixels);
		s->pixels = NULL;
	}
	if (result == AVIF_RESULT_OK)
		result = avifEncoderAddImage(s->encoder, s->image, duration,
			s->single ? AVIF_ADD_IMAGE_FLAG_SINGLE : AVIF_ADD_IMAGE_FLAG_NONE);
	s->time += duration;
	return result == AVIF_RESULT_OK ? 0 : 413;
}

EMSCRIPTEN_KEEPALIVE
int
av_finish(Writer *s, avifRWData *out)
{
	/* The file has 64 bits for the time of all plays together, and only ones
	 * mean that nobody knows it. */
	int *const more = &s->encoder->repetitionCount;
	const uint64_t most = (UINT64_MAX - 1) / (s->time ? s->time : 1);
	if (*more != AVIF_REPETITION_COUNT_INFINITE && *more >= most)
		*more = most - 1;
	if (avifEncoderFinish(s->encoder, &s->data) != AVIF_RESULT_OK ||
		!s->data.size || s->data.size > (12u << 20))
		return 413;
	*out = s->data;
	return 0;
}

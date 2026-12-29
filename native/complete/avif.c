/* Lazy, single-threaded libavif module. Keep the AV1 bitstream and
 * reference frames out of the common worker heap. */
#include <avif/avif.h>
#include <emscripten/emscripten.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "../contracts.h"
#ifdef CBMC
#include "../lines.h"
#include "../proofs/memory/avif-model.h"
#endif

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

/* In render.mjs the frame occupies the first 24 bytes of the same allocation
 * as the input. Both pointers stay valid until the reader is closed. */
#ifdef __wasm32__
_Static_assert(sizeof(Frame) == 24 && offsetof(Frame, width) == 0 && offsetof(Frame, height) == 4 &&
	offsetof(Frame, frames) == 8 && offsetof(Frame, loops) == 12 && offsetof(Frame, rgba) == 16 &&
	offsetof(Frame, duration) == 20, "check the frame in render.mjs");
_Static_assert(sizeof(avifRWData) == 8 && offsetof(avifRWData, data) == 0 && offsetof(avifRWData, size) == 4,
	"check the file in sequence.mjs");
#endif
#define AV_INPUT(data, size, frame) \
	needs((size) <= UINT32_MAX - sizeof(Frame) && object(frame, sizeof(Frame) + (size))) \
	needs(points(data, (const uint8_t *) ((frame) + 1)))
#define AV_STATUS(n) ((n) == 0 || (n) == 413 || (n) == 415 || (n) == 422)
#define AV_SIDES(w, h) ((w) >= 1 && (w) <= 8192 && (h) >= 1 && (h) <= 8192)
#define AV_BYTES(w, h) (4u * (w) * (h))
#define AV_BOX(r) (AV_SIDES((r)->coded_w, (r)->coded_h) && \
	(r)->crop.width >= 1 && (r)->crop.height >= 1 && (uint64_t) (r)->crop.x + (r)->crop.width <= (r)->coded_w && \
	(uint64_t) (r)->crop.y + (r)->crop.height <= (r)->coded_h && \
	(r)->width == ((r)->angle & 1 ? (r)->crop.height : (r)->crop.width) && \
	(r)->height == ((r)->angle & 1 ? (r)->crop.width : (r)->crop.height))
#define AV_VIEW(r) (AV_BOX(r) && (r)->coded_w * (r)->coded_h <= MOST_TO_READ)
#define AV_PIXELS(r) object((r)->pixels, AV_BYTES((r)->width, (r)->height))
#define AV_SCRATCH(r) object((r)->scratch, AV_BYTES((r)->coded_w, (r)->coded_h))
#define AV_READER(r) (object((r)->decoder, sizeof(avifDecoder)) && object((r)->decoder->image, sizeof(avifImage)) && \
	AV_VIEW(r) && AV_PIXELS(r) && ((r)->scratch == NULL ? (r)->width == (r)->coded_w && (r)->height == (r)->coded_h : AV_SCRATCH(r)))
#define AV_FRAME(r, f) ((f)->width == (r)->width && (f)->height == (r)->height && \
	(f)->frames >= 1 && (f)->frames <= 1000 && points((f)->rgba, (r)->pixels))
/* Failure can leave the decoder and just one of the two buffers. */
#define AV_PARTS(r) (ANY_BLOCK((r)->pixels) && ANY_BLOCK((r)->scratch) && \
	((r)->decoder == NULL || (object((r)->decoder, sizeof(avifDecoder)) && ANY_BLOCK((r)->decoder->image))))

static int
status_of(avifResult result)
PROMISE(
	needs(1)
	writes()
	gives(AV_STATUS(returned) && (returned == 0) == (result == AVIF_RESULT_OK))
	gives(result != AVIF_RESULT_OUT_OF_MEMORY || returned == 413)
)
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
PROMISE(
	needs(r == NULL || (object(r, sizeof(Reader)) && AV_PARTS(r)))
	writes(heap)
	frees(r; r != NULL: r->decoder, r->pixels, r->scratch; r != NULL && r->decoder != NULL: r->decoder->image)
	gives(r == NULL || (gone(r) && gone(before(r->decoder)) && gone(before(r->pixels)) && gone(before(r->scratch))))
	gives(r == NULL || before(r->decoder) == NULL || gone(before(r->decoder->image)))
)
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
PROMISE(
	needs(object(r, sizeof(Reader)) && r->decoder == NULL && r->pixels == NULL && r->scratch == NULL)
	AV_INPUT(data, size, frame)
	writes(*r, *frame, heap)
	gives(AV_STATUS(returned))
	gives(returned ? AV_PARTS(r) : AV_READER(r) && AV_FRAME(r, frame))
)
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
PROMISE(
	AV_INPUT(data, size, frame)
	writes(*frame, heap)
	gives(returned == NULL ? frame->width != 0 && AV_STATUS(frame->width) :
		object(returned, sizeof(Reader)) && AV_READER(returned) && AV_FRAME(returned, frame))
)
{
	Reader *r = calloc(1, sizeof(*r));
	const int status = r ? open_reader(r, data, size, frame) : 413;
	if (!status)
		return r;
	av_close(r);
	frame->width = status;
	return NULL;
}

#ifdef CBMC
/* The byte offset of a pixel within an image. The row and image sizes in
 * pixels are the products in the two address calculations of orient. */
static void
av_offset(uint32_t x, uint32_t left, uint32_t columns, uint32_t y, uint32_t top, uint32_t rows, uint32_t w, uint32_t h, uint32_t row, uint32_t count)
PROMISE(
	needs(AV_SIDES(w, h) && x < columns && (uint64_t) left + columns <= w)
	needs(y < rows && (uint64_t) top + rows <= h)
	needs(row == PRODUCT(y + top, w) && count == PRODUCT(w, h))
	writes()
	gives(1 <= count && count <= 1u << 26 && row + x + left < count)
	gives(4u * count >= 4 && 4u * (row + x + left) <= 4u * count - 4)
)
{
	exchanged(w, h);
	(void) product(w, h);
	(void) line_start(y + top, h, w);
	(void) row, (void) x, (void) left, (void) columns, (void) rows, (void) count;
}

#define AV_ADDRESS(x, left, columns, y, top, rows, w, h) \
	is_product(y + top, w, ((y) + (top)) * (w)); \
	av_offset(x, left, columns, y, top, rows, w, h, ((y) + (top)) * (w), PRODUCT(w, h))
#endif

/* Proof: z3; separate */
static void
orient(Reader *r)
PROMISE(
	needs(object(r, sizeof(Reader)) && AV_BOX(r))
	needs(object(r->pixels, 4u * PRODUCT(r->width, r->height)))
	needs(object(r->scratch, 4u * PRODUCT(r->coded_w, r->coded_h)))
	writes(whole(r->pixels))
)
{
	for (uint32_t y = 0; y < r->height; ++y)
	COUNTS(y, r->height, whole(r->pixels))
	{
		for (uint32_t x = 0; x < r->width; ++x)
		COUNTS(x, r->width, whole(r->pixels))
		{
			uint32_t u = r->mirror == 1 ? r->width - 1 - x : x;
			uint32_t v = r->mirror == 0 ? r->height - 1 - y : y;
			uint32_t a = r->angle & 1 ? v : u, b = r->angle & 1 ? u : v;
			if (r->angle == 1 || r->angle == 2)
				a = r->crop.width - 1 - a;
			if (r->angle == 2 || r->angle == 3)
				b = r->crop.height - 1 - b;
			only_proof(
				AV_ADDRESS(x, 0, r->width, y, 0, r->height, r->width, r->height);
				AV_ADDRESS(a, r->crop.x, r->crop.width, b, r->crop.y, r->crop.height, r->coded_w, r->coded_h);
			)
			memcpy(r->pixels + 4 * (y * r->width + x),
				r->scratch + 4 * ((b + r->crop.y) * r->coded_w + a + r->crop.x), 4);
		}
	}
}

EMSCRIPTEN_KEEPALIVE
int
av_next(Reader *r, Frame *frame)
PROMISE(
	needs(object(r, sizeof(Reader)) && AV_READER(r) && object(frame, sizeof(Frame)))
	writes(whole(r->decoder), whole(r->decoder->image), r->shown, whole(r->pixels), frame->duration, heap; r->scratch != NULL: whole(r->scratch))
	frees(r->decoder->image)
	gives(AV_STATUS(returned))
	gives(gone(before(r->decoder->image)) ?
		(returned && r->decoder->image == NULL) || object(r->decoder->image, sizeof(avifImage)) :
		points(r->decoder->image, before(r->decoder->image)))
)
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
	only_proof(
		is_product(r->width, r->height, r->width * r->height);
		is_product(r->coded_w, r->coded_h, r->coded_w * r->coded_h);
	)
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

/* The writer owns the file until close. Its RGBA block lasts until the
 * last call of av_push(), even when a conversion fails. */
#define AV_WRITER(s) (object((s)->image, sizeof(avifImage)) && object((s)->encoder, sizeof(avifEncoder)) && \
	AV_SIDES((s)->image->width, (s)->image->height) && (s)->image->depth == 8 && \
	growing((s)->pixels, (s)->left, AV_BYTES((s)->image->width, (s)->image->height)) && \
	growing((s)->data.data, (s)->data.size, (s)->data.size))

EMSCRIPTEN_KEEPALIVE
void
av_writer_close(Writer *s)
PROMISE(
	needs(s == NULL || (object(s, sizeof(Writer)) && ANY_BLOCK(s->image) && ANY_BLOCK(s->encoder) && ANY_BLOCK(s->pixels) && ANY_BLOCK(s->data.data)))
	writes(heap; s != NULL: s->data)
	frees(s; s != NULL: s->image, s->encoder, s->data.data, s->pixels)
	gives(s == NULL || (gone(s) && gone(before(s->image)) && gone(before(s->encoder)) &&
		gone(before(s->pixels)) && gone(before(s->data.data))))
)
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
PROMISE(
	needs(side <= 8192)
	writes()
	gives(returned >= side && returned <= 8192 && returned - side < 64 && returned % 64 == 0)
)
{
	return (side + 63) & ~63;
}

EMSCRIPTEN_KEEPALIVE
Writer *
av_writer(uint32_t w, uint32_t h, int quality, uint32_t frames, uint32_t loops)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || (object(returned, sizeof(Writer)) && AV_WRITER(returned) &&
		returned->image->width == w && returned->image->height == h && frames > 0 && returned->left == frames &&
		returned->time == 0 && returned->data.size == 0))
)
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
PROMISE(
	needs(object(s, sizeof(Writer)) && AV_WRITER(s))
	writes()
	gives(points(returned, s->pixels) && (returned == NULL) == (s->left == 0))
)
{
	return s->pixels;
}

EMSCRIPTEN_KEEPALIVE
int
av_push(Writer *s, uint32_t duration)
PROMISE(
	needs(object(s, sizeof(Writer)) && AV_WRITER(s))
	writes(whole(s->image), whole(s->encoder), pointer(s->pixels), s->time, s->left, heap)
	frees(s->pixels)
	gives(before(s->left) ? (returned == 0 || returned == 413) && s->left == before(s->left) - 1 : returned == 500 && s->left == 0)
	gives(s->left ? stayed(s->pixels) : missing(s->pixels) && gone(before(s->pixels)))
	gives(s->image->width == before(s->image->width) && s->image->height == before(s->image->height) && s->image->depth == 8)
)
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
PROMISE(
	needs(object(s, sizeof(Writer)) && AV_WRITER(s) && object(out, sizeof(avifRWData)))
	writes(whole(s->encoder), s->data, *out, heap)
	frees(s->data.data)
	gives(replaced(s->data.data, s->data.size, s->data.size))
	gives(returned == 413 || (returned == 0 && out->size > 0 && out->size <= 12u << 20 &&
		out->size == s->data.size && points(out->data, s->data.data)))
)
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

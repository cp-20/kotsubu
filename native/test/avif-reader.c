/* Compares our reader for AVIF files with libavif: all kinds of pictures that
 * its encoder can write, and damaged files. */
#include <avif/avif.h>
/* Otherwise, what was freed takes all of the memory in long tests. */
#define SANITIZER_OPTIONS "quarantine_size_mb=32"
#include "check.h"
#include "../avif-fit.h"
#include "../avif-reader.h"
#include "../geometry.h"

static int
status_of(avifResult result)
{
	return !result ? 0 : result == AVIF_RESULT_OUT_OF_MEMORY ? 413 : result == AVIF_RESULT_NOT_IMPLEMENTED ||
		result == AVIF_RESULT_UNSUPPORTED_DEPTH || result == AVIF_RESULT_NO_CODEC_AVAILABLE ? 415 : 422;
}

/* What libavif reads: the pixels, and how to turn them */
typedef struct {
	avifDecoder *decoder;
	uint16_t *pixels;
	avifCropRect part;
	/* The colors have 8 bits without a loss. If there are fewer samples of them,
	 * both round differently. */
	int orientation, exact;
	const uint8_t *data;
	size_t size;
} Other;

/* Damaged files can have coefficients that no encoder may write, see avif-wild.c. */
int is_wild(const uint8_t *data, size_t size);

/* The next picture */
static int
next_other(Other *o)
{
	avifDecoder *const d = o->decoder;
	int status = status_of(avifDecoderNextImage(d));
	if (status)
		return status;
	const avifImage *const im = d->image;
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, im);
	/* It would divide by alpha after it rounded. */
	rgb.alphaPremultiplied = im->alphaPremultiplied;
	o->exact = im->matrixCoefficients == 16;
	rgb.depth = o->exact ? 8 : 16;
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.rowBytes = 8 * im->width;
	free(o->pixels);
	rgb.pixels = (uint8_t *) (o->pixels = malloc(rgb.rowBytes * im->height));
	status = status_of(avifImageYUVToRGB(im, &rgb));
	for (unsigned y = 0; o->exact && !status && y < im->height; y++)
		for (int x = 4 * im->width - 1; x >= 0; x--)
			o->pixels[y * 4 * im->width + x] = 257 * rgb.pixels[y * rgb.rowBytes + x];
	return status;
}

static int
read_other(Other *o, const uint8_t *data, size_t size)
{
	o->data = data;
	o->size = size;
	avifDecoder *const d = o->decoder = avifDecoderCreate();
	d->maxThreads = 1;
	d->imageDimensionLimit = d->imageCountLimit = 0;
	d->ignoreExif = d->ignoreXMP = AVIF_TRUE;
	d->strictFlags = AVIF_STRICT_DISABLED;
	int status = status_of(avifDecoderSetIOMemory(d, data, size));
	if (!status)
		status = status_of(avifDecoderParse(d));
	if (status)
		return status;
	if (d->image->width > 16384 || d->image->height > 16384 || d->image->width * d->image->height > MOST_STILL_PIXELS)
		return 413;
	const avifImage *const im = d->image;
	const int turn = im->transformFlags & AVIF_TRANSFORM_IROT ? im->irot.angle : 0;
	const int mirror = im->transformFlags & AVIF_TRANSFORM_IMIR ? 1 + im->imir.axis : 0;
	/* As in EXIF data: first to the left, and then mirrored from top to bottom, or from left to right */
	static const int orientations[3][4] = { { 1, 8, 3, 6 }, { 4, 5, 2, 7 }, { 2, 7, 4, 5 } };
	o->orientation = orientations[mirror][turn];
	o->part = (avifCropRect) { 0, 0, im->width, im->height };
	avifCropRect part;
	if (im->transformFlags & AVIF_TRANSFORM_CLAP && avifCropRectFromCleanApertureBox(&part, &im->clap, im->width, im->height, &d->diag))
		o->part = part;
	return next_other(o);
}

/* The largest difference from the exact values. Colors that have to be divided by
 * a small alpha are less exact. */
static double worst;
/* How many animations there were, and how many of them had a first frame that needs no others */
static int starts, starts_alone;

/* Where the pixel at x, y of a turned picture was before, if that had w x h pixels */
static void
before_turn(int orientation, int w, int h, int x, int y, int *column, int *row)
{
	const int mirrored = orientation == 2 || orientation == 3 || orientation == 7 || orientation == 8;
	const int flipped = orientation == 3 || orientation == 4 || orientation == 6 || orientation == 7;
	const int across = orientation >= 5 ? y : x, down = orientation >= 5 ? x : y;
	*column = mirrored ? w - 1 - across : across;
	*row = flipped ? h - 1 - down : down;
}

static void
same_pixels(int width, int height, const uint8_t *pixels, const Other *o, const char *name)
{
	const avifCropRect *const p = &o->part;
	const int turned = o->orientation >= 5, w = turned ? p->height : p->width, h = turned ? p->width : p->height;
	if (width != w || height != h) {
		fail("%s: %d x %d instead of %d x %d", name, width, height, w, h);
		return;
	}
	const int all = o->decoder->image->width;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			int column, row;
			before_turn(o->orientation, p->width, p->height, x, y, &column, &row);
			const uint8_t *const is = pixels + 4 * (y * w + x);
			const uint16_t *const found = o->pixels + 4 * ((row + p->y) * all + column + p->x);
			const int divide = o->decoder->image->alphaPremultiplied;
			const double most = divide ? found[3] : 65535;
			/* libavif rounds alpha to the levels of the file if they don't have the full range. */
			const double tolerance = (o->exact ? 2.01 : .55) + (divide ? (o->exact ? 100000 : 35000) / most : 0);
			double should[4] = { 0, 0, 0, found[3] / 257. };
			for (int i = 0; i < 3 && !(divide && found[3] < 129); i++)
				should[i] = found[i] < most ? 255 * (found[i] / most) : 255;
			/* Here, one of both can have an alpha of 0 and no color. */
			const int doubtful = divide && found[3] > 60 && found[3] < 200;
			for (int i = doubtful ? 3 : 0; i < 4; i++) {
				const double difference = fabs(is[i] - should[i]);
				if (difference > (i == 3 && !o->exact ? .7 : tolerance)) {
					if (is_wild(o->data, o->size))
						return;
					fail("%s: %d, %d has %d %d %d %d instead of %.2f %.2f %.2f %.2f", name, x, y,
						is[0], is[1], is[2], is[3], should[0], should[1], should[2], should[3]);
					return;
				}
				if (!divide && !o->exact && difference > worst)
					worst = difference;
			}
		}
}

/* libavif uses one decoder for all cells. A damaged one can then borrow the header of another. */
static long borrowed;

static int
has_cells(const uint8_t *data, size_t size)
{
	for (size_t i = 0; i + 4 <= size; i++)
		if (!memcmp(data + i, "grid", 4))
			return 1;
	return 0;
}

/* All frames. *status is that of the first one for the other decoder, and then the first one that is different, if any. */
/* What the colors mean */
static void
same_meaning(const AvifMeaning *m, const avifImage *im, const char *name)
{
	const uint8_t numbers[2] = { im->colorPrimaries, im->transferCharacteristics };
	/* Larger numbers mean nothing. */
	const size_t size = im->icc.size ? im->icc.size : im->colorPrimaries < 256 && im->transferCharacteristics < 256 ? 2 : 0;
	if (m->size != size || memcmp(m->data, im->icc.size ? im->icc.data : numbers, size))
		fail("%s: %u bytes instead of %zu say what the colors mean: %d and %d, not %d and %d", name, m->size, size, m->size ? m->data[0] : -1, m->size > 1 ? m->data[1] : -1, im->colorPrimaries, im->transferCharacteristics);
}

static int
compare_movie(Other *o, const uint8_t *data, size_t size, const char *name, int *other)
{
	AvifMovie m;
	int status = open_avif_movie(&m, data, size, UINT32_MAX);
	const avifDecoder *const d = o->decoder;
	if (!status && !*other && (m.frames != d->imageCount || m.loops != (d->repetitionCount < 0 ? 0 : d->repetitionCount + 1)))
		fail("%s: %d frames and %d repetitions instead of %d and %d", name, m.frames, m.loops, d->imageCount, d->repetitionCount);
	if (!status && !*other)
		same_meaning(&m.colors, d->image, name);
	/* The first frame as a still picture, which is read in another way */
	AvifStill still = { .kernel = KERNEL_LANCZOS, .first = 1 };
	const int alone = read_avif(&still, data, size);
	if (!alone && !status && !*other) {
		same_pixels(still.width, still.height, still.pixels, o, name);
		same_meaning(&still.colors, d->image, name);
	}
	if (!status && !*other && (alone ? alone != 409 : !still.first))
		fail("%s: %d for only the first frame", name, alone);
	free(still.pixels);
	double time = 0, should = 0;
	const long before = failures;
	for (int i = 0; !status && !*other && i < m.frames && failures == before; i++) {
		status = next_avif_frame(&m);
		if (i)
			*other = next_other(o);
		if (status || *other)
			break;
		same_pixels(m.width, m.height, m.pixels, o, name);
		should += 1000 * d->imageTiming.duration;
		/* No frame lasts longer than this. */
		time = m.ms == 0xffffff ? round(should) : time + m.ms;
		if (fabs(time - should) > .501)
			fail("%s: frame %d ends after %.0f ms instead of %.1f", name, i, time, should);
	}
	/* Of those that aren't damaged, or still work */
	starts += !status && !*other;
	starts_alone += !status && !*other && !alone;
	close_avif_movie(&m);
	return status;
}

/* Returns our status. This has to read whatever the other one reads. */
static int
compare(const uint8_t *data, size_t size, const char *name, int damaged)
{
	Other o = { 0 };
	uint8_t *const copy = memcpy(malloc(size), data, size);
	AvifStill still = { .kernel = KERNEL_LANCZOS };
	const int first = read_avif(&still, copy, size);
	int other = read_other(&o, data, size), status = first;
	if (first == 409)
		status = compare_movie(&o, copy, size, name, &other);
	else if (!status && !other) {
		same_pixels(still.width, still.height, still.pixels, &o, name);
		same_meaning(&still.colors, o.decoder->image, name);
	}
	if (damaged && status == 422 && !other && has_cells(data, size))
		borrowed++;
	else if ((!other || !damaged) && status != other)
		fail("%s: %d instead of %d (%s)", name, status, other, o.decoder->diag.error);
	free(still.pixels);
	/* It also has to make any smaller size, with and without a picture. */
	still = (AvifStill) { .kernel = some(2) ? KERNEL_LANCZOS : KERNEL_SHORT, .bound_w = some(2) * (1 + some(700)), .bound_h = some(2) * (1 + some(700)) };
	if (read_avif(&still, copy, size) != first)
		fail("%s: another status for %d x %d", name, still.bound_w, still.bound_h);
	free(still.pixels);
	free(copy);
	free(o.pixels);
	avifDecoderDestroy(o.decoder);
	return status;
}

/* ---- Other sizes ---- */

/* The same size changes nothing, a fraction of it is an average, and everything else is between the old samples. */
static void
check_fit(void)
{
	enum { MOST = 40 };
	static uint16_t old[MOST * MOST], new[4 * MOST * MOST];
	const int bytes = 1 + some(2), w = 1 + some(MOST), h = 1 + some(MOST), across = 1 + some(3), down = 1 + some(3), exact = some(2);
	const int to_w = exact ? 1 + some(MOST / across) : 1 + some(2 * MOST), to_h = exact ? 1 + some(MOST / down) : 1 + some(2 * MOST);
	const int from_w = exact ? to_w * across : w, from_h = exact ? to_h * down : h, start = some(bytes > 1 ? 4000 : 200);
	int least = 1 << 16, most = 0;
	for (int i = 0; i < from_w * from_h; i++) {
		const int n = start + some(56);
		least = n < least ? n : least;
		most = n > most ? n : most;
		if (bytes > 1)
			old[i] = n;
		else
			((uint8_t *) old)[i] = n;
	}
	if (!fit_samples((uint8_t *) old, from_w * bytes, from_w, from_h, (uint8_t *) new, to_w * bytes, to_w, to_h, bytes))
		fail("no memory");
	for (int y = 0; y < to_h; y++)
		for (int x = 0; x < to_w; x++) {
			const int at = y * to_w + x, is = bytes > 1 ? new[at] : ((uint8_t *) new)[at];
			double sum = 0;
			for (int i = 0; exact && i < across * down; i++) {
				const int from = (y * down + i / across) * from_w + x * across + i % across;
				sum += bytes > 1 ? old[from] : ((uint8_t *) old)[from];
			}
			if (is < least || is > most || (exact && fabs(is - sum / (across * down)) > .501))
				fail("%d x %d to %d x %d: %d at %d, %d", from_w, from_h, to_w, to_h, is, x, y);
		}
}

/* ---- Random pictures ---- */

static void
must(avifResult result, const char *what)
{
	if (result) {
		printf("%s: %s\n", what, avifResultToString(result));
		exit(1);
	}
}

static void
fill(uint8_t *plane, int stride, int w, int h, int bits, int start)
{
	/* A slope, some noise, and an area with only one level */
	const int most = (1 << bits) - 1, right = some(9) - 4, down = some(9) - 4, noise = some(3) ? some(most / 8) + 1 : 1, flat = some(2) * some(w);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			int v = x < flat ? start : start + (right * x + down * y) * (1 << (bits - 8)) / 4 + (int) some(noise);
			v = v < 0 ? 0 : v > most ? most : v;
			if (bits > 8)
				((uint16_t *) (plane + y * stride))[x] = v;
			else
				plane[y * stride + x] = v;
		}
}

static avifImage *
random_image(int w, int h, avifPixelFormat format, int bits, int alpha)
{
	avifImage *const im = avifImageCreate(w, h, bits, format);
	must(avifImageAllocatePlanes(im, alpha ? AVIF_PLANES_ALL : AVIF_PLANES_YUV), "planes");
	avifPixelFormatInfo info;
	avifGetPixelFormatInfo(format, &info);
	for (int i = 0; i < (format == AVIF_PIXEL_FORMAT_YUV400 ? 1 : 3); i++)
		fill(im->yuvPlanes[i], im->yuvRowBytes[i], i ? (w + info.chromaShiftX) >> info.chromaShiftX : w,
			i ? (h + info.chromaShiftY) >> info.chromaShiftY : h, bits, some(1 << bits));
	if (alpha)
		fill(im->alphaPlane, im->alphaRowBytes, w, h, bits, some(1 << bits));
	return im;
}

/* What the numbers mean, and how to show the picture */
static void
random_meaning(avifImage *im)
{
	static const uint8_t matrices[] = { 1, 2, 4, 5, 6, 6, 6, 7, 9, 12, 0, 8, 16 }, primaries[] = { 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22 };
	im->yuvRange = some(3) ? AVIF_RANGE_FULL : AVIF_RANGE_LIMITED;
	im->matrixCoefficients = matrices[some(sizeof(matrices))];
	im->colorPrimaries = primaries[some(sizeof(primaries))];
	im->transferCharacteristics = some(19);
	if (!some(3)) {
		uint8_t profile[600];
		const int size = 3 + some(sizeof(profile) - 2);
		for (int i = 0; i < size; i++)
			profile[i] = some(256);
		must(avifImageSetProfileICC(im, profile, size), "profile");
	}
	if (im->matrixCoefficients == 0 && im->yuvFormat != AVIF_PIXEL_FORMAT_YUV444)
		im->matrixCoefficients = 6;
	if (im->matrixCoefficients == 16 && im->depth != 10)
		im->matrixCoefficients = 8;
	if (im->matrixCoefficients == 8 || im->matrixCoefficients == 16)
		im->yuvRange = AVIF_RANGE_FULL;
	im->alphaPremultiplied = im->alphaPlane && !some(3);
	if (!some(3)) {
		im->transformFlags |= AVIF_TRANSFORM_IROT;
		im->irot.angle = some(4);
	}
	if (!some(3)) {
		im->transformFlags |= AVIF_TRANSFORM_IMIR;
		im->imir.axis = some(2);
	}
	if (!some(3)) {
		avifCropRect part = { .width = 1 + some(im->width), .height = 1 + some(im->height) };
		part.x = some(im->width - part.width + 1);
		part.y = some(im->height - part.height + 1);
		avifDiagnostics diagnostics;
		if (avifCleanApertureBoxFromCropRect(&im->clap, &part, im->width, im->height, &diagnostics))
			im->transformFlags |= AVIF_TRANSFORM_CLAP;
		/* Damaged numbers */
		if (!some(4))
			((uint32_t *) &im->clap)[some(8)] = some(5) - 2;
	}
}

/* Adds up to 6 frames, which move a bit and get another color in some part. */
static void
add_frames(avifEncoder *e, avifImage *im, int bits)
{
	const int count = 2 + some(5), bytes = bits > 8 ? 2 : 1;
	e->timescale = 1 + some(some(2) ? 100 : 100000);
	e->repetitionCount = some(4) - 1;
	e->keyframeInterval = some(3);
	/* The encoder has an error with these. */
	im->transformFlags = 0;
	for (int i = 0; i < count; i++) {
		must(avifEncoderAddImage(e, im, 1 + some(2 * e->timescale), 0), e->diag.error);
		uint8_t *const planes[] = { im->yuvPlanes[0], im->yuvPlanes[1], im->yuvPlanes[2], im->alphaPlane };
		const uint32_t strides[] = { im->yuvRowBytes[0], im->yuvRowBytes[1], im->yuvRowBytes[2], im->alphaRowBytes };
		const int right = some(9), down = some(5);
		for (int plane = 0; plane < 4; plane++) {
			const int stride = strides[plane], w = stride / bytes, h = !planes[plane] ? 0 : avifImagePlaneHeight(im, plane);
			for (int y = h - 1; y >= down; y--)
				memmove(planes[plane] + y * stride + right % w * bytes, planes[plane] + (y - down) * stride, (w - right % w) * bytes);
			if (h && some(2))
				fill(planes[plane], stride, 1 + some(w), 1 + some(h), bits, some(1 << bits));
		}
	}
}

/* The same picture up to 4 times. The first ones can have fewer pixels or a lower quality. */
static void
add_layers(avifEncoder *e, const avifImage *im)
{
	static const avifFraction parts[] = { { 1, 4 }, { 1, 2 }, { 3, 4 }, { 1, 1 } };
	const int extra = e->extraLayerCount = 1 + some(3);
	for (int i = 0, part = 0; i <= extra; i++) {
		part = i < extra ? part + some(4 - part) : 3;
		e->scalingMode.horizontal = e->scalingMode.vertical = parts[part];
		e->quality = some(101);
		must(avifEncoderAddImage(e, im, 1, 0), e->diag.error);
	}
}

static avifRWData
random_file(void)
{
	static const avifPixelFormat formats[] = { AVIF_PIXEL_FORMAT_YUV420, AVIF_PIXEL_FORMAT_YUV420, AVIF_PIXEL_FORMAT_YUV422,
		AVIF_PIXEL_FORMAT_YUV444, AVIF_PIXEL_FORMAT_YUV400 };
	const avifPixelFormat format = formats[some(5)];
	const int bits = some(2) ? 8 : some(2) ? 10 : 12, alpha = !some(3), grid = !some(4);
	/* In a grid, the last cells can be smaller, but this encoder wants the others to have the same size. */
	const int across = grid ? 1 + some(4) : 1, down = grid ? 1 + some(3) : 1, count = across * down;
	int w = 1 + some(some(4) ? 100 : 600), h = 1 + some(some(3) ? 100 : 700);
	/* A decoder finishes the most rows at a time at the end of such a picture. */
	if (!some(4))
		h = 128 * (1 + some(6)) - some(8);
	if (grid) {
		w = 64 + 2 * some(40);
		h = 64 + 2 * some(40);
	}
	avifEncoder *const e = avifEncoderCreate();
	e->speed = 6 + some(5);
	e->maxThreads = 1;
	e->quality = some(6) ? some(101) : 100;
	e->qualityAlpha = some(2) ? 100 : some(101);
	/* The size of the squares that are decoded together */
	must(avifEncoderSetCodecSpecificOption(e, "sb-size", some(2) ? "128" : "64"), "option");
	const avifImage *cells[12];
	avifImage *first = NULL;
	for (int i = 0; i < count; i++) {
		avifImage *const im = random_image(w, h, format, bits, alpha);
		if (!i) {
			random_meaning(first = im);
		} else {
			im->yuvRange = first->yuvRange;
			im->matrixCoefficients = first->matrixCoefficients;
			im->colorPrimaries = first->colorPrimaries;
			im->transferCharacteristics = first->transferCharacteristics;
			must(avifImageSetProfileICC(im, first->icc.data, first->icc.size), "profile");
			im->alphaPremultiplied = first->alphaPremultiplied;
			im->transformFlags = first->transformFlags;
			im->irot = first->irot;
			im->imir = first->imir;
			im->clap = first->clap;
		}
		cells[i] = im;
	}
	avifRWData file = AVIF_DATA_EMPTY;
	const int kind = count > 1 ? 4 : some(4);
	if (kind < 2)
		add_frames(e, first, bits);
	else if (kind == 2)
		add_layers(e, first);
	else
		must(count > 1 ? avifEncoderAddImageGrid(e, across, down, cells, AVIF_ADD_IMAGE_FLAG_SINGLE) :
			avifEncoderAddImage(e, first, 1, AVIF_ADD_IMAGE_FLAG_SINGLE), e->diag.error);
	must(avifEncoderFinish(e, &file), e->diag.error);
	avifEncoderDestroy(e);
	for (int i = 0; i < count; i++)
		avifImageDestroy((avifImage *) cells[i]);
	return file;
}

/* The place of a box with this name behind `at`, or of its end if there is none */
static size_t
find_box(const uint8_t *data, size_t size, size_t at, const char *name)
{
	while (at + 4 < size && memcmp(data + at, name, 4))
		at++;
	return at + 4 < size ? at : size;
}

/* Turns the property with the bits of the samples into one that chooses layers. This has to be marked as one that matters. */
static void
choose_layers(uint8_t *data, size_t size)
{
	const size_t at = find_box(data, size, 0, "pixi"), list = find_box(data, size, at, "ipma");
	if (list + 256 >= size)
		return;
	const int point = some(2);
	memcpy(data + at, point ? "a1op" : "lsel", 4);
	data[at + 4] = point ? some(4) : 0;
	data[at + 5] = some(some(4) ? 4 : 256);
	int number = 1;
	for (size_t i = find_box(data, size, 0, "ipco") + 4; i + 4 < at; i += data[i + 3] + 256 * data[i + 2])
		number++;
	for (size_t i = list + 12; i < list - 4 + data[list - 1]; i++)
		data[i] |= data[i] == number ? 128 : 0;
}

/* Another size than that of the frames */
static void
change_size(uint8_t *data, size_t size)
{
	const char *const name = some(2) ? "ispe" : "tkhd";
	size_t at = find_box(data, size, 0, name);
	if (some(2))
		at = find_box(data, size, at + 4, name);
	at += *name == 'i' ? 8 : 92;
	if (at + 8 >= size)
		return;
	uint8_t *const p = data + at + 4 * some(2) + (*name == 'i' ? 2 : 0);
	const int n = 256 * p[0] + p[1], to = some(2) ? 1 + some(2 * n) : n + 1 - 2 * some(2);
	p[0] = to >> 8;
	p[1] = to;
}

/* Writes the places of the items again, with another kind of place for the last one of these, which a grid is: 0 is the file, 1 is
 * the data between the boxes, and the others are nothing that we or libavif can read. Returns a copy. */
static uint8_t *
change_place(const uint8_t *data, size_t *size, int method)
{
	const size_t at = find_box(data, *size, 0, "iloc"), meta = find_box(data, *size, 0, "meta");
	uint8_t *const copy = malloc(*size + 64);
	memcpy(copy, data, *size);
	if (at + 12 >= *size || data[at + 4] || data[at + 8] != 0x44 || data[at + 9])
		return copy;
	const int count = 256 * data[at + 10] + data[at + 11], more = 2 * count;
	size_t from = at + 12, to = from;
	copy[at + 4] = 1;
	for (int i = 0; i < count; i++) {
		const int extents = 256 * data[from + 4] + data[from + 5], rest = 4 + 8 * extents;
		memcpy(copy + to, data + from, 2);
		copy[to + 2] = 0;
		copy[to + 3] = i == 0 ? method : 0;
		memcpy(copy + to + 4, data + from + 2, rest);
		for (int k = 0; k < extents; k++) {
			uint8_t *const place = copy + to + 8 + 8 * k;
			uint32_t n = (uint32_t) place[0] << 24 | place[1] << 16 | place[2] << 8 | place[3];
			n += more;
			for (int j = 0; j < 4; j++)
				place[j] = n >> (24 - 8 * j);
		}
		from += 2 + rest;
		to += 4 + rest;
	}
	memcpy(copy + to, data + from, *size - from);
	*size += more;
	for (int i = 0; i < 2; i++) {
		uint8_t *const all = copy + (i ? at : meta) - 4;
		const int n = 256 * all[2] + all[3] + more;
		all[2] = n >> 8;
		all[3] = n;
	}
	return copy;
}

/* Changes a number in one of the boxes that say what the items are, mostly to a small one. Few random bytes do that. */
static void
change_number(uint8_t *data, size_t size)
{
	static const char names[][5] = { "iloc", "iinf", "infe", "iref", "dimg", "auxl", "pitm", "ipma", "ispe", "grid", "idat", "mdat" };
	size_t at = 0;
	const char *const name = names[some(sizeof(names) / sizeof(*names))];
	for (int i = some(3); i >= 0; i--) {
		const size_t next = find_box(data, size, at + (at > 0), name);
		at = next < size ? next : at;
	}
	const size_t place = at + 4 + some(40);
	if (!at || place >= size)
		return;
	data[place] = some(4) ? some(5) : some(256);
}

/* Changes a few bytes, mostly in the boxes, and sometimes the size */
static void
damage(uint8_t *data, size_t *size)
{
	const size_t boxes = *size < 700 ? *size : 700;
	for (int i = 1 + some(4); i; i--) {
		const size_t at = some(some(5) ? boxes : *size);
		data[at] = some(2) ? some(256) : some(2) ? data[at] + some(3) - 1 : data[at] ^ 1 << some(8);
	}
	if (!some(10))
		*size = 1 + some(*size);
}

/* A copy that differs from the file in one of these ways */
static uint8_t *
damaged_copy(const uint8_t *data, size_t *size)
{
	const int way = some(12);
	if (way < 2)
		return change_place(data, size, some(4));
	uint8_t *const copy = memcpy(malloc(*size), data, *size);
	if (way == 2)
		choose_layers(copy, *size);
	else if (way == 3)
		change_size(copy, *size);
	else if (way < 7)
		for (int i = 1 + some(3); i; i--)
			change_number(copy, *size);
	else
		damage(copy, size);
	return copy;
}

/* Our reader alone is much faster, so it can read many more damaged files. The sanitizers see what goes wrong. */
static void
read_damaged(const uint8_t *data, size_t size)
{
	uint8_t *const copy = damaged_copy(data, &size), *const end = memcpy(malloc(size), copy, size);
	free(copy);
	AvifStill still = { .kernel = KERNEL_LANCZOS, .bound_w = some(2) * 50, .bound_h = some(2) * 50 };
	const int status = read_avif(&still, end, size);
	free(still.pixels);
	if (status == 409) {
		AvifMovie m;
		for (int s = open_avif_movie(&m, end, size, some(2) ? UINT32_MAX : 1 + some(3)); !s && m.frames > 0; m.frames--)
			s = next_avif_frame(&m);
		close_avif_movie(&m);
	} else if (status && status != 413 && status != 415 && status != 422) {
		fail("a damaged file: %d", status);
	}
	free(end);
}

static int
compare_file(const char *name)
{
	FILE *const f = fopen(name, "rb");
	if (!f) {
		perror(name);
		return 0;
	}
	fseek(f, 0, SEEK_END);
	const long size = ftell(f);
	uint8_t *const data = malloc(size);
	rewind(f);
	if (fread(data, 1, size, f) == (size_t) size)
		printf("%s: %d\n", name, compare(data, size, name, 0));
	fclose(f);
	free(data);
	return 1;
}

/* Without the box that says what the colors mean, the AV1 data does. */
static void
compare_without_colors(const avifRWData *file, const char *name)
{
	uint8_t *const copy = memcpy(malloc(file->size), file->data, file->size);
	int found = 0;
	for (size_t i = 0; i + 4 <= file->size; i++)
		if (!memcmp(copy + i, "colr", 4)) {
			memcpy(copy + i, "free", 4);
			found = 1;
		}
	char all[60];
	snprintf(all, sizeof(all), "%s, without colr", name);
	if (found)
		compare(copy, file->size, all, 1);
	free(copy);
}

/* The description of a grid can be in the file, but not between boxes that aren't there, or at a place of a kind that doesn't exist. */
static void
check_places(void)
{
	avifEncoder *const e = avifEncoderCreate();
	e->speed = 10;
	const avifImage *cells[2];
	for (int i = 0; i < 2; i++)
		cells[i] = random_image(64, 64, AVIF_PIXEL_FORMAT_YUV420, 8, 0);
	avifRWData file = AVIF_DATA_EMPTY;
	must(avifEncoderAddImageGrid(e, 2, 1, cells, AVIF_ADD_IMAGE_FLAG_SINGLE), "grid");
	must(avifEncoderFinish(e, &file), "grid");
	for (int method = 0; method < 4; method++) {
		size_t size = file.size;
		uint8_t *const copy = change_place(file.data, &size, method);
		char name[40];
		snprintf(name, sizeof(name), "a grid at a place of kind %d", method);
		/* What was there before in the memory that isn't set can be anything. */
		const int status = compare(copy, size, name, 1);
		if (status != (method ? 422 : 0) || size == file.size)
			fail("%s: %d", name, status);
		free(copy);
	}
	avifRWDataFree(&file);
	avifEncoderDestroy(e);
	for (int i = 0; i < 2; i++)
		avifImageDestroy((avifImage *) cells[i]);
}

/* An animation with more pixels than all of its frames can have. The first one alone has the limit of a still picture. */
static void
check_large_movie(void)
{
	enum { W = 4096, H = 1032 };
	avifEncoder *const e = avifEncoderCreate();
	e->speed = 10;
	avifRWData file = AVIF_DATA_EMPTY;
	for (int i = 0; i < 2; i++) {
		avifImage *const im = avifImageCreate(W, H, 8, AVIF_PIXEL_FORMAT_YUV420);
		must(avifImageAllocatePlanes(im, AVIF_PLANES_YUV), "planes");
		memset(im->yuvPlanes[0], 90 + 50 * i, im->yuvRowBytes[0] * H);
		for (int k = 1; k < 3; k++)
			memset(im->yuvPlanes[k], 128, im->yuvRowBytes[k] * H / 2);
		must(avifEncoderAddImage(e, im, 1, AVIF_ADD_IMAGE_FLAG_NONE), "a large animation");
		avifImageDestroy(im);
	}
	must(avifEncoderFinish(e, &file), "a large animation");
	AvifMovie m;
	const int all = open_avif_movie(&m, file.data, file.size, UINT32_MAX);
	close_avif_movie(&m);
	AvifStill still = { .kernel = KERNEL_LANCZOS, .bound_w = 100, .first = 1 };
	const int alone = read_avif(&still, file.data, file.size);
	if (all != 413 || alone || !still.first || still.width != 100)
		fail("a large animation: %d, and %d for its first frame", all, alone);
	free(still.pixels);
	avifRWDataFree(&file);
	avifEncoderDestroy(e);
}

int
main(int argc, char **argv)
{
	if (argc > 1 && strchr(argv[1], '.')) {
		for (int i = 1; i < argc; i++)
			compare_file(argv[i]);
		return finish();
	}
	const int count = rounds(argc, argv, 60);
	int read = 0, survived = 0;
	for (int i = 0; i < 1000; i++)
		check_fit();
	check_places();
	check_large_movie();
	for (int i = 0; i < count; i++) {
		char name[40];
		const uint64_t start = seed;
		avifRWData file = random_file();
		snprintf(name, sizeof(name), "file %d of seed %llu", i, (unsigned long long) start);
		const long before = failures;
		const int status = compare(file.data, file.size, name, 0);
		read += !status;
		if (i % 4 == 0)
			compare_without_colors(&file, name);
		if (failures > before) {
			snprintf(name, sizeof(name), "file-%d.avif", i);
			FILE *const f = fopen(name, "wb");
			if (f) {
				fwrite(file.data, 1, file.size, f);
				fclose(f);
			}
		}
		for (int j = 0; j < 50; j++)
			read_damaged(file.data, file.size);
		for (int j = 0; j < 10; j++) {
			size_t size = file.size;
			uint8_t *const copy = damaged_copy(file.data, &size);
			snprintf(name, sizeof(name), "file %d, damage %d", i, j);
			const long before = failures;
			survived += !compare(copy, size, name, 1);
			if (failures > before) {
				snprintf(name, sizeof(name), "file-%d-damage-%d.avif", i, j);
				FILE *const f = fopen(name, "wb");
				if (f) {
					fwrite(copy, 1, size, f);
					fclose(f);
				}
			}
			free(copy);
		}
		avifRWDataFree(&file);
	}
	printf("%d of %d files are the same, and %d damaged ones still have pictures. Levels are off by %.3f at most.\n",
		read, count, survived, worst);
	printf("The first frame is a picture of its own in %d of %d animations.\n", starts_alone, starts);
	if (10 * starts_alone < 9 * starts)
		fail("too few of them");
	if (borrowed > 2 + survived / 20)
		fail("%ld damaged pictures with cells are only read by libavif", borrowed);
	return finish();
}

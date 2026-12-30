/* Compares our reader for AVIF files with libavif: all kinds of pictures that
 * its encoder can write, and damaged files. */
#include <aom/aom_encoder.h>
#include <avif/avif.h>
#include "check.h"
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
	int orientation, moves, exact;
	const uint8_t *data;
	size_t size;
} Other;

/* Damaged files can have coefficients that no encoder may write, see avif-wild.c. */
int is_wild(const uint8_t *data, size_t size);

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
	o->moves = d->imageCount > 1;
	if (d->image->width > 8192 || d->image->height > 8192 || d->image->width * d->image->height > MOST_PIXELS)
		return 413;
	if ((status = status_of(avifDecoderNextImage(d))))
		return status;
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
	avifRGBImage rgb;
	avifRGBImageSetDefaults(&rgb, im);
	/* It would divide by alpha after it rounded. */
	rgb.alphaPremultiplied = im->alphaPremultiplied;
	o->exact = im->matrixCoefficients == 16;
	rgb.depth = o->exact ? 8 : 16;
	rgb.format = AVIF_RGB_FORMAT_RGBA;
	rgb.rowBytes = 8 * im->width;
	rgb.pixels = (uint8_t *) (o->pixels = malloc(rgb.rowBytes * im->height));
	status = status_of(avifImageYUVToRGB(im, &rgb));
	for (unsigned y = 0; o->exact && !status && y < im->height; y++)
		for (int x = 4 * im->width - 1; x >= 0; x--)
			o->pixels[y * 4 * im->width + x] = 257 * rgb.pixels[y * rgb.rowBytes + x];
	return status;
}

/* The largest difference from the exact values. Colors that have to be divided by
 * a small alpha are less exact. */
static double worst;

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
same_pixels(const AvifStill *still, const Other *o, const char *name)
{
	const avifCropRect *const p = &o->part;
	const int turned = o->orientation >= 5, w = turned ? p->height : p->width, h = turned ? p->width : p->height;
	if (still->width != w || still->height != h || still->source_w != w || still->source_h != h) {
		fail("%s: %d x %d from %d x %d instead of %d x %d", name, still->width, still->height, still->source_w, still->source_h, w, h);
		return;
	}
	const int all = o->decoder->image->width;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			int column, row;
			before_turn(o->orientation, p->width, p->height, x, y, &column, &row);
			const uint8_t *const is = still->pixels + 4 * (y * w + x);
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

/* Returns our status. This has to read whatever the other one reads. */
static int
compare(const uint8_t *data, size_t size, const char *name, int damaged)
{
	Other o = { 0 };
	uint8_t *const copy = memcpy(malloc(size), data, size);
	AvifStill still = { .kernel = KERNEL_LANCZOS };
	const int status = read_avif(&still, copy, size), other = read_other(&o, data, size);
	if (!status && !other)
		same_pixels(&still, &o, name);
	/* Animations and layers are for the other one. */
	else if (damaged && status == 422 && !other && has_cells(data, size))
		borrowed++;
	else if (status != 415 && (!other || !damaged) && status != other)
		fail("%s: %d instead of %d (%s)", name, status, other, o.decoder->diag.error);
	free(still.pixels);
	/* It also has to make any smaller size, with and without a picture. */
	still = (AvifStill) { .kernel = some(2) ? KERNEL_LANCZOS : KERNEL_SHORT, .bound_w = some(2) * (1 + some(700)), .bound_h = some(2) * (1 + some(700)) };
	if (read_avif(&still, copy, size) != status)
		fail("%s: another status for %d x %d", name, still.bound_w, still.bound_h);
	free(still.pixels);
	free(copy);
	free(o.pixels);
	avifDecoderDestroy(o.decoder);
	return status;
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

/* Our library has only one of the ways to encode. */
aom_codec_err_t __real_aom_codec_enc_config_default(aom_codec_iface_t *kind, aom_codec_enc_cfg_t *config, unsigned int usage);
aom_codec_err_t
__wrap_aom_codec_enc_config_default(aom_codec_iface_t *kind, aom_codec_enc_cfg_t *config, unsigned int usage)
{
	(void) usage;
	return __real_aom_codec_enc_config_default(kind, config, AOM_USAGE_REALTIME);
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
			im->alphaPremultiplied = first->alphaPremultiplied;
			im->transformFlags = first->transformFlags;
			im->irot = first->irot;
			im->imir = first->imir;
			im->clap = first->clap;
		}
		cells[i] = im;
	}
	avifRWData file = AVIF_DATA_EMPTY;
	must(count > 1 ? avifEncoderAddImageGrid(e, across, down, cells, AVIF_ADD_IMAGE_FLAG_SINGLE) :
		avifEncoderAddImage(e, first, 1, AVIF_ADD_IMAGE_FLAG_SINGLE), e->diag.error);
	must(avifEncoderFinish(e, &file), e->diag.error);
	avifEncoderDestroy(e);
	for (int i = 0; i < count; i++)
		avifImageDestroy((avifImage *) cells[i]);
	return file;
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

int
main(int argc, char **argv)
{
	if (argc > 1 && strchr(argv[1], '.')) {
		for (int i = 1; i < argc; i++)
			compare_file(argv[i]);
		return finish();
	}
	const int count = rounds(argc, argv, 150);
	int read = 0, left = 0, survived = 0;
	for (int i = 0; i < count; i++) {
		char name[40];
		const uint64_t start = seed;
		avifRWData file = random_file();
		snprintf(name, sizeof(name), "file %d of seed %llu", i, (unsigned long long) start);
		const long before = failures;
		const int status = compare(file.data, file.size, name, 0);
		read += !status;
		left += status == 415;
		if (failures > before) {
			snprintf(name, sizeof(name), "file-%d.avif", i);
			FILE *const f = fopen(name, "wb");
			if (f) {
				fwrite(file.data, 1, file.size, f);
				fclose(f);
			}
		}
		for (int j = 0; j < 10; j++) {
			size_t size = file.size;
			uint8_t *const copy = memcpy(malloc(size), file.data, size);
			damage(copy, &size);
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
	printf("%d of %d files are the same, %d are for libavif, and %d damaged ones still have pictures. Levels are off by %.3f at most.\n",
		read, count, left, survived, worst);
	if (borrowed > 2 + survived / 20)
		fail("%ld damaged pictures with cells are only read by libavif", borrowed);
	return finish();
}

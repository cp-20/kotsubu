/* Read the files of the AVIF writer with libavif. */
#include <avif/avif.h>
#include "../avif-writer.h"
#include "check.h"

enum { KINDS_OF_ALPHA = 4 };

/* A picture with some shapes. Its alpha channel is of a kind: 0 opaque, 1 a
 * shape, 2 a shape with smooth edges, 3 noise. */
static void
paint(uint8_t *rgba, int width, int height, int alpha)
{
	const int parts[8] = { some(256), some(256), some(256), some(256), some(256), some(256), some(256), some(256) };
	const double x0 = some(width + 1), y0 = some(height + 1), r = 1 + some(width / 2 + 1), period = 2 + some(40);
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			uint8_t *const p = rgba + 4 * (y * width + x);
			const double distance = r - hypot(x - x0, y - y0), wave = 20 * sin(x / period) * cos(y / period);
			for (int k = 0; k < 3; k++)
				p[k] = fmax(0, fmin(255, parts[4 * (distance > 0) + k] + wave));
			p[3] = alpha == 0 ? 255 : alpha == 1 ? 255 * (distance > 0) :
				alpha == 2 ? 255 * fmax(0, fmin(1, distance / 3)) : some(256);
		}
	}
}

/* A fine pattern of black and white, or its opposite: no other changes between frames are larger. */
static void
paint_pattern(uint8_t *rgba, int width, int height, int number, int opposite)
{
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const int column = x >> (number >> 1 & 3) & 1, row = y >> (number >> 3 & 3) & 1;
			memset(rgba + 4 * (y * width + x), (number & 1 ? column ^ row : number & 32 ? column : row) ^ opposite ? 255 : 0, 3);
			rgba[4 * (y * width + x) + 3] = 255;
		}
	}
}

static uint8_t *
bytes_of_output(const Output *out)
{
	uint8_t *const data = malloc(out->size);
	size_t size = 0;
	for (const Piece *p = out->first; p && size + p->size <= out->size; size += p->size, p = p->next)
		memcpy(data + size, p->data, p->size);
	if (size != out->size)
		fail("the pieces have %zu bytes instead of %zu", size, out->size);
	return data;
}

/* The luma and the colors of the pixel at x, y. When halved, the colors are the mean of its square of four pixels. */
static void
planes_at(const uint8_t *rgba, int width, int height, int x, int y, int half, double planes[3])
{
	double sum[3] = { 0 };
	for (int i = 0; i < 4; i++) {
		const int across = half ? (x & ~1) + (i & 1) : x, down = half ? (y & ~1) + (i >> 1) : y;
		const uint8_t *const p = rgba + 4 * ((down < height ? down : y) * width + (across < width ? across : x));
		for (int k = 0; k < 3; k++)
			sum[k] += p[k] / 4.0;
	}
	const uint8_t *const own = rgba + 4 * (y * width + x);
	const double luma = 0.299 * sum[0] + 0.587 * sum[1] + 0.114 * sum[2];
	planes[0] = 0.299 * own[0] + 0.587 * own[1] + 0.114 * own[2];
	planes[1] = 128 + (sum[2] - luma) / 1.772;
	planes[2] = 128 + (sum[0] - luma) / 1.402;
}

/* Are the pixels hardly seen of which a sample is the color? Then it can be any other one. */
static int
is_faint(const uint8_t *rgba, int width, int height, int x, int y, int half)
{
	for (int i = 0; i < 1 + 3 * half; i++) {
		const int across = half ? (x & ~1) + (i & 1) : x, down = half ? (y & ~1) + (i >> 1) : y;
		if (across < width && down < height && rgba[4 * (down * width + across) + 3] < 32)
			return 1;
	}
	return 0;
}

/* Compare a decoded picture with its source. `opaque` is whether nothing in the file is transparent. */
static void
compare(const char *name, const avifImage *im, const uint8_t *rgba, int quality, int opaque)
{
	const int half = im->yuvFormat == AVIF_PIXEL_FORMAT_YUV420;
	const int width = im->width, height = im->height, exact = quality == 100;
	double errors[4] = { 0 };
	if ((im->alphaPlane == NULL) != opaque) {
		fail("%s: %s alpha channel", name, opaque ? "an" : "no");
		return;
	}
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const uint8_t *const p = rgba + 4 * (y * width + x);
			double expected[3];
			planes_at(rgba, width, height, x, y, half, expected);
			for (int k = 0; k < 3; k++) {
				const int h = k ? half : 0, is = im->yuvPlanes[k][(y >> h) * im->yuvRowBytes[k] + (x >> h)];
				if (exact || !is_faint(rgba, width, height, x, y, h))
					errors[k] += (is - expected[k]) * (is - expected[k]);
				if (exact && is != p[k == 0 ? 1 : k == 1 ? 2 : 0]) {
					fail("%s: plane %d is %d at %d, %d", name, k, is, x, y);
					return;
				}
			}
			const int alpha = im->alphaPlane ? im->alphaPlane[y * im->alphaRowBytes + x] : 255;
			errors[3] += (alpha - p[3]) * (alpha - p[3]);
			if (exact && alpha != p[3]) {
				fail("%s: alpha is %d instead of %d at %d, %d", name, alpha, p[3], x, y);
				return;
			}
		}
	}
	/* A superblock with much contrast has larger steps: about 9 for the colors with quality 99, and more for fast waves. A small picture is only
	 * one of them, so it has their errors everywhere. */
	for (int k = 0; k < 4 && !exact; k++) {
		if (errors[k] / (width * height) > 16 + (100 - quality) * (100 - quality) / (k < 3 ? 2 : 1.2))
			fail("%s: the mean squared error of plane %d is %.1f", name, k, errors[k] / (width * height));
	}
}

/* The planes of a JPEG file for a picture, as avif-writer.h describes them */
static uint8_t *
planes_of(const uint8_t *rgba, int width, int height, enum AvifInput input)
{
	const int half = input == AVIF_HALVED, across = (width + 15) & ~15, down = (height + 15) & ~15;
	uint8_t *const all = malloc(avif_input_size(width, height, input)), *to = all;
	for (int k = 0; k < 3; k++) {
		const int h = k ? half : 0;
		for (int y = 0; y < down >> h; y++) {
			for (int x = 0; x < across >> h; x++) {
				double sum = 0;
				for (int i = 0; i < 1 << 2 * h; i++) {
					const int u = fmin((x << h) + (i & 1), width - 1), v = fmin((y << h) + (i >> 1), height - 1);
					const uint8_t *const p = rgba + 4 * (v * width + u);
					const double luma = 0.299 * p[0] + 0.587 * p[1] + 0.114 * p[2];
					sum += k == 0 ? luma : k == 1 ? 128 + (p[2] - luma) / 1.772 : 128 + (p[0] - luma) / 1.402;
				}
				*to++ = fmin(255, fmax(0, round(sum / (1 << 2 * h))));
			}
		}
	}
	return all;
}

/* `pattern` is the number of one, or -1 */
static void
check(int frames, int pattern)
{
	const int most = frames > 1 ? 100 : 200, width = pattern < 0 ? 1 + some(most) : 64 + some(40), height = pattern < 0 ? 1 + some(most) : 64;
	const int least = pattern < 0 ? 1 : 20, quality = some(4) ? least + some(100 - least) : 100, alpha = pattern < 0 ? some(KINDS_OF_ALPHA) : 0;
	const enum AvifInput input = quality == 100 || alpha || frames > 1 ? AVIF_PIXELS : some(3);
	const int halved = input == AVIF_HALVED || (input == AVIF_PIXELS && some(2));
	const enum Effort effort = some(3);
	const unsigned plays = some(3) ? some(5) : (unsigned) some(-1);
	/* What the colors mean: nothing, two numbers, or a profile */
	uint8_t colors[3000];
	const int kind = some(3), size_of_colors = !kind ? 0 : kind == 1 ? 2 : 132 + some(sizeof(colors) - 131);
	for (int i = 0; i < size_of_colors; i++)
		colors[i] = kind == 1 ? (const uint8_t[]) { 1, 9, 12, 13, 16, 18 }[some(3) + 3 * i] : some(256);
	/* Without losses, a file with a profile has the numbers of sRGB. */
	const int usual = !kind || (kind == 2 && quality == 100), primaries = usual ? 1 : kind == 1 ? colors[0] : 2, transfer = usual ? 13 : kind == 1 ? colors[1] : 2;
	char name[160];
	snprintf(name, sizeof(name), "%d x %d, quality %d, alpha %d, input %d, halved %d, %d frames, %u plays, %d bytes for colors, effort %d", width, height, quality, alpha, input, halved, frames, plays, size_of_colors, effort);
	const size_t size = (size_t) 4 * width * height;
	uint8_t *const rgba = malloc(size * frames);
	unsigned durations[1000];
	/* The quality can change between two frames. What is left from an earlier one keeps its errors, so the lowest one until then counts. */
	int now_quality = quality, worst[1000];
	AvifWriter *const w = avif_new(&(AvifSettings) { .width = width, .height = height, .quality = quality, .input = input, .halved = halved, .effort = effort, .frames = frames, .plays = plays,
		.colors = colors, .colors_size = size_of_colors });
	for (int i = 0; i < frames; i++) {
		uint8_t *const now = rgba + size * i, *const before = i ? now - size : NULL;
		if (i && quality < 100 && !some(4))
			avif_set_quality(w, now_quality = least + some(100 - least));
		worst[i] = i && worst[i - 1] < now_quality ? worst[i - 1] : now_quality;
		durations[i] = some(4) ? 100 : some(4) ? some(1000) : some(0x1000000);
		/* Some frames stay completely or in part, and transparency can begin later. */
		paint(now, width, height, frames > 1 && some(2) ? 0 : alpha);
		if (pattern >= 0)
			paint_pattern(now, width, height, pattern, i & 1);
		else if (i && some(2))
			memcpy(now, before, size / 4 / height * some(height + 1) * 4);
		else if (i && some(2)) {
			/* Two halves of the last frame can move in different ways. */
			for (int half = 0; half < 2; half++) {
				const int across = (int) some(17) - 8, down = (int) some(17) - 8;
				for (int y = half * height / 2; y < (half + 1) * height / 2; y++)
					for (int x = 0; x < width; x++)
						if (x + across >= 0 && x + across < width && y + down >= 0 && y + down < height)
							memcpy(now + 4 * (y * width + x), before + 4 * ((y + down) * width + x + across), 4);
			}
		}
		uint8_t *const planes = input == AVIF_PIXELS ? NULL : planes_of(now, width, height, input);
		/* The writer only compares the rows that can be different, or a few more. */
		const size_t row = (size_t) 4 * width;
		int top = 0, bottom = height;
		while (before && top < bottom && !memcmp(now + top * row, before + top * row, row))
			top++;
		while (before && top < bottom && !memcmp(now + (bottom - 1) * row, before + (bottom - 1) * row, row))
			bottom--;
		if (some(2))
			top = some(top + 1), bottom += some(height - bottom + 1);
		if (!avif_add(w, planes ? planes : now, before, top, bottom, durations[i]))
			fail("%s: can't add frame %d", name, i);
		free(planes);
	}
	int opaque = 1;
	for (size_t i = 0; i < size * frames; i += 4)
		opaque &= rgba[i + 3] == 255;
	Output out = { 0 };
	if (!avif_finish(w, &out))
		fail("%s: can't finish", name);
	uint8_t *const data = bytes_of_output(&out);
	avifDecoder *const d = avifDecoderCreate();
	d->strictFlags = AVIF_STRICT_ENABLED;
	avifResult r = avifDecoderSetIOMemory(d, data, out.size);
	if (r == AVIF_RESULT_OK)
		r = avifDecoderParse(d);
	const avifImage *const im = d->image;
	if (r != AVIF_RESULT_OK)
		fail("%s: %s, %s", name, avifResultToString(r), d->diag.error);
	else if (d->imageCount != frames || (int) im->width != width || (int) im->height != height || im->depth != 8 ||
		im->yuvFormat != (halved && quality < 100 ? AVIF_PIXEL_FORMAT_YUV420 : AVIF_PIXEL_FORMAT_YUV444) || im->yuvRange != AVIF_RANGE_FULL || im->colorPrimaries != primaries ||
		im->transferCharacteristics != transfer || im->matrixCoefficients != (quality == 100 ? 0 : 6))
		fail("%s: %d frames of %u x %u with the primaries %d and the curve %d", name, d->imageCount, im->width, im->height, im->colorPrimaries, im->transferCharacteristics);
	else if (im->icc.size != (kind == 2 ? (size_t) size_of_colors : 0) || (kind == 2 && memcmp(im->icc.data, colors, size_of_colors)))
		fail("%s: the profile has %zu bytes", name, im->icc.size);
	else {
		const int expected = plays == 0 ? AVIF_REPETITION_COUNT_INFINITE : plays > INT32_MAX ? INT32_MAX - 1 : (int) plays - 1;
		if (frames > 1 && d->repetitionCount != expected)
			fail("%s: %d repetitions", name, d->repetitionCount);
		for (int i = 0; i < frames; i++) {
			if ((r = avifDecoderNextImage(d)) != AVIF_RESULT_OK) {
				fail("%s: frame %d: %s, %s", name, i, avifResultToString(r), d->diag.error);
				break;
			}
			if (frames > 1 && (d->timescale != 1000 || d->imageTiming.durationInTimescales != (durations[i] ? durations[i] : 1)))
				fail("%s: frame %d takes %d", name, i, (int) d->imageTiming.durationInTimescales);
			compare(name, d->image, rgba + size * i, worst[i], opaque);
		}
	}
	avifDecoderDestroy(d);
	free(data);
	output_clear(&out);
	avif_free(w);
	free(rgba);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 200);
	for (int i = 0; i < 64; i++)
		check(3, i);
	for (int i = 0; i < n; i++)
		check(some(2) ? 1 : 2 + some(6), -1);
	printf("AVIF: %d files\n", n);
	return finish();
}

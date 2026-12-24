/* What the tags of a TIFF or BigTIFF file say about its first picture:
 * https://www.itu.int/itudoc/itu-t/com16/tiff-fx/docs/tiff6.pdf */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* The values of a tag in the file, or none if the count is 0 */
typedef struct {
	uint32_t at, count;
	int type;
} TiffValues;

enum TiffCompression {
	TIFF_PLAIN = 1, TIFF_FAX_ROWS = 2, TIFF_FAX3 = 3, TIFF_FAX4 = 4, TIFF_LZW = 5, TIFF_OLD_JPEG = 6, TIFF_JPEG = 7,
	TIFF_DEFLATE = 8, TIFF_NEXT = 32766, TIFF_FAX_WORDS = 32771, TIFF_PACKBITS = 32773, TIFF_THUNDER = 32809,
	TIFF_PIXAR = 32909, TIFF_OLD_DEFLATE = 32946, TIFF_LOG = 34676, TIFF_LOG24 = 34677, TIFF_WEBP = 50001,
};
enum TiffColors { TIFF_GRAY, TIFF_RGB, TIFF_PALETTE, TIFF_CMYK, TIFF_YCC, TIFF_LAB };
enum TiffAlpha { TIFF_OPAQUE, TIFF_ASSOCIATED, TIFF_STRAIGHT };

enum {
	TIFF_MOST_ROW = 1 << 22,       /* bytes of a row in a strip or tile */
	TIFF_MOST_USED = 5,            /* the samples of a pixel that count: CMYK with alpha */
};

typedef struct {
	const uint8_t *file;
	size_t size;
	int big, large;                /* the order of bytes in numbers, and whether it's a BigTIFF file */

	int w, h, orientation;
	enum TiffCompression compression;
	int predictor, reversed;       /* reversed: the first pixel is in the lowest bit of a byte. */
	int fax_options;

	/* The samples of a pixel: how many the colors have, then the alpha, if any,
	 * then others which don't count */
	enum TiffColors colors;
	int inverted;                  /* gray: 0 is white. */
	int channels, samples;
	enum TiffAlpha alpha;
	int bits, real;                /* real: floating point */
	int planar;                    /* each sample has strips or tiles of its own */
	int across_y, down_y;          /* YCbCr: the pixels which share their colors */
	int jpeg_ycc;                  /* JPEG data with YCbCr, which is decoded to RGB */
	int old_across, old_down;      /* old JPEG data: the same as above, without use for the rows */

	/* The strips or tiles */
	int tiled, part_w, part_h, columns, rows;
	TiffValues places, sizes;

	TiffValues palette, luma, black_white, white, profile, tables;
	/* Old JPEG data: a whole stream, or its parts */
	TiffValues stream, stream_size, restart, old_tables[3];
	/* What was made from them */
	const uint8_t *joined;
	size_t joined_size;
} Tiff;

/* Read them. The result is 0, 413, 415 or 422. */
int tiff_tags(Tiff *t, const uint8_t *file, size_t size);

/* A number of a tag that has at least so many. Other types and negative numbers
 * are UINT32_MAX, like all numbers which are too large. */
uint32_t tiff_integer(const Tiff *t, const TiffValues *v, uint32_t i);
float tiff_real(const Tiff *t, const TiffValues *v, uint32_t i);

/* YCbCr: are the colors those of JPEG files? */
int tiff_usual_ycc(const Tiff *t);

/* How many samples of a pixel count */
static inline int
tiff_used(const Tiff *t)
{
	return t->channels + (t->alpha != TIFF_OPAQUE);
}

/* The samples of a pixel in a strip or tile */
static inline int
tiff_step(const Tiff *t)
{
	return t->planar ? 1 : t->samples;
}

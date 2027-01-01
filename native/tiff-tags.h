/* What the tags of a TIFF or BigTIFF file say about its first picture:
 * https://www.itu.int/itudoc/itu-t/com16/tiff-fx/docs/tiff6.pdf */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"

/* The values of a tag in the file, or none if the count is 0 */
typedef struct {
	uint32_t at, count;
	int type, shift;               /* 2^shift: the bytes of a value */
} TiffValues;

enum TiffCompression {
	TIFF_PLAIN = 1, TIFF_FAX_ROWS = 2, TIFF_FAX3 = 3, TIFF_FAX4 = 4, TIFF_LZW = 5, TIFF_OLD_JPEG = 6, TIFF_JPEG = 7,
	TIFF_DEFLATE = 8, TIFF_NEXT = 32766, TIFF_FAX_WORDS = 32771, TIFF_PACKBITS = 32773, TIFF_THUNDER = 32809,
	TIFF_PIXAR = 32909, TIFF_OLD_DEFLATE = 32946, TIFF_LOG = 34676, TIFF_LOG24 = 34677, TIFF_WEBP = 50001,
};
enum TiffColors { TIFF_GRAY, TIFF_RGB, TIFF_PALETTE, TIFF_CMYK, TIFF_YCC, TIFF_LAB, TIFF_LIGHTNESS };
enum TiffAlpha { TIFF_OPAQUE, TIFF_ASSOCIATED, TIFF_STRAIGHT };

enum {
	TIFF_MOST_ROW = 1 << 22,       /* bytes of a row in a strip or tile, without shared colors */
	TIFF_MOST_LINE = 1 << 25,      /* and its samples */
	TIFF_SLACK = 64,               /* what can be read and written behind rows */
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

	/* The colors of a pixel, then any extra samples */
	enum TiffColors colors;
	int inverted;                  /* gray: 0 is white. */
	int channels, samples;
	enum TiffAlpha alpha;
	uint16_t skip;                 /* unused samples between the colors and the alpha */
	uint8_t sub_x, sub_y;          /* separate YCbCr planes: how much smaller Cb and Cr are, or zero */
	int bits, real;                /* real: floating point */
	int planar;                    /* each sample has strips or tiles of its own */
	int across_y, down_y;          /* YCbCr: the pixels which share their colors, see TIFF_SHARED */
	int jpeg_ycc;                  /* JPEG data with YCbCr, which is decoded to RGB */
	uint8_t old_across, old_down;  /* old JPEG data: the same as above, without use for the rows */
	uint8_t old_predictor, old_shift; /* old lossless JPEG: one predictor and point transform per scan */

	/* The strips or tiles */
	int tiled, part_w, part_h, columns, rows;
	int line;                      /* the samples of a row */
	size_t row_bytes;              /* as they are decompressed */
	TiffValues places, sizes;

	TiffValues palette, luma, black_white, white, profile, tables; /* black_white: DotRange for CMYK */
	/* Old JPEG data: a whole stream, or its parts */
	TiffValues stream, stream_size, restart, old_tables[3];
	/* What was made from them */
	uint8_t *joined;
	size_t joined_size;
} Tiff;

/* Do several pixels share their colors? Then the samples are in units: the brightness of each
 * of these pixels, and the two colors. */
#define TIFF_SHARED(t) ((t)->across_y > 1 || (t)->down_y > 1)

/* In promises: the values of a tag are inside of the file, */
#define TIFF_VALUES(t, v) ((v).count == 0 || ((v).shift >= 0 && (v).shift <= 3 && (v).count <= (t)->size >> (v).shift && \
	(v).at <= (t)->size - ((v).count << (v).shift)))
/* and the pictures which can be read */
#define TIFF_FILE(t) (object(t, sizeof(Tiff)) && (t)->size <= 1 << 28 && object((t)->file, (t)->size))
#define TIFF(t) (TIFF_SIDES(t) && TIFF_SAMPLES(t) && TIFF_UNITS(t) && TIFF_KIND(t) && TIFF_ROW(t) && TIFF_LISTS(t))
#define TIFF_SIDES(t) ((t)->w >= 1 && (t)->w <= MOST_SOURCE && (t)->h >= 1 && (t)->h <= MOST_SOURCE && PRODUCT((t)->h, (t)->w) <= 1 << 26 && \
	(t)->part_w >= 1 && (t)->part_w <= 1 << 20 && (t)->part_h >= 1 && (t)->part_h <= 1 << 20 && \
	(t)->columns >= 1 && (t)->columns <= MOST_SOURCE && (t)->rows >= 1 && (t)->rows <= MOST_SOURCE && ((t)->columns > 1) == ((t)->part_w < (t)->w))
#define TIFF_IS_LOG(t) ((t)->compression == TIFF_LOG || (t)->compression == TIFF_LOG24)
#define TIFF_BITS(t) ((t)->bits == 1 || (t)->bits == 2 || (t)->bits == 4 || (t)->bits == 8 || (t)->bits == 16 || (t)->bits == 32)
#define TIFF_SAMPLES(t) (TIFF_BITS(t) && (t)->samples >= (t)->channels && (t)->samples <= 65535 && (t)->alpha <= TIFF_STRAIGHT && \
	((t)->alpha == TIFF_OPAQUE || (t)->samples > (t)->channels + (t)->skip) && (t)->colors <= TIFF_LIGHTNESS && \
	(t)->channels == ((t)->colors == TIFF_GRAY || (t)->colors == TIFF_PALETTE || (t)->colors == TIFF_LIGHTNESS ? 1 : (t)->colors == TIFF_CMYK ? 4 : 3) && \
	((t)->colors != TIFF_PALETTE || (t)->bits <= 8) && ((t)->compression != TIFF_PIXAR || (t)->bits >= 8) && (!TIFF_IS_LOG(t) || (t)->bits == 8))
#define TIFF_UNITS(t) (SHARES((t)->across_y) && SHARES((t)->down_y) && (!TIFF_SHARED(t) || ((t)->colors == TIFF_YCC && (t)->bits == 8 && \
	!(t)->planar && (t)->samples == 3 && (t)->compression != TIFF_PIXAR && (t)->compression != TIFF_WEBP)))
/* What each kind of compression can have */
#define TIFF_STEP(t) ((t)->planar ? 1 : (t)->samples)
#define TIFF_KIND(t) ((!IS_FAX(t) || ((t)->bits == 1 && TIFF_STEP(t) == 1)) && \
	((t)->compression != TIFF_THUNDER || ((t)->bits == 4 && TIFF_STEP(t) == 1)) && \
	((t)->compression != TIFF_NEXT || (t)->bits == 2) && \
	(!TIFF_IS_LOG(t) || (!TIFF_SHARED(t) && (t)->samples == (t)->channels && (!(t)->planar || (t)->samples == 1) && \
		((t)->channels == 1 ? (t)->compression == TIFF_LOG : (t)->channels == 3))) && \
	(!IS_JPEG(t) || ((t)->bits == 8 && !TIFF_SHARED(t))) && \
	((t)->compression != TIFF_OLD_JPEG || ((t)->samples == (t)->channels && (t)->samples <= 3 && \
		SHARES((t)->old_across) && SHARES((t)->old_down))) && \
	((t)->compression != TIFF_WEBP || ((t)->bits == 8 && !(t)->planar && ((t)->samples == 3 || (t)->samples == 4))))
#define SHARES(n) ((n) == 1 || (n) == 2 || (n) == 4)
#define IS_FAX(t) ((t)->compression == TIFF_FAX_ROWS || (t)->compression == TIFF_FAX3 || (t)->compression == TIFF_FAX4 || \
	(t)->compression == TIFF_FAX_WORDS)
#define IS_DEFLATE(t) ((t)->compression == TIFF_DEFLATE || (t)->compression == TIFF_OLD_DEFLATE || (t)->compression == TIFF_PIXAR)
#define IS_JPEG(t) ((t)->compression == TIFF_JPEG || (t)->compression == TIFF_OLD_JPEG)
/* The pixels of a row that count, and the bytes of n samples */
#define TIFF_WIDTH(t) ((t)->part_w < (t)->w ? (t)->part_w : (t)->w)
#define TIFF_SAMPLE_BYTES(bits, n) ((bits) == 1 ? ((n) + 7) / 8 : (bits) == 2 ? ((n) + 3) / 4 : (bits) == 4 ? ((n) + 1) / 2 : \
	(bits) == 8 ? (n) : (bits) == 16 ? 2 * (n) : 4 * (n))
#define TIFF_UNIT_BYTES(across, down, w) (((w) + (across) - 1) / (across) * ((across) * (down) + 2))
#define TIFF_ROW(t) ((t)->line >= 1 && (t)->line <= TIFF_MOST_LINE && TIFF_SAMPLE_BYTES((t)->bits, (t)->line) <= TIFF_MOST_ROW && \
	TIFF_LINE((t)->line, (t)->part_w, TIFF_WIDTH(t), (t)->planar ? 1 : (t)->samples) && \
	(t)->row_bytes == TIFF_ROW_BYTES(t) && (t)->row_bytes <= 2 * TIFF_MOST_ROW)
#define TIFF_LINE(line, part_w, w, step) ((uint32_t) (line) >= PRODUCT(w, step) && ((step) != 1 || (line) == (part_w)) && \
	((step) != 3 || (line) == 3 * (part_w)) && ((step) != 4 || (line) == 4 * (part_w)))
#define TIFF_ROW_BYTES(t) ((t)->compression == TIFF_PIXAR ? 2 * (size_t) (t)->line : TIFF_IS_LOG(t) ? (size_t) (t)->line : \
	TIFF_SHARED(t) ? (size_t) TIFF_UNIT_BYTES((t)->across_y, (t)->down_y, (t)->part_w) : (size_t) TIFF_SAMPLE_BYTES((t)->bits, (t)->line))
#define TIFF_LISTS(t) (TIFF_VALUES(t, (t)->places) && TIFF_VALUES(t, (t)->sizes) && TIFF_VALUES(t, (t)->palette) && \
	TIFF_VALUES(t, (t)->luma) && TIFF_VALUES(t, (t)->black_white) && TIFF_VALUES(t, (t)->white) && TIFF_VALUES(t, (t)->profile) && \
	((t)->profile.count == 0 || (t)->profile.shift == 0) && TIFF_VALUES(t, (t)->tables) && TIFF_VALUES(t, (t)->stream) && \
	TIFF_VALUES(t, (t)->stream_size) && TIFF_VALUES(t, (t)->restart) && TIFF_VALUES(t, (t)->old_tables[0]) && \
	TIFF_VALUES(t, (t)->old_tables[1]) && TIFF_VALUES(t, (t)->old_tables[2]))

/* For proofs, what w pixels with so many samples have. Proof: products */
static inline void
few_samples(uint32_t w, uint32_t step)
PROMISE(
	needs(w <= MOST_SOURCE)
	writes()
	gives(step != 1 || PRODUCT(w, step) == w)
	gives(step != 2 || PRODUCT(w, step) == 2 * w)
	gives(step != 3 || PRODUCT(w, step) == 3 * w)
	gives(step != 4 || PRODUCT(w, step) == 4 * w)
)
{
	(void) w, (void) step;
}

/* The data that was joined, if any */
#define TIFF_JOINED(t) ((t)->joined_size <= 1 << 30 && growing((t)->joined, (t)->joined_size, (t)->joined_size))

/* Read them. The result is 0, 413, 415 or 422. */
int tiff_tags(Tiff *t, const uint8_t *file, size_t size)
PROMISE(
	needs(object(t, sizeof(Tiff)) && size <= 1 << 28 && object(file, size))
	writes(*t)
	gives(returned || (points(t->file, file) && t->size == size && TIFF(t)))
	gives(returned || (t->joined == NULL && t->joined_size == 0 && t->places.count <= t->size))
);

/* A number of a tag that has at least so many. Other types and negative numbers
 * are UINT32_MAX, like all numbers which are too large. */
uint32_t tiff_integer(const Tiff *t, TiffValues v, uint32_t i)
PROMISE(needs(TIFF_FILE(t) && TIFF_VALUES(t, v) && i < v.count) writes());
/* The nearest double, because the difference of two of them can be small. Only different fractions with
 * denominators of several millions can become the same. */
double tiff_real(const Tiff *t, TiffValues v, uint32_t i)
PROMISE(needs(TIFF_FILE(t) && TIFF_VALUES(t, v) && i < v.count) writes());

/* YCbCr: are the colors those of JPEG files? */
int tiff_usual_ycc(const Tiff *t)
PROMISE(needs(TIFF_FILE(t) && TIFF_VALUES(t, t->luma) && TIFF_VALUES(t, t->black_white)) writes());

/* How many samples of a pixel count */
static inline int
tiff_used(const Tiff *t)
{
	return t->channels + (t->alpha != TIFF_OPAQUE);
}

/* In promises: the samples of a pixel after joining planes */
#define TIFF_USED_STEP(t) ((t)->planar ? (t)->channels + ((t)->alpha != TIFF_OPAQUE) : (t)->samples)
/* The range of RGB codes or ink amounts in the directory. JPEG can already have converted YCbCr. */
#define TIFF_RGB_RANGE(t) ((t)->colors == TIFF_RGB && !(t)->jpeg_ycc && (t)->black_white.count >= 6)
#define TIFF_RANGED(t) (TIFF_RGB_RANGE(t) || ((t)->colors == TIFF_CMYK && (t)->black_white.count >= 2))
/* Samples with 16 bits until the color conversion, also from floating point. Two reference levels can be less than one
 * byte value apart, and a division by the opacity makes each error larger. */
#define TIFF_WIDE(t) ((t)->bits >= 16 && ((t)->colors == TIFF_LAB || (t)->colors == TIFF_CMYK || TIFF_RGB_RANGE(t) || \
	((t)->alpha == TIFF_ASSOCIATED && ((t)->colors == TIFF_GRAY || (t)->colors == TIFF_RGB))))
/* The samples of a pixel in a strip or tile */
static inline int
tiff_step(const Tiff *t)
{
	return t->planar ? 1 : t->samples;
}

/* Find out how long the rows of a strip or tile are. Returns 413 if they are too long. */
int tiff_measure(Tiff *t)
PROMISE(
	needs(object(t, sizeof(Tiff)) && t->part_w >= 1 && t->part_w <= 1 << 20 && t->w >= 1 && t->w <= MOST_SOURCE && TIFF_SAMPLES(t) && TIFF_UNITS(t))
	writes(t->line, t->row_bytes)
	gives(returned || TIFF_ROW(t))
);

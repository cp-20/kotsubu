/* The colors of TIFF files, from samples with eight bits to pixels with blue, green, red and alpha */
#pragma once
#include "tiff-tags.h"

enum { LAST_LEVEL = 1500 };

typedef struct TiffPixels TiffPixels;

struct TiffPixels {
	enum TiffColors colors;
	int inverted;
	enum TiffAlpha alpha;
	int step, wide;                /* the samples of a pixel; wide: L*a*b* with 16 bits */
	int across, down;              /* Y'CbCr: the pixels of a unit */
	uint32_t palette[256];         /* TIFF_GRAY: with the samples of colors only */
	int few_colors;                /* TIFF_PALETTE: up to 16 */
	uint8_t few[48];               /* the first 16 colors: blue, green, red */
	/* TIFF_YCC: what the samples add to the colors, those for green times 65536 */
	int brightness[256], red[256], blue[256], green_r[256], green_b[256];
	/* TIFF_LAB */
	float white_x, white_z;
	uint8_t curve[LAST_LEVEL + 1];
};

/* In promises */
#define PIXELS(p) (object(p, sizeof(TiffPixels)) && PIXELS_KIND(p) && PIXELS_UNITS(p))
#define PIXELS_KIND(p) ((p)->colors <= TIFF_LAB && (p)->alpha <= TIFF_STRAIGHT && (p)->step >= 1 && (p)->step <= 65535 && \
	(p)->step >= ((p)->colors == TIFF_GRAY || (p)->colors == TIFF_PALETTE ? 1 : (p)->colors == TIFF_CMYK ? 4 : 3) + ((p)->alpha != TIFF_OPAQUE) && \
	(!(p)->wide || (p)->colors == TIFF_LAB))
#define PIXELS_UNITS(p) (((p)->across == 1 && (p)->down == 1) || (((p)->across == 2 || (p)->across == 4) && \
	((p)->down == 1 || (p)->down == 2 || (p)->down == (p)->across)))
/* and a row of samples */
#define ROW(p, samples, out, count) (PIXELS(p) && count >= 1 && count <= 8192 && PRODUCT(count, (p)->step) <= TIFF_MOST_LINE && \
	object(samples, ((p)->wide ? 2 : 1) * (size_t) PRODUCT(count, (p)->step) + TIFF_SLACK) && object(out, 4 * (count + 16)))

/* Prepare the tables. Returns 415 if the numbers in the file don't describe colors. */
int tiff_pixels_start(TiffPixels *p, const Tiff *t)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && TIFF_FILE(t) && TIFF(t))
	writes(whole(p))
	gives(PIXELS_KIND(p) && PIXELS_UNITS(p) && p->across == t->across_y && p->down == t->down_y)
	gives(p->step == TIFF_USED_STEP(t) && p->wide == (t->colors == TIFF_LAB && t->bits == 16))
);
/* Convert so many pixels. This can write up to 16 pixels behind them. */
void tiff_pixels(const TiffPixels *p, const uint8_t *samples, uint8_t *out, int count)
PROMISE(needs(ROW(p, samples, out, count)) writes(whole(out)));
/* Convert row k of units with shared colors. */
void tiff_shared_pixels(const TiffPixels *p, const uint8_t *units, int k, uint8_t *out, int count)
PROMISE(
	needs(PIXELS(p) && p->across > 1 && k >= 0 && k < p->down && count >= 1 && count <= 8192)
	needs(object(units, TIFF_UNIT_BYTES(p->across, p->down, count)) && object(out, 4 * (count + 16)))
	writes(whole(out))
);

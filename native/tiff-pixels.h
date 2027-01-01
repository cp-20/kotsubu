/* The colors of TIFF files, from samples with eight bits to pixels with blue, green, red and alpha */
#pragma once
#include "tiff-tags.h"

enum { LAST_LEVEL = 1500 };

typedef struct TiffPixels TiffPixels;

struct TiffPixels {
	enum TiffColors colors;
	int inverted;
	int alpha;                     /* index of the opacity sample, or 0 if there is none */
	int step, wide;                /* the samples of a pixel; wide: with 16 bits */
	int across, down;              /* Y'CbCr: the pixels of a unit */
	union {
		uint32_t palette[256];     /* TIFF_GRAY: with the samples of colors only */
		struct { double black[4], scale[4]; } range; /* from samples to light in RGB and CMYK */
	};
	uint8_t palette_scale;         /* from a palette sample to 0..255 for opacity */
	uint8_t associated, ranged, lightness;
	uint8_t early;                 /* undo the opacity before the conversion to RGB with 8 bits, see tiff_pixels_start() */
	uint8_t few[48];               /* the first 16 colors: blue, green, red */
	union {
		uint16_t map[3][256];      /* TIFF_PALETTE: red, green and blue with all bits */
		/* TIFF_YCC: 65536 times what the samples add to the colors. The brightness has a half more, because
		 * colors are rounded down at the end. */
		struct { int brightness[256], red[256], blue[256], green_r[256], green_b[256]; };
	};
	/* TIFF_LAB */
	float white_x, white_z;
	uint8_t curve[LAST_LEVEL + 1];
};

/* In promises */
#define PIXELS(p) (object(p, sizeof(TiffPixels)) && PIXELS_KIND(p) && PIXELS_UNITS(p))
#define PIXELS_KIND(p) ((p)->colors <= TIFF_LAB && (p)->alpha >= 0 && (p)->alpha < (p)->step && (p)->step >= 1 && (p)->step <= 65535 && \
	(p)->step >= ((p)->colors == TIFF_GRAY || (p)->colors == TIFF_PALETTE ? 1 : (p)->colors == TIFF_CMYK ? 4 : 3) + ((p)->alpha != 0) && \
	(!(p)->early || ((p)->alpha != 0 && (p)->colors != TIFF_YCC && ((p)->wide || ((p)->colors != TIFF_GRAY && (p)->colors != TIFF_RGB)))) && \
	(!(p)->wide || (p)->colors == TIFF_LAB || (p)->colors == TIFF_CMYK || ((p)->colors == TIFF_RGB && (p)->ranged) || \
		((p)->early && ((p)->colors == TIFF_GRAY || (p)->colors == TIFF_RGB))))
#define PIXELS_UNITS(p) (SHARES((p)->across) && SHARES((p)->down))
/* and a row of samples */
#define ROW(p, samples, out, count) (PIXELS(p) && count >= 1 && count <= MOST_SOURCE && PRODUCT(count, (p)->step) <= TIFF_MOST_LINE && \
	object(samples, ((p)->wide ? 2 : 1) * (size_t) PRODUCT(count, (p)->step) + TIFF_SLACK) && object(out, 4 * (count + 16)))

/* Prepare the tables. Returns 415 if the numbers in the file don't describe colors. */
int tiff_pixels_start(TiffPixels *p, const Tiff *t)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && TIFF_FILE(t) && TIFF(t))
	writes(whole(p))
	gives(PIXELS_KIND(p) && PIXELS_UNITS(p) && p->across == t->across_y && p->down == t->down_y)
	gives(p->step == TIFF_USED_STEP(t) && p->wide == TIFF_WIDE(t))
);
/* Convert so many pixels. This can write up to 16 pixels behind them. */
void tiff_pixels(const TiffPixels *p, const uint8_t *samples, uint8_t *out, int count)
PROMISE(needs(ROW(p, samples, out, count)) writes(whole(out)));
/* Convert row k of units with shared colors. */
void tiff_shared_pixels(const TiffPixels *p, const uint8_t *units, int k, uint8_t *out, int count)
PROMISE(
	needs(PIXELS(p) && k >= 0 && k < p->down && count >= 1 && count <= MOST_SOURCE)
	needs(object(units, TIFF_UNIT_BYTES(p->across, p->down, count)) && object(out, 4 * (count + 16)))
	writes(whole(out))
);

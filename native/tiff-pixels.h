/* The colors of TIFF files, from samples with eight bits to pixels with blue, green, red and alpha */
#pragma once
#include "tiff-tags.h"

typedef struct TiffPixels TiffPixels;

struct TiffPixels {
	enum TiffColors colors;
	int inverted;
	enum TiffAlpha alpha;
	int step, wide;                /* the samples of a pixel; wide: L*a*b* with 16 bits */
	int across, down;              /* Y'CbCr: the pixels of a unit */
	uint32_t palette[256];         /* TIFF_GRAY: with the samples of colors only */
	int colors_count;              /* TIFF_PALETTE */
	uint8_t few[48];               /* the first 16 colors: blue, green, red */
	/* TIFF_YCC: what the samples add to the colors, those for green times 65536 */
	int brightness[256], red[256], blue[256], green_r[256], green_b[256];
	/* TIFF_LAB */
	float white_x, white_z;
	uint8_t curve[1501];
};

/* Prepare the tables. Returns 415 if the numbers in the file don't describe colors. */
int tiff_pixels_start(TiffPixels *p, const Tiff *t);
/* Convert so many pixels. This can write up to 16 pixels behind them. */
void tiff_pixels(const TiffPixels *p, const uint8_t *samples, uint8_t *out, int count);
/* Convert row k of units with shared colors. */
void tiff_shared_pixels(const TiffPixels *p, const uint8_t *units, int k, uint8_t *out, int count);

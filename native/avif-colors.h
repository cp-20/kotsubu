/* Turns rows of AV1 samples into pixels. In between, all samples are numbers
 * with 14 bits. */
#pragma once
#include <stdint.h>

typedef struct {
	/* For red, green and blue: what luma, both colors and nothing count */
	int16_t factors[3][4];
	int32_t start[3];
	/* What luma counts as alpha */
	int16_t alpha_factor;
	int32_t alpha_start;
	/* How many bits samples have */
	int bits;
	/* Three colors with 8 bits became numbers with 10 bits without a loss. */
	int exact;
} Colors;

/* What the numbers mean, see ITU-T H.273. Returns 0 if they can't become RGB. */
int colors_new(Colors *c, int bits, int primaries, int matrix, int full_range, int planes, int half_w);

/* These functions work on 8 pixels at a time, so they write up to 7 more than n.
 * They read up to SAMPLES_BEHIND bytes behind a row of samples. */
enum { SAMPLES_BEHIND = 32 };

/* Samples with one byte, or two if there are more than 8 bits */
void widen_samples(const uint8_t *row, int bits, int16_t *out, int n);
/* The color of each pixel, if there is one sample for two of them. `far` is the
 * row on the other side of these pixels. In front of and behind each row, there
 * is a copy of its last sample. */
void spread_samples(const uint8_t *near, const uint8_t *far, int bits, int16_t *out, int n);
#ifdef HEIC
/* The same for a color of 2 x 1 pixels in HEIC files. H.265 puts it where the left one of them is, and not between them (Figure 6-2). */
void spread_pairs(const uint8_t *row, int bits, int16_t *out, int n);
#endif

/* The averages of squares of samples, or of parts of a column: each has 1 << across samples in a row, and 1 << down rows.
 * There are at most 12 bits, and at most 4 of both. */
void average_samples(const uint8_t *row, int stride, int bits, int across, int down, int16_t *out, int n);

/* RGBA pixels */
void color_row(const Colors *c, const int16_t *y, const int16_t *u, const int16_t *v, uint8_t *out, int n);
void alpha_row(const Colors *c, const int16_t *y, uint8_t *out, int n);
/* The same for colors that are already multiplied by alpha, whose samples mean `d` */
void divided_row(const Colors *c, const int16_t *y, const int16_t *u, const int16_t *v, const Colors *d, const int16_t *alpha, uint8_t *out, int n);
void add_alpha(const uint8_t *alpha, uint8_t *out, int n);

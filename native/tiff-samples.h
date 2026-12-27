/* The samples of TIFF files as they are in decompressed rows, to samples with eight bits */
#pragma once
#include "tiff-tags.h"

/* The kind of prediction: 1 for none, 2 for differences, 3 for those of the bytes of floating point */
#define TIFF_PREDICTION(t) ((t)->compression == TIFF_LZW || (t)->compression == TIFF_DEFLATE || (t)->compression == TIFF_OLD_DEFLATE ? \
	(t)->predictor : 1)
static inline int
tiff_prediction(const Tiff *t)
{
	return TIFF_PREDICTION(t);
}

/* The room for a line, where the samples can also be with their full width */
#define TIFF_LINE_ROOM(t) (((t)->bits > 16 ? 8 : 4) * (size_t) (t)->line + (t)->row_bytes + TIFF_SLACK)
/* In promises: the rows of these pictures */
#define TIFF_LINES(t, raw, line) (object(raw, (t)->row_bytes + TIFF_SLACK) && object(line, TIFF_LINE_ROOM(t)))
#define TIFF_SHAPE(t) (object(t, sizeof(Tiff)) && TIFF_SIDES(t) && TIFF_SAMPLES(t) && TIFF_UNITS(t) && TIFF_ROW(t))

/* Undo the prediction of a row, and give the samples eight bits: from 0 to 255, or the number in
 * a palette. Those of TIFF_WIDE() get 16 bits. Returns where they are: in `raw` or in `line`. */
const uint8_t *tiff_samples(const Tiff *t, const uint8_t *raw, uint8_t *line)
PROMISE(
	needs(TIFF_SHAPE(t) && t->compression != TIFF_PIXAR && !TIFF_SHARED(t))
	needs(TIFF_LINES(t, raw, line))
	writes(whole(line))
	gives(t->bits == 8 && TIFF_PREDICTION(t) == 1 ? points(returned, raw) : points(returned, line))
);

/* For some kinds, libtiff has predictions which don't begin with each row of a strip or tile, but
 * after so many samples. All files are like this, because no other program writes them. `at` is
 * how many there were since then. The line has to be the same for all rows. */

/* Undo the prediction of a row of units with shared colors. */
void tiff_shared_samples(const Tiff *t, const uint8_t *raw, uint8_t *line, size_t *at)
PROMISE(
	needs(TIFF_SHAPE(t) && TIFF_SHARED(t))
	needs(TIFF_LINES(t, raw, line) && object(at, sizeof(*at)))
	writes(*at, whole(line))
);

/* PixarLog data has the differences of logarithms with 11 bits. */
void tiff_pixar_table(const Tiff *t, uint16_t table[2048])
PROMISE(needs(object(t, sizeof(Tiff)) && object(table, 4096)) writes(whole(table)));
void tiff_pixar_samples(const Tiff *t, const uint16_t table[2048], const uint8_t *raw, uint8_t *line, size_t *at)
PROMISE(
	needs(TIFF_SHAPE(t) && t->compression == TIFF_PIXAR && object(table, 4096))
	needs(TIFF_LINES(t, raw, line) && object(at, sizeof(*at)))
	writes(*at, whole(line))
);

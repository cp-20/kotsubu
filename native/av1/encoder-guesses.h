/* Predictions and inverse transforms for blocks of all shapes, with the functions of the decoder: then their pixels are the ones that decoders
 * get. Blocks have sides of 4 to 32, here as logarithms. */
#pragma once
#include <stdint.h>
#include "../simd.h"

/* What a prediction comes from. `known_above` and `known_left` are how many pixels there are on both sides, or 0. */
typedef struct {
	int mode;                    /* as in a file */
	int angle;                   /* for modes with a direction, and 0 for others */
	int known_above, known_left;
} Origin;

/* Predict the block at `at` from the pixels around it. */
void guess(uint8_t *at, int stride, int lw, int lh, const Origin *o);
/* The same for a color that follows the brightness, which has this many pixels for each one of it in both directions, as a logarithm. The
 * pixels of the block have the flat prediction already. */
void guess_from_luma(uint8_t *at, int stride, const uint8_t *luma, int lw, int lh, int halved, int factor);
/* Add the transform of these waves, which have 8 or 16 numbers in each column. `down` and `across` are the kinds of both directions: a cosine, a
 * sine or nothing. All waves from `columns` and `rows` on are 0, and these are 4, 8 or 16. */
enum { BY_COSINES, BY_SINES, UNCHANGED };
int add_waves(uint8_t *at, int stride, int lw, int lh, const vec *waves, int down, int across, int columns, int rows);

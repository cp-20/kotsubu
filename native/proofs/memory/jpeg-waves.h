/* Where the coefficients of a JPEG file belong, for the proofs of ../../jpeg-coefficients.h.
 *
 * A file has the 64 levels of a square in zigzag order. The table is figure A.6 of ITU-T T.81, and
 * ../Spec/JpegWaves.lean proves that it's the one of the definition. The compiler doesn't see it. */
#pragma once
#include <stdint.h>
#include "../../contracts.h"

/* Where each wave comes in the file. A wave is 8 * row + column. */
static const uint8_t jpeg_waves[64] = {
	0, 1, 5, 6, 14, 15, 27, 28,
	2, 4, 7, 13, 16, 26, 29, 42,
	3, 8, 12, 17, 25, 30, 41, 43,
	9, 11, 18, 24, 31, 40, 44, 53,
	10, 19, 23, 32, 39, 45, 52, 54,
	20, 22, 33, 38, 46, 51, 55, 60,
	21, 34, 37, 47, 50, 56, 59, 61,
	35, 36, 48, 49, 57, 58, 62, 63,
};
/* Any wave */
anything(any_wave);

/* Where a wave is in a block with size * size coefficients, in bytes. The columns follow each other there, not the
 * rows. A small block doesn't have the shorter waves. They get 0, like the first one. */
#define WAVE_AT(size, wave) ((wave) / 8 < (size) && (wave) % 8 < (size) ? 2 * ((size) * ((wave) % 8) + (wave) / 8) : 0)

/* Both for Lean */
static int
jpeg_says_level(int wave)
{
	return jpeg_waves[wave];
}

static int
jpeg_says_place(int size, int wave)
{
	return WAVE_AT(size, wave);
}

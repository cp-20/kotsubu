/* Fewer colors for a lossless WebP file in place of a lossy one */
#pragma once
#include <stdint.h>
#include "lines.h"

/* Give rare colors at edges the nearest color that the picture has anyway. So there are fewer of them, and the
 * lossless file is smaller. Colors of larger areas stay, and so does all alpha.
 * No square of 8 x 8 pixels becomes lighter or darker by more than a level, gets another tint, or changes more than a
 * lossy file of this quality may (native/proofs/Spec/Loss.lean): less where the picture ends within the square.
 * Colors move by up to 6 levels. `wide` is for quality "auto", whose lossy files change far more: then, it's up to 16 if at most 256 colors are
 * left, and up to 2 levels for the mean of a square.
 * Returns whether any pixel may be different: none if there are too many colors, as in photos, or
 * so many near ones that it would take more than a few steps for each pixel. */
int simplify_colors(uint32_t *pixels, int w, int h, int quality, int wide)
PROMISE(
	needs(quality >= 0 && quality <= 100 && w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	writes(whole(pixels), heap)
);

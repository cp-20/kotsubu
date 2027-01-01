/* Fewer colors for a lossless WebP file in place of a lossy one */
#pragma once
#include <stdint.h>
#include "codec.h"

enum { ALPHA_MOVED = 2 };

/* For a frame without losses: give rare colors at edges the nearest color that the picture has anyway. So there are fewer of them, and the
 * lossless file is smaller. Colors of larger areas stay. With `alpha`, that of pixels at edges may move by up to 8 levels, but never from or to 0 and 255.
 * In front of no color, a square of 8 x 8 pixels becomes lighter or darker by more than a level, gets another tint, or changes more than a
 * lossy file of this quality may (native/proofs/Spec/Loss.lean): less where the picture ends within the square.
 * Colors move by up to 6 levels. The lossy files of quality "auto" change far more: then, it's up to 16 if at most 256 colors are
 * left, and up to 2 levels for the mean of a square.
 * Returns whether any pixel may be different, and ALPHA_MOVED if its alpha may be: none if there are too many colors, as in photos, or
 * so many near ones that it would take more than a few steps for each pixel, or if fewer than `least` pixels would get another color.
 * Otherwise, the quality is settled then, and `copy` has the pixels from before, unless it is NULL. */
int simplify_colors(const Image *img, Settings *config, int alpha, uint32_t least, uint32_t *copy)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && !img->whole_colors && img->planes == NULL && object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(missing(copy) || object(copy, 4 * RESULT_PIXELS(img)))
	writes(config->quality, config->look, whole(img->frame), heap; copy != NULL: whole(copy))
	gives(config->quality >= 1 && config->quality <= 100)
	gives(returned != ALPHA_MOVED || alpha)
);

/* For a frame with losses: give rare alphas at edges the nearest one that the picture has anyway, within the same limits. `plane` has the alpha
 * of all pixels. Their colors stay, except for those of transparent pixels. Returns how many pixels have another
 * alpha: none at quality 100, or if it would be few. */
uint32_t simplify_alpha(Image *img, const Settings *config, uint8_t *plane)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && !img->whole_colors && img->planes == NULL && object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(object(plane, RESULT_PIXELS(img)))
	writes(whole(plane), whole(img->frame))
);

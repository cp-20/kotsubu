/* The quality with which a still JPEG picture looks as good as others: a guess before it is coded. See look.h. */
#pragma once
#include "look.h"

/* Below the first one, letters look worse than the points say. With one color for 2 x 2 pixels, more quality hardly helps thin colored lines, so above
 * MOST_SHARED_JPEG, a file has the color of each pixel if it may. If nothing was lost in the source, that pays above MOST_SHARED_EXACT already. Otherwise its colors
 * are blurred already, and its noise would make the file larger. */
enum { LEAST_JPEG = 60, MOST_SHARED_EXACT = 76, MOST_SHARED_JPEG = 82, MOST_JPEG = 88 };

/* A quality. `halved` says whether the file has one color for 2 x 2 pixels. If `most_shared` isn't 0, this changes that to the color of each pixel for
 * a picture that needs more quality than that. If the picture is too small for a guess, the quality is the `usual` one. */
int jpeg_quality(const Looks *l, int *halved, int most_shared, int usual)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && object(halved, sizeof(int)) && usual >= 1 && usual <= 100 && (!most_shared || (most_shared >= LEAST_JPEG && most_shared <= MOST_JPEG)))
	writes(*halved)
	gives(returned >= 1 && returned <= 100)
	gives(*halved == before(*halved) || (most_shared && !*halved))
);

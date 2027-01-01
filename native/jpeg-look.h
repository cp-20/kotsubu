/* The quality with which a still JPEG picture looks as good as others: a guess before it is coded. See look.h. */
#pragma once
#include "look.h"

/* Below the first one, letters look worse than the points say. With one color for 2 x 2 pixels, more quality hardly helps thin colored lines, so above the
 * second one, a file has the color of each pixel if it may. */
enum { LEAST_JPEG = 60, MOST_SHARED_JPEG = 76, MOST_JPEG = 88 };

/* A quality. `halved` says whether the file has one color for 2 x 2 pixels, which this can change to the color of each pixel if it `may_change`. If the
 * picture is too small for a guess, the quality is the `usual` one. */
int jpeg_quality(const Looks *l, int *halved, int may_change, int usual)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && object(halved, sizeof(int)) && usual >= 1 && usual <= 100)
	writes(*halved)
	gives(returned >= 1 && returned <= 100)
	gives(*halved == before(*halved) || (may_change && !*halved))
);

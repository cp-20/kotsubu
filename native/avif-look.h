/* The quality with which a still AVIF picture looks as good as others: a guess before it is coded. See look.h. */
#pragma once
#include "look.h"
#include "options.h"

/* Smooth areas of photos look worse below this than the points say. Drawings and screenshots don't: at Q45, four times as large, they look like at
 * Q55. A file with one color for 2 x 2 pixels ends where such a picture usually gets the color of each pixel. */
enum { LEAST_AVIF = 55, LEAST_DRAWN_AVIF = 45, MOST_AVIF = 80, MOST_HALVED_AVIF = 74 };

/* A quality. `halved` says whether the file has one color for 2 x 2 pixels. If the picture is too small for a guess, it's the `usual` one. If it is
 * the first frame of an animation (`animated`), that one is also the highest. */
int avif_quality(const Looks *l, int halved, int animated, enum Effort effort, int usual);

/* The quality with which an AVIF picture looks as good as others: a guess before it is coded. See look.h. */
#pragma once
#include "look.h"
#include "options.h"

/* Smooth areas of photos look worse below this than the points say. Drawings and screenshots don't: at Q45, four times as large, they look like at
 * Q55. A file with one color for 2 x 2 pixels ends where such a picture usually gets the color of each pixel. */
enum { LEAST_AVIF = 55, LEAST_DRAWN_AVIF = 45, MOST_AVIF = 80, MOST_HALVED_AVIF = 74, MOST_MOVING_AVIF = 73 };

/* A quality. `halved` says whether the file has one color for 2 x 2 pixels. If the picture is too small for a guess, it's the `usual` one.
 * `animated`: it is a frame of an animation. `searched`: a still picture with EFFORT_SMALL gets the search for the smallest file. */
int avif_quality(const Looks *l, int halved, int animated, enum Effort effort, int searched, int usual);

/* The quality with which a still AVIF picture looks as good as others: a guess before it is coded. See look.h. */
#pragma once
#include "look.h"

/* Smooth areas and text on flat ground look worse below this than the points say. */
enum { LEAST_AVIF = 55 };

/* A quality, at most `most`. `halved` says whether the file has one color for 2 x 2 pixels, and `animated` whether this is the first frame of
 * an animation. */
int avif_quality(const Looks *l, int halved, int animated, int most);

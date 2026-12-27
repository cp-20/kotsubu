/* Whether a still picture may take fewer bytes without losses than with them. Drawings and
 * screenshots often do, photos never. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"

typedef struct {
	float lossless, lossy;       /* bytes */
	int repeats;                 /* almost no pixel has a new color, or nearly all are parts of copies */
	int calm;                    /* fewer than one of 50 pixels have a new color */
	int transparent;             /* is any of the pixels that it looked at? */
	int hidden;                  /* Has a transparent one a color? Then the numbers aren't right. */
	int large;                   /* so a lossy file after a lossless one would take too long */
	int huge;                    /* so writing both files would, in any order, except for copies, which are rare */
	int area;                    /* pixels */
	int few;                     /* few colors: whole parts often repeat, which the guess doesn't see */
} Guess;

/* Guess the size of both files from some of the rows. `step` is that of Vp8Tuning. */
void guess_sizes(Guess *g, const uint32_t *pixels, int w, int h, int step)
PROMISE(
	needs(object(g, sizeof(Guess)) && w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && step >= 0 && step <= 127)
	needs(PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	writes(*g)
);
/* Whether to begin with the lossless file, and whether one with this size is enough. Otherwise
 * the lossy one can be smaller. */
int lossless_first(const Guess *g)
PROMISE(needs(object(g, sizeof(Guess))) writes());
int lossless_enough(const Guess *g, size_t lossless)
PROMISE(needs(object(g, sizeof(Guess))) writes());
/* Whether to try it after a lossy file of this size */
int lossless_pays(const Guess *g, size_t lossy)
PROMISE(needs(object(g, sizeof(Guess))) writes());

/* If there are both, the lossless file is chosen if it is at most 1.05 times as large as the lossy one. */
static inline int
lossless_wins(size_t lossless, size_t lossy)
{
	return lossless <= lossy + lossy / 20;
}

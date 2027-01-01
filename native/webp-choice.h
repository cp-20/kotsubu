/* Whether a still picture may take fewer bytes without losses than with them. Drawings and
 * screenshots often do, photos never. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"
#include "rect.h"
#include "took.h"
#include "unseen.h"

typedef struct {
	float lossless, lossy;       /* bytes, the lossy ones without alpha */
	float alpha;                 /* what new values of alpha take in the lossless file */
	int repeats;                 /* almost no pixel has a new color, or nearly all are parts of copies */
	int smooth;                  /* mostly small steps, as in gradients, also with a card or some text on them */
	int even;                    /* a gradient along the rows and columns, or slanted by 45 degrees, which takes almost nothing */
	int calm;                    /* fewer than one of 50 pixels have a new color */
	int transparent;             /* is any of the pixels that it looked at? */
	int hidden;                  /* Has a transparent one a color? Then the numbers aren't right. */
	int large;                   /* so a second file takes long */
	int huge;                    /* so a lossless file after a lossy one would take too long, except for copies, which are rare */
	int area;                    /* pixels */
	int few;                     /* few colors: whole parts often repeat, which the guess doesn't see */
	int simpler;                 /* The lossless file that there is has fewer colors already. */
	uint32_t saved;              /* Bytes that moving alpha saved, about. The size of the lossy file for the rules has them, but it takes no time to write them. */
} Guess;

/* Guess the size of both files from some of the rows. `step` is that of Vp8Tuning. */
void guess_sizes(Guess *g, const uint32_t *pixels, int w, int h, int step)
PROMISE(
	needs(object(g, sizeof(Guess)) && w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && step >= 0 && step <= 127)
	needs(PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	writes(*g)
);
/* Guess from a few macroblocks, at most so many, how many bytes this part of a frame needs with losses, without its alpha.
 * Nobody sees those with all bits in `hidden`, if there is one. */
size_t guess_seen(const uint32_t *frame, int w, int h, Rect r, const Unseen *hidden, int step, int most)
PROMISE(
	needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(frame, 4 * PRODUCT(h, w)))
	needs(IN_CANVAS(r, w, h) && r.w >= 1 && r.h >= 1 && step >= 0 && step <= 127 && most >= 1 && most <= 256)
	needs(missing(hidden) || object(hidden, sizeof(Unseen) * (((r.w + 15) >> 4) * ((r.h + 15) >> 4))))
	writes()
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
/* Whether to try a lossless file with fewer colors after a lossy file of this size. `exact` is the size of the one with all
 * colors, or 0 if there is none. */
int fewer_colors_pay(const Guess *g, size_t lossy, size_t exact)
PROMISE(needs(object(g, sizeof(Guess))) writes());
/* Whether a still picture gets fewer colors and then another guess, which takes less time than a file. `lossy` and `exact` are the
 * sizes of the files that there are, or 0. Before any file, the one with fewer colors can be the only one. After a lossy file, it is made
 * instead of an exact one if that would pay. If there is too little time, the exact one comes first. */
int may_simplify(const Guess *g, Took took, size_t lossy, size_t exact)
PROMISE(needs(object(g, sizeof(Guess))) writes());
/* Before any file, so many pixels have to get another color. */
uint32_t simplifies_from(const Guess *g)
PROMISE(needs(object(g, sizeof(Guess))) writes());
/* With this guess for fewer colors: whether that file is worth its time next to these, or in place of the exact one */
int simpler_is_smaller(const Guess *g, const Guess *simpler, size_t lossy, size_t exact)
PROMISE(needs(object(g, sizeof(Guess)) && object(simpler, sizeof(Guess))) writes());
/* The first file has these fewer colors. It has to be smaller than others to be enough: it isn't exact, and with quality "auto", a lossy
 * file can have a lower quality than the first guess was for. */
void take_simpler(Guess *g, const Guess *simpler)
PROMISE(needs(object(g, sizeof(Guess)) && object(simpler, sizeof(Guess))) writes(g->simpler, g->lossy));

/* The same next to an AVIF file: whether to begin with the lossless file, and whether one with this size is enough, so that nobody makes
 * the AVIF file. A lossless file is chosen up to DEARER times the bytes, because it looks better. If the AVIF file is `late`, and only
 * that, there is one less often. */
#define DEARER 1.2f
int lossless_before_avif(const Guess *g, int late);
int lossless_beats_avif(const Guess *g, size_t lossless, int late);
/* Whether such a file is short enough if there is no more time for an AVIF file after it */
int lossless_will_do(const Guess *g, size_t lossless);
/* From so many bytes of the AVIF file on, a lossless file may pay, or one with fewer colors. 0 if it can't. `exact` is as above. */
uint32_t avif_pays_until(const Guess *g, size_t exact);
/* With more time than usual, an AVIF file always comes first: whether to make a lossless file as well if it may have at most so many bytes, and then one with
 * fewer colors. `exact` is as above. */
int lossless_may_fit(const Guess *g, size_t most);
int fewer_colors_may_fit(const Guess *g, size_t most, size_t exact);
/* Like fewer_colors_pay(), after an AVIF file of this size */
int fewer_colors_beat_avif(const Guess *g, size_t avif, size_t exact);

/* If there are both, the smaller one is chosen, and the lossless one if they are the same. If the lossy one is only smaller because the alpha of so
 * many pixels has `moved`, it has to be so by a sixteenth: a lossless one looks much better. Each of them saves at least about a quarter of a byte. */
static inline int
lossless_wins(size_t lossless, size_t lossy, uint32_t moved)
{
	const size_t most = lossy / 16, saved = moved / 4;
	return lossless <= lossy + (saved < most ? saved : most);
}

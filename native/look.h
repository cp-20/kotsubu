/* The quality with which a picture looks as good as others: see "auto" in docs/api.md. */
#pragma once
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <wasm_simd128.h>
#include "contracts.h"
#include "lines.h"

/* How good a result should look, in points of SSIMULACRA2. src/engine/options.mjs has the qualities that nearly always reach it. */
#ifndef LOOK_TARGET
#define LOOK_TARGET 75
#endif
/* No quality is lower, because text on flat ground looks worse there than the points say. Some pictures would need more than the highest one,
 * but their files would grow fast. */
enum { LEAST_WEBP = 50, USUAL_WEBP = 80, MOST_WEBP = 88 };
/* So many points more than LOOK_TARGET have to be the goal for a frame of a WebP animation. Later frames look worse than it, because parts of them
 * are left from earlier ones. With this number, 238 public animations had about as many bad frames as with Q80. */
enum { MORE_FOR_FRAMES = 4 };

/* With more than this, pictures don't get fewer bytes. */
#define MOST_DENSE 3
enum { LESS_IF_DENSE = 30 };
/* No picture gets a lower quality than these for a dense screen. Below the first ones, skin loses its structure, and below the others, there are shadows around letters. People see
 * both, but the points don't say so. */
enum { LEAST_DENSE_WEBP = 16, LEAST_TEXT_WEBP = 27, LEAST_DENSE_AVIF = 25, LEAST_TEXT_AVIF = 40, LEAST_DENSE_JPEG = 20, LEAST_TEXT_JPEG = 40 };
#define IS_DENSE(l) ((l)->dense > 1)
/* Pixels, or planes with complete macroblocks: brightness, then both colors. Those for WebP files have the colors with half the size and
 * fewer levels, those of JPEG files have all levels. */
enum LookInput { LOOK_BGRA, LOOK_RGBA, LOOK_WEBP_PLANES, LOOK_HALVED, LOOK_WHOLE };
typedef struct {
	const uint8_t *data;
	enum LookInput input;
	int width, height;
	int compressed;              /* it comes from a JPEG file, which has errors already */
	/* Where both colors of LOOK_WEBP_PLANES begin, if that isn't right behind complete macroblocks. `data` then only needs what is in the picture. */
	const uint8_t *colors[2];
	/* So many pixels are next to each other in the width of one that somebody can see, from 1 to MOST_DENSE: see seen_together(). 0 is 1, too. */
	float dense;
} Looks;

/* All sides are at least 1 and at most 8192. */
#define LOOKS_BLOCKS(l) ((size_t) (((l)->width + 15) & ~15) * (((l)->height + 15) & ~15))
#define LOOKS_APART(l) (((l)->width + 15) & ~15)
#define LOOKS_FIT(l) ((l)->width >= 1 && (l)->width <= 8192 && (l)->height >= 1 && (l)->height <= 8192 && ((l)->colors[0] ? \
	(l)->input == LOOK_WEBP_PLANES && object((l)->data, PRODUCT((l)->height - 1, LOOKS_APART(l)) + (l)->width) && \
	object((l)->colors[0], PRODUCT(((l)->height - 1) >> 1, LOOKS_APART(l) / 2) + (((l)->width + 1) >> 1)) && \
	object((l)->colors[1], PRODUCT(((l)->height - 1) >> 1, LOOKS_APART(l) / 2) + (((l)->width + 1) >> 1)) : \
	object((l)->data, (l)->input <= LOOK_RGBA ? 4 * PRODUCT((l)->width, (l)->height) : (l)->input == LOOK_WHOLE ? 3 * LOOKS_BLOCKS(l) : LOOKS_BLOCKS(l) / 2 * 3)))

/* What a picture says about its points. The first LOOK_FACTS numbers don't depend on the quality. */
enum { LOOK_FACTS = 8, LOOK_STEPS = 4 };
typedef struct {
	int known;                   /* 0 if the picture is too small for a guess */
	float facts[LOOK_FACTS];     /* flat, busy, fine and dark blocks, how rough both colors are, whether it was compressed, and the size */
	/* What steps would lose of brightness and colors, on average */
	float waves[LOOK_STEPS], means[LOOK_STEPS], colors[LOOK_STEPS];
	/* The same with an average of fourth powers, and the fourth root of that. So a few bad macroblocks count, also on much empty ground. */
	float strong_waves[LOOK_STEPS], strong_means[LOOK_STEPS];
} Look;

/* Look at some macroblocks. The time hardly depends on the size. */
void find_look(Look *to, const Looks *l)
PROMISE(
	needs(object(to, sizeof(Look)) && object(l, sizeof(Looks)) && LOOKS_FIT(l))
	writes(*to)
);

/* The weights of a sum that gives the points: of the facts, of what is lost, of (Q - 72) / 20 and its square, and of that times how busy the
 * picture is. The last one is for the loss of means, times how busy the picture is: such a loss shows more next to details. */
typedef struct {
	float first, facts[LOOK_FACTS], waves, means, quality, square, busy, colors, strong_waves, strong_means, busy_means;
} LookWeights;
/* The points of a file with this quality, probably. `step` is that of its waves if their squares have the same sum as those of the pixels. */
float look_points(const Look *l, const LookWeights *w, int quality, float step)
PROMISE(needs(object(l, sizeof(Look)) && object(w, sizeof(LookWeights)) && quality >= 1 && quality <= 100) writes());
/* The points that somebody sees at a dense screen: those of the picture after `dense` x `dense` pixels have become one. Errors become smaller by that much. The facts are still those
 * of the picture as it is, because the weights know the rest: facts of a smaller picture only made the guess better by 0.2 points. The weights are for 1, q = (Q - 35) / 20, q², the logarithm s of the step, s², s times how busy the picture is, how much denser than 2 the
 * screen is, that times s and times how busy the picture is; then those of the facts; then of what is lost, in the order of Look, and of pairs of facts. */
enum { DENSE_WEIGHTS = 27 };
float dense_points(const Look *l, const float w[DENSE_WEIGHTS], float dense, int quality, float step)
PROMISE(needs(object(l, sizeof(Look)) && object(w, DENSE_WEIGHTS * sizeof(float)) && quality >= 1 && quality <= 100) writes());
/* How many pixels of a dense screen look like one of a usual screen, if so many of them are in the width of a CSS pixel. This is less, because people hold such screens closer: a phone with 3
 * has about 95 pixels for each degree of what somebody sees, and a desktop screen has 40. */
static inline float
seen_together(float dense)
{
	return dense > 1 ? powf(dense, 0.8f) : 1;
}
/* The lowest quality for a dense screen: `least` for photos, and up to `text` for pictures with much flat ground, where most screenshots and drawings have it */
static inline int
least_dense(const Look *l, int least, int text)
PROMISE(
	needs(object(l, sizeof(Look)) && least >= 1 && least <= text && text <= 50)
	writes()
	gives(returned >= least && returned <= text)
)
{
	const float share = (l->facts[0] - 0.5f) * 5;
	return share > 0 ? share < 1 ? least + (int) ((text - least) * share) : text : least;
}
/* What is enough for nearly all pictures on a screen that is so dense, if `usual` is that for others */
static inline int
usual_quality(int usual, float dense)
PROMISE(
	needs(usual >= 1 && usual <= 100)
	writes()
	gives(returned >= 1 && returned <= usual)
)
{
	const int less = dense <= 1 ? 0 : dense < 2 ? (int) (LESS_IF_DENSE * (dense - 1)) : LESS_IF_DENSE;
	return usual > less ? usual - less : 1;
}
/* A quality for a lossy WebP file, from LEAST_WEBP to MOST_WEBP. A picture that is too small for a guess gets the `usual` one. If it is `moving`,
 * this is a frame of an animation. */
int webp_quality(const Looks *l, int usual, int moving)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && usual >= 1 && usual <= 100)
	writes()
	gives(returned >= 1 && returned <= 100)
);

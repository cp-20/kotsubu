/* The quality with which a picture looks as good as others: see "auto" in docs/api.md. */
#pragma once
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
/* A quality for a lossy WebP file, from LEAST_WEBP to MOST_WEBP. A picture that is too small for a guess gets the `usual` one. If it is `moving`,
 * this is a frame of an animation. */
int webp_quality(const Looks *l, int usual, int moving)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && usual >= 1 && usual <= 100)
	writes()
	gives(returned >= 1 && returned <= 100)
);

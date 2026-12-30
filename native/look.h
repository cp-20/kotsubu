/* The quality with which a still picture looks as good as others: see "auto" in docs/api.md. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <wasm_simd128.h>
#include "contracts.h"

/* How good a result should look, in points of SSIMULACRA2. src/engine/options.mjs has the qualities that nearly always reach it. */
#ifndef LOOK_TARGET
#define LOOK_TARGET 75
#endif
/* No quality is lower, because text on flat ground looks worse there than the points say. */
enum { LEAST_WEBP = 50 };

/* Pixels, or planes with complete macroblocks: brightness, then both colors. Those for WebP files have the colors with half the size and
 * fewer levels, those of JPEG files have all levels. */
enum LookInput { LOOK_BGRA, LOOK_RGBA, LOOK_WEBP_PLANES, LOOK_HALVED, LOOK_WHOLE };
typedef struct {
	const uint8_t *data;
	enum LookInput input;
	int width, height;
	int compressed;              /* it comes from a JPEG file, which has errors already */
} Looks;

/* All sides are at least 1 and at most 8192. */
#define LOOKS_BLOCKS(l) ((size_t) (((l)->width + 15) & ~15) * (((l)->height + 15) & ~15))
#define LOOKS_FIT(l) ((l)->width >= 1 && (l)->width <= 8192 && (l)->height >= 1 && (l)->height <= 8192 && \
	object((l)->data, (l)->input <= LOOK_RGBA ? 4 * (size_t) (l)->width * (l)->height : (l)->input == LOOK_WHOLE ? 3 * LOOKS_BLOCKS(l) : LOOKS_BLOCKS(l) / 2 * 3))

/* What a picture says about its points. The first LOOK_FACTS numbers don't depend on the quality. */
enum { LOOK_FACTS = 8, LOOK_STEPS = 4 };
typedef struct {
	int known;                   /* 0 if the picture is too small for a guess */
	float facts[LOOK_FACTS];     /* flat, busy, fine and dark blocks, how rough both colors are, whether it was compressed, and the size */
	float waves[LOOK_STEPS], means[LOOK_STEPS];     /* what steps would lose */
} Look;

/* Look at some macroblocks. The time hardly depends on the size. */
void find_look(Look *to, const Looks *l)
PROMISE(
	needs(object(to, sizeof(Look)) && object(l, sizeof(Looks)) && LOOKS_FIT(l))
	writes(*to)
);

/* The weights of a sum that gives the points: of the facts, of what is lost, of (Q - 72) / 20 and its square, and of that times how busy the
 * picture is */
typedef struct {
	float first, facts[LOOK_FACTS], waves, means, quality, square, busy;
} LookWeights;
/* The points of a file with this quality, probably. `step` is that of its waves if their squares have the same sum as those of the pixels. */
float look_points(const Look *l, const LookWeights *w, int quality, float step)
PROMISE(needs(object(l, sizeof(Look)) && object(w, sizeof(LookWeights)) && quality >= 1 && quality <= 100) writes());
/* A quality for a lossy WebP file, at most `most` */
int webp_quality(const Looks *l, int most)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && most >= 1 && most <= 100)
	writes()
	gives(returned >= 1 && returned <= most)
);

/* The quality with which a still picture looks as good as others: see "auto" in docs/api.md. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* How good a result should look, in points of SSIMULACRA2. src/engine/options.mjs has the qualities that nearly always reach it. */
#ifndef LOOK_TARGET
#define LOOK_TARGET 75
#endif
/* No quality is lower, because text on flat ground looks worse there than the points say. */
enum { LEAST_QUALITY = 50 };

/* The pixels of a picture (BGRA), or else its planes for a WebP file: brightness in complete macroblocks, then both colors with half the
 * stride and half as many rows */
typedef struct {
	const uint32_t *pixels;
	const uint8_t *planes;
	int width, height;
	int compressed;              /* it comes from a JPEG file, which has errors already */
} Looks;

#define LOOKS_FIT(l) ((l)->width >= 1 && (l)->width <= 8192 && (l)->height >= 1 && (l)->height <= 8192 && ((l)->pixels \
	? object((l)->pixels, 4 * (size_t) (l)->width * (l)->height) \
	: object((l)->planes, (size_t) (((l)->width + 15) & ~15) * (((l)->height + 15) & ~15) / 2 * 3)))

/* A quality for a lossy WebP file, at most `most`. The time hardly depends on the size. */
int webp_quality(const Looks *l, int most)
PROMISE(
	needs(object(l, sizeof(Looks)) && LOOKS_FIT(l) && most >= 1 && most <= 100)
	writes()
	gives(returned >= 1 && returned <= most)
);

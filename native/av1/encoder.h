/* AV1 for AVIF files: every pixel is predicted from its neighbours, or from the last picture in an animation, where a part
 * can have moved. Section 5 of https://aomediacodec.github.io/av1-spec/ */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../output.h"

typedef struct Av1 Av1;

enum { AV1_SIDE = 8192 };

typedef struct {
	int width, height;           /* up to AV1_SIDE */
	int quality;                 /* 1 to 100, which is without loss */
	int halved;                  /* one color for 2 x 2 pixels, unless it is without loss */
	int alpha;                   /* the transparency of the pixels instead of their colors */
	int fast;                    /* without slanted predictions, which take time and save bytes */
	int animated;                /* More than one picture follows. */
} Av1Settings;

/* The parts of an AV1 header that a container repeats */
typedef struct {
	uint8_t configuration[4];    /* section 2.3.3 of https://aomediacodec.github.io/av1-isobmff/ */
	uint8_t matrix;              /* from colors to planes, by its number in the standard H.273 */
} Av1Format;

/* RGBA pixels, or planes if that is NULL: the brightness, then both colors as the file has them. All rows are complete up to
 * a multiple of 16 pixels, and there are as many of them. The stride is that of the brightness. */
typedef struct {
	const uint8_t *rgba;
	const uint8_t *planes[3];
	int stride;
	/* For all pictures of an animation but the first one: the pixels of the one before. They are never planes. */
	const uint8_t *before;
} Av1Picture;

Av1 *av1_new(const Av1Settings *settings);
void av1_free(Av1 *a);
Av1Format av1_format(const Av1Settings *settings);
/* Code the next picture, and append it to an output. Returns 0 if memory
 * runs out. */
int av1_picture(Av1 *a, const Av1Picture *p, Output *out);

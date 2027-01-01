/* AV1 for AVIF files: every pixel is predicted from its neighbours, or from the last picture in an animation, where a part
 * can have moved. Section 5 of https://aomediacodec.github.io/av1-spec/ */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../options.h"
#include "../output.h"

typedef struct Av1 Av1;

enum { AV1_SIDE = 8192 };

typedef struct {
	int width, height;           /* up to AV1_SIDE */
	int quality;                 /* 1 to 100, which is without loss */
	int halved;                  /* one color for 2 x 2 pixels, unless it is without loss */
	int alpha;                   /* the transparency of the pixels instead of their colors */
	enum Effort effort;
	int searched;                /* for a still picture with EFFORT_SMALL: blocks of all shapes, see encoder-search.h */
	int animated;                /* More than one picture follows. */
	uint8_t primaries, transfer; /* Numbers of ITU-T H.273 for what the colors mean, or 0 for sRGB */
} Av1Settings;

/* The parts of an AV1 header that a container repeats */
typedef struct {
	uint8_t configuration[4];    /* section 2.3.3 of https://aomediacodec.github.io/av1-isobmff/ */
	/* What the colors mean, and how they become planes: numbers of ITU-T H.273 */
	uint8_t primaries, transfer, matrix;
} Av1Format;

/* RGBA pixels, or planes if that is NULL: the brightness, then both colors as the file has them. All rows are complete up to
 * a multiple of 16 pixels, and there are as many of them. The stride is that of the brightness. */
typedef struct {
	const uint8_t *rgba;
	const uint8_t *planes[3];
	int stride;
	/* For all pictures of an animation but the first one: the pixels of the one before. They are never planes. */
	const uint8_t *before;
	/* Only rows from `top` to before `bottom` can differ from those. */
	int top, bottom;
} Av1Picture;

Av1 *av1_new(const Av1Settings *settings);
void av1_free(Av1 *a);
Av1Format av1_format(const Av1Settings *settings);
/* The usual step of a still picture, for waves whose squares have the same sum as those of the pixels */
float av1_step(int quality, int halved, int drawn);
/* From the next picture on, an animation has another quality from 1 to 99. */
void av1_set_quality(Av1 *a, int quality);
/* Whether a still picture gets the settings for screenshots, logos and charts, and so other steps. Of planes, this only needs the first one. */
int av1_is_drawn(const Av1Picture *p, int width, int height, int alpha);
/* Code the next picture, and append it to an output. Returns 0 if memory
 * runs out. */
int av1_picture(Av1 *a, const Av1Picture *p, Output *out);

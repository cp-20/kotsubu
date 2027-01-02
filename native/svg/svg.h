/* Turn an SVG file into a picture, and into a file with only harmless
 * content. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../contracts.h"
#include "../lines.h"

typedef struct {
	int width, height;          /* fitted size, or 0 if it is unavailable */
	uint32_t *pixels;           /* BGRA with straight alpha */
	char *vector;               /* the cleaned file */
	size_t length;
	int safe;                   /* It is the same as the file, or the file is harmless. */
	int html;                   /* There is no picture and no cleaned file, because both would lose visible text in HTML. */
	int original_width, original_height;
	int status;                 /* why there are no pixels, or no size */
	uint64_t work;              /* how much of MOST_WORK it took, */
	uint64_t rows;              /* and the rows of all shapes together */
} Drawing;

/* What is needed besides the size */
enum { DRAW_PIXELS = 1, DRAW_VECTOR = 2 };

/* In promises: the pixels of a drawing, if there are some */
#define DRAWN(g) ((g)->pixels == NULL || ((g)->width >= 1 && (g)->width <= 8192 && (g)->height >= 1 && (g)->height <= 8192 && \
	PRODUCT((g)->width, (g)->height) >= 1 && PRODUCT((g)->width, (g)->height) <= 1 << 26 && object((g)->pixels, 4 * PRODUCT((g)->width, (g)->height))))
/* svg.c alone sees the tables that all drawings share. */
#ifndef DRAWING_VARIABLES
#define DRAWING_VARIABLES
#endif

/* Draw a file into a box. 0 stands for any width or height. Takes over `text`,
 * which malloc() has returned for exactly `length` bytes. convertSvg() in
 * src/engine/core.mjs does that. Returns an HTTP status if there is no result
 * at all, or 0. Call close_drawing() in any case. */
int open_drawing(Drawing *g, char *text, size_t length, int x, int y, int needed)
PROMISE(
	needs(object(g, sizeof(Drawing)) && object(text, length))
	writes(*g, heap DRAWING_VARIABLES)
	frees(text)
	gives(DRAWN(g))
	gives(ANY_BLOCK(g->vector))
);
void close_drawing(Drawing *g)
PROMISE(
	needs(object(g, sizeof(Drawing)) && ANY_BLOCK(g->pixels) && ANY_BLOCK(g->vector))
	writes(*g, heap)
	frees(g->pixels, g->vector)
);

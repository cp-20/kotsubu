/* Turn an SVG file into a picture, and into a file with only harmless
 * content. */
#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct {
	int width, height;          /* of the pixels, or 0 if there are none */
	uint32_t *pixels;           /* BGRA with straight alpha */
	char *vector;               /* the cleaned file */
	size_t length;
	int safe;                   /* It is the same as the file. */
	int original_width, original_height;
	int status;                 /* why there are no pixels, or no size */
	uint64_t work;              /* how much of MOST_WORK it took */
} Drawing;

/* What is needed besides the size */
enum { DRAW_PIXELS = 1, DRAW_VECTOR = 2 };

/* Draw a file into a box. 0 stands for any width or height. Takes over `text`,
 * which malloc() has returned for exactly `length` bytes. convertSvg() in
 * src/engine/core.mjs does that. Returns an HTTP status if there is no result
 * at all, or 0. Call close_drawing() in any case. */
int open_drawing(Drawing *g, char *text, size_t length, int x, int y, int needed);
void close_drawing(Drawing *g);

/* Turn an SVG file into a picture, and into a file with only harmless
 * content. */
#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct {
	int width, height;          /* of the pixels, or 0 if there are none */
	uint32_t *pixels;           /* RGBA with straight alpha */
	char *vector;               /* the cleaned file */
	size_t length;
	int safe;                   /* It is the same as the file. */
	int original_width, original_height;
	int status;                 /* why there are no pixels */
} Drawing;

/* What is needed: the pixels, only the cleaned file, or only the size */
enum { DRAW_PIXELS, DRAW_VECTOR, DRAW_SIZE };

/* Draw a file into a box. 0 stands for any width or height. Takes over `text`,
 * which malloc() has returned. Returns an HTTP status if there is no result at
 * all, or 0. Call close_drawing() in any case. */
int open_drawing(Drawing *g, char *text, size_t length, int x, int y, int mode);
void close_drawing(Drawing *g);

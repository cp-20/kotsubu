/* Reduces pictures. Their rows can arrive in any number at a time. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "rect.h"

enum Kernel {
	KERNEL_LANCZOS,
	/* The average of the area below a new pixel. Positive weights do not
	 * create rings of extra colors around line art. If there are more rows
	 * for each new one than areas_fit() in areas.h allows, this is the same
	 * as KERNEL_LANCZOS. */
	KERNEL_AREA,
	/* The same, but a reduction of more than two takes only two samples in
	 * each direction. This limits the number of new colors at edges. */
	KERNEL_GRID,
};

typedef struct Filter Filter;

/* For a picture of w x h BGRA pixels. They must be opaque unless alpha is
 * set. The EXIF orientation applies to the result, so orientations of five
 * and more exchange its sides. The last column and row can be incomplete:
 * the padding is what they lack, in eighths of a pixel. Returns NULL if
 * resizable() in geometry.h is false, or if memory runs out. */
Filter *resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha,
	int pad_x, int pad_y, enum Kernel kernel);
void resize_free(Filter *f);

/* Add the next rows, which are stride bytes apart. This finishes the rows of
 * out that depend on nothing below. */
void resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out);
/* Reduce a whole picture. The filter can be used again. */
void resize_frame(Filter *f, const uint8_t *pixels, uint8_t *out);
/* The same for a picture that this replaces. Returns the smallest rectangle
 * with all differences. It is empty if there are none. */
Rect resize_update(Filter *f, const uint8_t *pixels, uint8_t *picture);

/* Makes pixels of the planes of a lossy WebP picture. */
#pragma once
#include <stdint.h>
#include "decoder.h"

/* Rows of pixels that can be finished with these planes of a picture with h rows:
 * the last one needs the next colors, too. */
static inline int
vp8_ready(const Vp8Rows *rows, int h)
{
	return rows->end < h ? rows->end - 1 : h;
}

/* How many rows before the new ones that takes */
enum { VP8_PIXELS_KEEP = 2 };

/* Write the BGRA pixels of the rows from y on, which are stride bytes apart. The
 * picture has w × h of them. Colors change smoothly between their samples. alpha
 * is NULL for 255, or has w values for each row. */
void vp8_pixels(const Vp8Rows *rows, int w, int h, int y, int count, const uint8_t *alpha, uint8_t *out, int stride);

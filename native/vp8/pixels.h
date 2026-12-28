/* Makes pixels of the planes of a lossy WebP picture. */
#pragma once
#include <stdint.h>
#include "decoder.h"

#define READY_ROWS(rows, h) ((rows)->end < (h) ? (rows)->end - 1 : (h))

/* Rows of pixels that can be finished with these planes of a picture with h rows:
 * the last one needs the next colors, too. */
static inline int
vp8_ready(const Vp8Rows *rows, int h)
PROMISE(needs(object(rows, sizeof(*rows)) && rows->end >= 0) writes() gives(returned == READY_ROWS(rows, h)))
{
	return rows->end < h ? rows->end - 1 : h;
}

/* How many rows before the new ones that takes */
enum { VP8_PIXELS_KEEP = 2 };

/* Write the BGRA pixels of the rows from y on, which are stride bytes apart. The
 * picture has w × h of them. Colors change smoothly between their samples. alpha
 * is NULL for 255, or has w values for each row. */
void vp8_pixels(const Vp8Rows *rows, int w, int h, int y, int count, const uint8_t *alpha, uint8_t *out, int stride)
PROMISE(
	needs(object(rows, sizeof(*rows)) && VP8_ROWS(rows) && w >= 1 && w <= 1 << 14 && w <= rows->stride - 64 && h >= 1 && h <= 1 << 14 && rows->end <= h)
	needs(count >= 1 && count <= 32 && y >= 0 && y <= READY_ROWS(rows, h) - count && (rows->first == 0 || y >= rows->first + VP8_PIXELS_KEEP))
	needs(alpha == NULL || object(alpha, PRODUCT(count, w)))
	needs(stride == 4 * w && object(out, PRODUCT(count, stride)))
	writes(bytes(out, PRODUCT(count, stride)))
);

/* Write w × h opaque BGRA pixels, from three planes with a sample for each pixel. These are `size`
 * bytes apart, and their rows are complete blocks of 16. */
void vp8_colored_pixels(const uint8_t *planes, uint32_t size, int plane_stride, int w, int h, uint8_t *out)
PROMISE(
	needs(w >= 1 && w <= 1 << 14 && h >= 1 && h <= 1 << 14 && plane_stride >= ((w + 15) & ~15) && plane_stride <= 1 << 14)
	needs(size >= PRODUCT(h, plane_stride) && size <= 1 << 28 && object(planes, 3 * size) && object(out, PRODUCT(h, 4 * w)))
	writes(bytes(out, PRODUCT(h, 4 * w)))
);

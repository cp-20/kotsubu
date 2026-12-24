/* Reduces the canvases of an animation, and finds what changed. */
#pragma once
#include <stdint.h>
#include "rect.h"

typedef struct Shrink Shrink;

/* For canvases with only opaque pixels and zeros, and 16 more bytes behind
 * them. Each new pixel is the average of the area below it. With grid, a
 * reduction of more than two uses only two samples in each direction. This
 * limits the number of new colors in line art. The same happens if there are
 * more rows for each new one than areas_fit() in areas.h allows. No side can
 * grow. Returns NULL if memory runs out. */
Shrink *shrink_new(int w, int h, int out_w, int out_h, int grid);
void shrink_free(Shrink *s);

/* Update canvas for the pixels of src which changed. Returns the rectangle
 * that is different now. It is empty if there is no difference. */
Rect shrink_update(Shrink *s, const uint8_t *src, Rect changed, uint8_t *canvas);
/* The same for a source of the same size, with any alpha. */
Rect copy_update(const uint8_t *src, int w, Rect changed, uint8_t *canvas);

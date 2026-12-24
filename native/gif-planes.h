/* Reduces the canvases of an opaque animation. This goes to brightness
 * and colors at once, as lossy WebP files have them: a value for U and V
 * stands for 2 × 2 pixels. */
#pragma once
#include <stdint.h>
#include "rect.h"
#include "vp8/encoder.h"

typedef struct Planes Planes;

/* A picture without a reduction can also use this. grid has the same meaning
 * as for shrink_new(). Returns NULL if the sizes are not possible, or if
 * memory runs out. */
Planes *planes_new(int w, int h, int out_w, int out_h, int grid);
void planes_free(Planes *p);
/* Update the planes for a canvas whose changed pixels have marks in this
 * rectangle, see GifFrame. It has an index for each pixel and a palette of
 * words, or no palette but the words themselves. 16 bytes behind it, or 32 behind words, can be
 * read. Returns the rectangle of all new pixels with another brightness or
 * color. */
Rect planes_update(Planes *p, const uint8_t *canvas, const uint32_t *palette, Rect changed, const uint16_t *marks);

Vp8Planes planes_view(const Planes *p);
/* The marks of the last update, in the rows of its rectangle */
const uint16_t *planes_marks(const Planes *p);

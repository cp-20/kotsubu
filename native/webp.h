/* WebP files from BGRA pixels. vp8/encoder.c writes the lossy
 * pictures, vp8l-any.c the lossless ones. */
#pragma once
#include "codec.h"
#include "rect.h"
#include "vp8/encoder.h"

/* An animation of img->frame, which starts with zeros. It can also become a PNG file. */
typedef struct Movie Movie;
Movie *movie_new(Image *img, const Settings *config, uint32_t background);
void movie_free(Movie *m);

/* Call this before the canvas changes. A careful attempt then has a copy of the last one
 * only until the end of movie_add(). Otherwise, one that stays is made without this.
 * Returns 0 if memory runs out. */
int movie_remember(Movie *m);
/* Add the canvas. Only the changed rectangle is stored. marks tells which of
 * its pixels changed, see marks.h, or is NULL. A word follows the last one. left is the number
 * of frames from this one to the end, or zero if it is unknown. The result
 * is 204 once the file cannot become smaller than img->budget. */
int movie_add(Movie *m, unsigned duration, Rect changed, const uint16_t *marks, unsigned left);
/* The same for a canvas of planes, all of whose frames are opaque. The movie has
 * to be lossy, and not a careful attempt. All frames have to come in the same
 * way. */
int movie_add_planes(Movie *m, unsigned duration, Rect changed, const Vp8Planes *canvas, const uint16_t *marks, unsigned left);
/* Zero loops are for ever. */
int movie_finish(Movie *m, unsigned loops, Output *out);

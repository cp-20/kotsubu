/* Decode a PNG file, at once or as it arrives. */
#pragma once
#include "codec.h"

typedef struct PngReader PngReader;

enum { PNG_MORE = 100 };

PngReader *png_reader_new(void);
void png_reader_free(PngReader *r);

/* Continue with what was added to img->src since the last time. It has to
 * start with the signature. whole: there won't be more. Returns 0 once
 * img->frame is complete, PNG_MORE if it isn't, or
 * - 413 if it is too large
 * - 415 for features which are left to libpng. img is unchanged then, unless
 *   whole is 0.
 * - 416 for an animation
 * - 422 if it is damaged. */
int png_reader_push(PngReader *r, Image *img, int whole);

/* How many rows are complete */
int png_reader_rows(const PngReader *r);

/* The orientation from the first valid eXIf chunk, or 0. It may follow the
 * image data. */
int png_orientation(const Image *img);

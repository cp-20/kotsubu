/* AVIF or WebP for a still picture. An AVIF file is usually smaller, but takes longer. What decides here is known before
 * anybody reads the pixels. webp-choice.h looks at them, for pictures that are smaller without losses. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "took.h"

typedef struct {
	int w, h;                    /* 0 if nobody knows */
} Sides;

/* The size that the header of a JPEG, PNG or WebP file says, without turning it */
Sides first_look(const uint8_t *file, size_t length);

/* So few pixels are usually a smaller WebP file, because the head of an AVIF file alone has about 300 bytes. `type` is the first
 * byte of the source: for photos, AVIF is better from fewer pixels on. */
int is_tiny(int type, int w, int h);

/* Whether to write a WebP file because an AVIF file would take too long. `type` is the first byte of the source, which has
 * so many bytes, and this size. The result fits into the bounds, where 0 is none. There can be `more` time, see took.h. */
int must_hurry(int type, size_t length, Sides source, int bound_w, int bound_h, float more);

/* The same for an SVG file, from what drawing has counted, see svg.h */
int drawing_must_hurry(uint64_t work, uint64_t rows, Sides result, float more);

/* About how many ms a conversion to a WebP file without losses takes on an EPYC 9V74: for a result with one color, and more for
 * each pixel that equals neither the left one nor the one above. A careful search for copies takes longer, see vp8l-any.c.
 * `type` is 0 for pixels without a file. If nobody knows, both numbers are 0. */
Took time_for_file(int type, size_t length, Sides source, Sides result);
/* The same for an SVG file, from what drawing has counted, see svg.h */
Took time_for_drawing(uint64_t work, uint64_t rows, Sides result);

/* The same once the pixels are there, for a picture that may have a lossless WebP file with about so many bytes. `took` is until now, and
 * `area` are the pixels of the result. Whether the AVIF file would be too late, but not that one */
int avif_is_late(int type, Took took, int area, float lossless);
/* Whether a nearly empty JPEG picture, which a lossy WebP file already has, can get a lossless one as well. If nobody knows, only a small one can. */
int has_time_for_blank(Took took, int w, int h)
PROMISE(writes() gives(returned == 0 || returned == 1));
/* Whether there is time for an AVIF file and so many lossless ones. If nobody knows, there is. */
int has_time_for_files(int type, Took took, int area, float lossless, int files);

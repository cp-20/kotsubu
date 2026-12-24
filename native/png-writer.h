/* Write PNG files. See https://www.w3.org/TR/png-3/ */
#pragma once
#include "lines.h"
#include "output.h"
#include "rect.h"

typedef struct {
	const uint8_t *pixels;         /* BGRA with straight alpha, no gaps between rows */
	int w, h;
	const uint8_t *profile;        /* the ICC profile for RGB, if it has a size */
	size_t profile_size;
} PngPicture;

/* Returns 0 if there is not enough memory. No side is longer than 8192. */
int png_write(const PngPicture *p, Output *out)
PROMISE(
	needs(object(p, sizeof(PngPicture)) && p->w >= 1 && p->w <= 1 << 13 && p->h >= 1 && p->h <= 1 << 13)
	needs(object(p->pixels, 4 * PRODUCT(p->h, p->w)))
	needs(p->profile_size <= INT32_MAX && growing(p->profile, p->profile_size, p->profile_size))
	needs(object(out, sizeof(Output)))
	writes(*out, heap)
);

/* Animations. The pixels are those of the canvas, which has to stay where it is, but
 * changes between the frames. */
typedef struct PngMovie PngMovie;
PngMovie *png_movie_new(const PngPicture *canvas, Output *out);
void png_movie_free(PngMovie *m);
/* Free what is only needed while a frame is added. */
void png_movie_trim(PngMovie *m);
/* Add the canvas as it is now. Only the changed rectangle is stored. The duration is
 * in milliseconds. Returns 0 if there is not enough memory, or if the file gets larger
 * than MOST_MOVIE. */
int png_movie_add(PngMovie *m, unsigned duration, Rect changed);
/* Zero loops are for ever. */
int png_movie_finish(PngMovie *m, unsigned loops);

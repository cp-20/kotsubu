/* Write PNG files. See https://www.w3.org/TR/png-3/ */
#pragma once
#include "output.h"
#include "rect.h"

typedef struct {
	const uint8_t *pixels;         /* BGRA with straight alpha, no gaps between rows */
	int w, h;
	const uint8_t *profile;        /* the ICC profile for RGB, if it has a size */
	size_t profile_size;
} PngPicture;

/* Returns 0 if there is not enough memory. */
int png_write(const PngPicture *p, Output *out);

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

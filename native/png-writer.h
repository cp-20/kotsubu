/* Write PNG files. See https://www.w3.org/TR/png-3/ */
#pragma once
#include "lines.h"
#include "mark-words.h"
#include "options.h"
#include "output.h"
#include "rect.h"

typedef struct {
	const uint8_t *pixels;         /* BGRA with straight alpha, no gaps between rows */
	int w, h;
	const uint8_t *profile;        /* the ICC profile for RGB, if it has a size */
	size_t profile_size;
	enum Effort effort;            /* Animations don't look at it. */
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

/* Animations. The canvas and the output of each call have to be those of the first one,
 * but the pixels change between the frames. */
typedef struct PngMovie PngMovie;
/* Variables of png-writer.c, for its own proofs */
#ifndef PNG_VARIABLES
#define PNG_VARIABLES
#endif
/* Only png-writer.c sees the size and the content of a movie. */
#ifdef CBMC
extern const size_t png_movie_bytes;
#endif
#define PNG_MOVIE(m) object(m, png_movie_bytes)
#define PNG_PICTURE(p) (object(p, sizeof(PngPicture)) && (p)->w >= 1 && (p)->w <= 1 << 13 && (p)->h >= 1 && (p)->h <= 1 << 13)

#define PNG_MARKS(marks, w, h) (PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w)) + 2))

PngMovie *png_movie_new(const PngPicture *canvas)
PROMISE(
	needs(PNG_PICTURE(canvas))
	writes(heap)
	gives(returned == NULL || PNG_MOVIE(returned))
);
void png_movie_free(PngMovie *m)
PROMISE(
	needs(m == NULL || PNG_MOVIE(m))
	writes(m != NULL: whole(m); heap)
	frees(m)
);
/* Free what is only needed while a frame is added. */
void png_movie_trim(PngMovie *m)
PROMISE(
	needs(PNG_MOVIE(m))
	writes(whole(m), heap)
);
/* Add the canvas as it is now. Only the changed rectangle is stored, and maybe only the pixels in it
 * that have marks, see marks.h. So all that changed need one. There are no marks outside of the rectangle.
 * Without them (NULL), all of it can have changed. A word follows the last one. The duration is in milliseconds. Returns 0 if there is not enough memory, or if the file gets larger
 * than MOST_MOVIE. */
int png_movie_add(PngMovie *m, const PngPicture *canvas, unsigned duration, Rect changed, const uint16_t *marks, Output *out)
PROMISE(
	needs(PNG_MOVIE(m) && PNG_PICTURE(canvas) && object(out, sizeof(Output)))
	needs(marks == NULL || PNG_MARKS(marks, canvas->w, canvas->h))
	needs(object(canvas->pixels, 4 * PRODUCT(canvas->h, canvas->w)))
	needs(canvas->profile_size <= INT32_MAX && growing(canvas->profile, canvas->profile_size, canvas->profile_size))
	needs(IN_CANVAS(changed, canvas->w, canvas->h))
	writes(whole(m), *out, heap PNG_VARIABLES)
);
/* Zero loops are for ever. A movie has only one end, so a second one returns 0. */
int png_movie_finish(PngMovie *m, unsigned loops, Output *out)
PROMISE(
	needs(PNG_MOVIE(m) && object(out, sizeof(Output)))
	writes(whole(m), *out, heap)
);

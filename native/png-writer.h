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
	enum Effort effort;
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
/* In its own proofs the writer first defines the state between calls. */
#ifndef PNG_MOVIE_PRIVATE
#include "png-movie.h"
#endif

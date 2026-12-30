/* WebP files from BGRA pixels. vp8/encoder.c writes the lossy
 * pictures, vp8l-any.c the lossless ones. */
#pragma once
#include "codec.h"
#include "marks.h"
#include "rect.h"
#include "vp8/encoder.h"

/* A picture that becomes an AVIF file unless this is smaller: write a WebP file without losses if that is probably so. Otherwise
 * the frame stays, nothing is written, and img->most says when to ask again. Returns 0 or a status. */
int encode_if_smaller(const Settings *config, Image *img, Output *out);
/* Ask again, with the size of the AVIF file. This also tries fewer colors. The frame is free then. */
int encode_below(const Settings *config, Image *img, size_t avif, Output *out);

/* An animation. The Image of each call has the size of the first one. It becomes a PNG file if
 * that is its target. */
typedef struct Movie Movie;

/* Only webp.c sees the size and the content of a movie. */
#ifdef CBMC
extern const size_t movie_bytes;
#endif
/* The first byte is 1 only after the constructor or a completed step between calls. */
#define MOVIE_BETWEEN_CALLS(m) (movie_bytes >= 1 && *(const uint8_t *) (m) == 1)
#ifdef WEBP_MOVIE_PRIVATE
#define MOVIE_CHECKED(m) ((m)->ready == 1)
#else
#define MOVIE_CHECKED(m) MOVIE_BETWEEN_CALLS(m)
#endif
#define MOVIE(m) (object(m, movie_bytes) && MOVIE_CHECKED(m))
/* In promises: planes of this size, whose rows are so many bytes apart */
#define PLANE_ROWS(h) (((h) - 1) >> 1)
#define CANVAS_PLANES(p, w, h) (object(p, sizeof(Vp8Planes)) && (p)->stride % 16 == 0 && (p)->stride >= (w) && (p)->stride <= 1 << 13 && \
	object((p)->y, PRODUCT((h) - 1, (p)->stride) + (w)) && object((p)->u, PRODUCT(PLANE_ROWS(h), (p)->stride / 2) + (((w) + 1) >> 1)) && \
	object((p)->v, PRODUCT(PLANE_ROWS(h), (p)->stride / 2) + (((w) + 1) >> 1)))
/* In promises: the marks of a canvas, see marks.h, and the word behind them */
#define CANVAS_MARKS(marks, w, h) (PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w)) + 2))

#ifndef WEBP_MOVIE_PRIVATE
#include "webp-movie.h"
#endif

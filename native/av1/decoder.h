/* Decodes AV1, https://aomediacodec.github.io/av1-spec/, a few rows at a time */
#pragma once
#include <stdint.h>

typedef struct Decoder Decoder;

/* What a frame shows */
typedef struct {
	int w, h;
	/* Bits per sample: 8, 10 or 12. Those with more than 8 have two bytes. */
	int bits;
	/* 1 or 3, and if colors have only one sample for two pixels in a direction */
	int planes, half_w, half_h;
	/* What the colors mean, see ITU-T H.273 */
	int primaries, transfer, matrix, full_range;
	/* Has the encoder found many blocks with few colors, like in screenshots? */
	int drawing;
	/* The rows of luma that are ready: from the first of these up to the other
	 * one, and where the rows of each plane are. Strides are in bytes. */
	int first, end;
	const uint8_t *rows[3];
	int stride[3];
} Shown;

/* Start with the first frame in the data, which has to stay there. Returns 0,
 * 413 if there isn't enough memory, 415 for what isn't supported, or 422 for
 * damaged data. A rough frame is without the filters that smooth it. Those
 * with drawings keep them. */
int decoder_open(Decoder **out, const uint8_t *data, uint32_t size, int rough);
void decoder_close(Decoder *d);

/* It changes with each call of decoder_next(). Before the first one, there are
 * no rows yet. */
const Shown *decoder_shown(const Decoder *d);
/* More rows, until all of them are ready. Returns 0, or 422 for damaged data. */
int decoder_next(Decoder *d);
/* It finishes at most this many rows of luma at a time: a row of squares, and
 * those above that waited for its filters. */
enum { MOST_NEW_ROWS = 128 + 8 };

/* The frames of a movie, which can refer to others. All of them are completely in memory. */
typedef struct Movie Movie;
int movie_open(Movie **out);
void movie_close(Movie *m);
/* Data can have several layers. Then this takes one of the choices of them that it offers, and only shows one layer, unless
 * that is -1. */
void movie_choose(Movie *m, int point, int layer);
/* Decode the data of one frame that is shown, together with those before it that aren't. The data only has to stay there
 * during the call. If several frames are shown, it's the last one. Returns the same numbers as above. */
int movie_next(Movie *m, const uint8_t *data, uint32_t size);
/* That frame, or NULL if none is shown. It changes with each call of movie_rows(). Before the first one, there are no
 * rows yet. */
const Shown *movie_shown(const Movie *m);
/* More rows, up to 128. Returns 0, or 413. */
int movie_rows(Movie *m);

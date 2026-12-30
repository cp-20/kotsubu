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

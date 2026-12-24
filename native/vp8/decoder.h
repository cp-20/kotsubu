/* Reads the pictures in lossy WebP files. They are key frames of VP8, RFC 6386. */
#pragma once
#include <stddef.h>
#include <stdint.h>

/* The rows of a picture that are in memory. The plane of brightness starts with
 * row `first`, which is even. Both planes of colors have half the size in both
 * directions, so they start with row first / 2. */
typedef struct {
	const uint8_t *y, *u, *v;
	int stride, color_stride;    /* These are longer than a row by 32 bytes or more. */
	int first, end;              /* The last finished row is the one before `end`. */
} Vp8Rows;

/* Takes the next finished rows, and returns 0 to stop. */
typedef int TakePlanes(void *to, const Vp8Rows *rows);

/* Decode a picture of w × h pixels. `take` gets a few rows at a time, together
 * with up to `kept` rows that it already got. It may read one more row of each
 * plane. The result is 0, 413 if there isn't enough memory, or 422 if the data
 * are damaged. */
int vp8_read(const uint8_t *data, size_t size, int w, int h, int kept, TakePlanes *take, void *to);

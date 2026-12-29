/* The rows that the transforms of lossless WebP pictures change. All pixels have the
 * bytes blue, green, red, alpha. The start of each row is `stride` bytes behind the one
 * before, and there is always more room than the pixels need. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"

/* So many rows are computed together at most, */
enum { MOST_ROWS_TOGETHER = 16,
	/* and so many bytes behind the pixels of each one can change. */
	ROW_SLACK = 64,
	/* A row and the slack have 64 kB at most. WebP pictures could have 16 more pixels, but only
	 * parts of TIFF files get here with more than 8192. */
	VP8L_MOST_SIDE = (1 << 14) - 16 };

/* In promises: the size of a row, a place for `count` of them, and what they are made
 * from, with 16 bytes behind its last row */
#define ROW_SIZE(w, stride) ((w) >= 1 && (w) <= VP8L_MOST_SIDE && (stride) <= 1 << 16 && 4 * (w) + ROW_SLACK <= (stride))
#define ROW_COUNT(count) ((count) >= 1 && (count) <= MOST_ROWS_TOGETHER)
#define RESULT_ROWS(to, stride, w, count) (ROW_SIZE(w, stride) && ROW_COUNT(count) && \
	object(to, ((count) == 1 ? 1 : MOST_ROWS_TOGETHER) * (stride)))
#define INPUT_ROWS(from, stride, size, count) ((stride) <= 1 << 16 && PRODUCT((count) - 1, stride) <= 1 << 29 && \
	object(from, PRODUCT((count) - 1, stride) + (size) + 16))

/* Where the row i starts */
/* Proof: products */
static inline size_t
start_of_row(int i, size_t stride)
PROMISE(
	needs(i >= 0 && i < MOST_ROWS_TOGETHER && stride <= 1 << 16)
	writes()
	gives(returned <= 15 * stride && (i > 7 || returned <= 7 * stride) && (i > 3 || returned <= 3 * stride) && (i > 0 || returned == 0))
	gives(returned == PRODUCT(i, stride))
)
{
	return i * stride;
}

/* A fact for proofs, like those in lines.h */
/* Proof: products */
static inline void
all_rows(uint32_t size)
PROMISE(
	needs(size <= 1 << 16)
	writes()
	gives(PRODUCT(MOST_ROWS_TOGETHER, size) == MOST_ROWS_TOGETHER * size && PRODUCT(MOST_ROWS_TOGETHER + 1, size) == (MOST_ROWS_TOGETHER + 1) * size)
)
{
	(void) size;
}

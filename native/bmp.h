/* Read a Windows bitmap. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

enum { MOST_BITMAP = 1 << 22 };   /* pixels */

/* Red, green, blue or alpha in a pixel, and how to get one of 256 levels from it.
 * See level() in bmp.c. */
typedef struct {
	uint32_t most;               /* its largest number, or 0 if it has no bits */
	uint32_t add, factor;
	unsigned shift : 5, bits : 6;
} Field;

typedef struct {
	int w, h;
	int up;                      /* The last row comes first. */
	int depth;                   /* bits per pixel */
	int runs;                    /* It is compressed. */
	size_t start;                /* of the pixels */
	Field fields[4];             /* red, green, blue, alpha */
	int bytes;                   /* Each field is a byte, or has no bits. */
	uint8_t order[16];           /* Then four pixels have these bytes. */
	uint32_t table[256];         /* the palette in BGRA */
} Bitmap;

/* What a proof has to know */
#define BITMAP(b) ((b)->w >= 1 && (b)->w <= 8192 && (b)->h >= 1 && (b)->h <= 8192 && (b)->w * (b)->h <= MOST_BITMAP && \
	((b)->depth == 1 || (b)->depth == 4 || (b)->depth == 8 || (b)->depth == 16 || (b)->depth == 24 || (b)->depth == 32) && \
	(!(b)->runs || (b)->depth == 4 || (b)->depth == 8))

/* In promises: the size in the header of a file, whose lines can also go down, and why it gets 413 */
#define BITMAP_16(p) ((uint32_t) ((p)[0] | (p)[1] << 8))
#define BITMAP_32(p) (BITMAP_16(p) | BITMAP_16((p) + 2) << 16)
#define BITMAP_IS_OLD(data) (BITMAP_32((data) + 14) == 12)
#define BITMAP_W(data) (BITMAP_IS_OLD(data) ? BITMAP_16((data) + 18) : BITMAP_32((data) + 18))
#define BITMAP_H(data) (BITMAP_IS_OLD(data) ? BITMAP_16((data) + 20) : BITMAP_32((data) + 22) >> 31 ? -BITMAP_32((data) + 22) : BITMAP_32((data) + 22))
#define BITMAP_TOO_LARGE(data) (BITMAP_W(data) > 8192 || BITMAP_H(data) > 8192 || BITMAP_W(data) * BITMAP_H(data) > MOST_BITMAP)
/* Returns 0 or a status. */
int read_bitmap(Bitmap *b, const uint8_t *data, size_t length)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && object(data, length))
	writes(*b)
	gives(returned == 0 || returned == 413 || returned == 415 || returned == 422)
	gives(returned != 0 || BITMAP(b))
	gives(returned != 413 || (length >= 26 && BITMAP_TOO_LARGE(data)))
);

/* All of its pixels, in BGRA */
int read_bitmap_pixels(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b) && object(data, length) && object(pixels, sizeof(uint32_t) * (b->w * b->h)))
	writes(whole(pixels))
	gives(returned == 0 || returned == 422)
);

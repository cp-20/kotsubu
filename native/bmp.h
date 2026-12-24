/* Read a Windows bitmap. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

enum { MOST_BITMAP = 1 << 22 };   /* pixels */

/* A part of a pixel, for formats with masks */
typedef struct {
	unsigned shift : 5;
	unsigned bits : 4;           /* 8 of them at most, or 0 if there are none */
} Field;

typedef struct {
	int w, h;
	int up;                      /* The last row comes first. */
	int depth;                   /* bits per pixel */
	int runs;                    /* It is compressed. */
	size_t start;                /* of the pixels */
	Field fields[4];             /* red, green, blue, alpha */
	uint32_t table[256];         /* the palette in BGRA */
} Bitmap;

/* What a proof has to know */
#define BITMAP(b) ((b)->w >= 1 && (b)->w <= 8192 && (b)->h >= 1 && (b)->h <= 8192 && (b)->w * (b)->h <= MOST_BITMAP && \
	((b)->depth == 1 || (b)->depth == 4 || (b)->depth == 8 || (b)->depth == 16 || (b)->depth == 24 || (b)->depth == 32) && \
	(!(b)->runs || (b)->depth == 4 || (b)->depth == 8))

/* Returns 0 or a status. */
int read_bitmap(Bitmap *b, const uint8_t *data, size_t length)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && object(data, length))
	writes(*b)
	gives(returned == 0 || returned == 413 || returned == 415 || returned == 422)
	gives(returned != 0 || BITMAP(b))
);

/* All of its pixels, in BGRA */
int read_bitmap_pixels(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b) && object(data, length) && object(pixels, sizeof(uint32_t) * (b->w * b->h)))
	writes(whole(pixels))
);

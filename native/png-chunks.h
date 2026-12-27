/* The chunks of PNG files. Each has the length of its data, a type, the data
 * and a checksum. Only damaged files have a wrong one, so nobody looks at it. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "bytes.h"
#include "contracts.h"

#define TYPE(a, b, c, d) ((a) << 24 | (b) << 16 | (c) << 8 | (d))
enum {
	IHDR = TYPE('I', 'H', 'D', 'R'), PLTE = TYPE('P', 'L', 'T', 'E'), TRNS = TYPE('t', 'R', 'N', 'S'),
	ICCP = TYPE('i', 'C', 'C', 'P'), GAMA = TYPE('g', 'A', 'M', 'A'), SRGB = TYPE('s', 'R', 'G', 'B'),
	EXIF = TYPE('e', 'X', 'I', 'f'), IDAT = TYPE('I', 'D', 'A', 'T'), IEND = TYPE('I', 'E', 'N', 'D'),
	ACTL = TYPE('a', 'c', 'T', 'L'), FCTL = TYPE('f', 'c', 'T', 'L'), FDAT = TYPE('f', 'd', 'A', 'T'),
};

/* A chunk without data */
enum { EMPTY_CHUNK = 12 };

/* The size of the whole chunk at a place in a file, or 0 if it isn't complete */
static inline size_t
chunk_size(const uint8_t *data, size_t size, size_t at)
{
	if (at > size || size - at < EMPTY_CHUNK)
		return 0;
	const uint32_t n = big32(data + at);
	return n <= size - at - EMPTY_CHUNK ? n + EMPTY_CHUNK : 0;
}

static inline uint32_t
chunk_type(const uint8_t *chunk)
{
	return big32(chunk + 4);
}

/* png-chunks.c also promises where it ends. */
#ifndef TURN_WRITES
#define TURN_WRITES
#define TURN_ENDS_AS(gives, returned)
#endif

/* The orientation from the first eXIf chunk of a file, or 0. It may
 * follow the image data. */
int png_orientation(const uint8_t *data, size_t size)
PROMISE(
	needs(size <= 1 << 28 && object(data, size))
	writes(TURN_WRITES)
	gives(returned >= 0 && returned <= 8)
	TURN_ENDS_AS(gives, returned)
);

/* All coefficients of a JPEG file at once, for jpeg-repack.c. jpeg-levels.h reads them. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "jpeg-reader.h"
#include "simd.h"

enum {
	SQUARE = 64, MOST_LAYERS = 4,
	LARGE = 64,                    /* levels from here on are in a list */
	MOST_LEVEL = 1023, MOST_MEAN = 1023,  /* of valid files with 8 bits */
	MOST_LAYERS_BYTES = 40 << 20,  /* for all layers */
};

typedef struct {
	uint32_t at;                   /* 64 times the block, and the place in it */
	int value;
} Large;

/* A component without the blocks that are behind the picture */
typedef struct {
	int across, down;              /* blocks */
	int16_t *means;                /* the first level of each block */
	uint64_t *found;               /* which others aren't 0: bit k for the one with number k in the file */
	int8_t *levels;                /* 64 for each block, the first of them has no meaning. If one is LARGE or more, only its sign and its lowest six bits are right. */
	Large *large;                  /* those in the order of the file */
	size_t larges, large_room;
	uint32_t *so_far;              /* how many levels aren't 0 in the rows of blocks in front of each one, and in all of them */
} Layer;

/* Read them with a new reader, which then has the header of the file. Layers have to be empty, and jpeg_layers_free()
 * frees them, also after a failure. Besides what jpeg_reader_read() returns, this is 415 if the file has something that
 * only few files have: 12 bits, arithmetic coding, no losses, or missing coefficients. */
int jpeg_layers_read(JpegReader *r, const uint8_t *file, size_t size, Layer *layers);
void jpeg_layers_free(Layer *layers);

/* The number in the file of the level k: see place() in jpeg-reader.c. A block in memory has its rows and columns exchanged. */
extern const uint8_t jpeg_places[SQUARE];

INLINE uint64_t
four_masks(vec a, vec b, vec c, vec d)
{
	return (wasm_i8x16_bitmask(a) | wasm_i8x16_bitmask(b) << 16) | (uint64_t) (wasm_i8x16_bitmask(c) | wasm_i8x16_bitmask(d) << 16) << 32;
}

/* Where levels are at least `least`, which is from 1 to 127 */
INLINE uint64_t
at_least(const int8_t *levels, int least)
{
	/* The absolute value of -128 only fits without a sign. */
	const vec limit = wasm_i8x16_splat(least);
#define OVER(i) wasm_u8x16_ge(wasm_i8x16_abs(wasm_v128_load(levels + 16 * (i))), limit)
	return four_masks(OVER(0), OVER(1), OVER(2), OVER(3));
#undef OVER
}

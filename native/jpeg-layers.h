/* All coefficients of a JPEG file at once, for jpeg-repack.c. jpeg-levels.h reads them. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "jpeg-reader.h"

enum {
	SQUARE = 64, MOST_LAYERS = 4,
	MASKS = 4,
	MOST_LEVEL = 1023, MOST_MEAN = 1023,  /* of valid files with 8 bits */
	MOST_LAYERS_BLOCKS = 1 << 20,  /* in all layers: 44 megapixels with half as many colors in each direction */
};

/* Which levels of a block are at least 1, 2, 4 and 8, without the first level. Bit k is for the one with number k in the file. */
typedef struct {
	uint64_t at_least[MASKS];
} Block;

/* Memory for levels */
typedef struct Chunk {
	struct Chunk *next;
	int16_t levels[];
} Chunk;

/* A component without the blocks that are behind the picture */
typedef struct {
	int across, down;              /* blocks */
	int16_t *means;                /* the first level of each block */
	Block *blocks;
	const int16_t **row;           /* for each row of blocks: its other levels which aren't 0, in the order of the file */
	uint32_t *so_far;              /* how many these are in the rows in front of each one, and in all of them */
	Chunk *chunk;                  /* the last one, and its free part */
	int16_t *free;
	size_t room;
} Layer;

/* Read them with a new reader, which then has the header of the file. most: 409 if there are more blocks. Layers have to
 * be empty, and jpeg_layers_free() frees them, also after a failure. Besides what jpeg_reader_read() returns, this is 415 if the file has something that
 * only few files have: 12 bits, arithmetic coding, no losses, or missing coefficients. */
int jpeg_layers_read(JpegReader *r, const uint8_t *file, size_t size, Layer *layers, uint32_t most);
void jpeg_layers_free(Layer *layers);

/* The number in the file of the level k: see place() in jpeg-reader.c. A block in memory has its rows and columns exchanged. */
static const uint8_t jpeg_places[SQUARE] = {
	0, 8, 1, 2, 9, 16, 24, 17, 10, 3, 4, 11, 18, 25, 32, 40,
	33, 26, 19, 12, 5, 6, 13, 20, 27, 34, 41, 48, 56, 49, 42, 35,
	28, 21, 14, 7, 15, 22, 29, 36, 43, 50, 57, 58, 51, 44, 37, 30,
	23, 31, 38, 45, 52, 59, 60, 53, 46, 39, 47, 54, 61, 62, 55, 63,
};

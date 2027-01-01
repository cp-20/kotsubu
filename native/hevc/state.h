/* What the parts of the decoder know about each other */
#pragma once
#include <stdint.h>
#include "bins.h"
#include "headers.h"

enum {
	/* The largest trees have 64 x 64 pixels. */
	SIDE = 64,
	/* Which neighbours of a block exist */
	ABOVE = 1, LEFT = 2, CORNER = 4, RIGHT = 8, BELOW = 16,
	NODES = 40,
};

/* How the differences to the prediction are written */
enum { NOTHING, TRANSFORM, SKIPPED, EXACT, RAW };

/* A square of samples of one plane, which is predicted and transformed together */
typedef struct {
	/* The squares of 4 x 4 with levels, in rows of 8 */
	uint64_t coded;
	/* Where its levels are, in units of 16 */
	uint16_t levels;
	/* In samples, from the corner of the tree; the logarithm of the size */
	uint8_t x, y, size;
	uint8_t mode, kind;
	/* Neighbours, and how many samples there are below those on the left, and on
	 * the right of those above */
	uint8_t around, below, right;
	/* For the factors of the levels */
	uint8_t qp;
	/* Only the first level isn't 0. */
	uint8_t single;
	/* No absolute value of a level is larger. */
	uint16_t most;
	/* This many eighths of the difference in the first plane are added. */
	int8_t cross;
	/* No filter at the edges of the prediction */
	uint8_t plain;
} Block;

/* The blocks of a tree, for each plane in the order of the decoder. (A tree is
 * the largest coding block. All of them have the same size.) */
typedef struct {
	int count[3], used;
	Block blocks[3][SIDE * SIDE / 16];
	/* All of them are 0 before and after a tree. Those of a block are in squares of
	 * 4 x 4, see level_place(), and samples that aren't compressed in rows. */
	int16_t levels[3 * SIDE * SIDE] __attribute__((aligned(16)));
} Tree;

/* Blocks that still have to be read */
enum { CODING, TRANSFORMS, FINISH };
typedef struct {
	uint8_t kind;
	/* In units of 4 pixels; the logarithm of the size in pixels */
	uint8_t x, y, size;
	/* How often it was divided */
	uint8_t depth;
	uint8_t around;
	/* The number among 4 parts, and which color blocks have levels */
	uint8_t part, colors;
} Node;

/* What the filters have to know about a tree */
typedef struct {
	/* The place of its slice in the order of the decoder, or -1 if the tree is
	 * missing */
	int32_t slice;
	/* Its slice allows filters at edges to earlier slices. */
	uint8_t across;
	int8_t beta, tc;
	/* Section 7.4.9.3. 0: nothing, 1: by brightness, 2: by comparing neighbours */
	uint8_t kind[3];
	/* The first range of brightness, or the direction of the neighbours */
	uint8_t place[3];
	int16_t change[3][4];
} Around;

/* Marks for squares of 8 x 8 pixels: filter the edge on the left or above, and
 * never change this block */
enum { EDGE_LEFT = 1, EDGE_ABOVE = 2, STILL = 4 };

/* Arrays for a row of trees. They cover the whole width. */
typedef struct {
	/* For each square of 8 x 8 pixels: marks and the quantization. The first row
	 * belongs to the trees above. */
	uint8_t *marks[1 + SIDE / 8];
	int8_t *qp[1 + SIDE / 8];
	/* How often the blocks above were divided */
	uint8_t *depth;
	/* For each tree: the row above and this one */
	Around *above, *here;
} Notes;

/* A part of a picture that is decoded on its own: a column of tiles, or all of
 * it */
typedef struct {
	Bins bins;
	uint8_t states[CONTEXTS + 4];
	/* The states after the second tree of the row above */
	uint8_t earlier[CONTEXTS + 4];

	const Sequence *sequence;
	const Picture *picture;
	Slice slice;
	/* The unit of the current slice, and what was read of it */
	const uint8_t *data;
	uint32_t size, at;

	/* The first tree of this tile and the one after its last, the current one,
	 * where the slice begins in this tile, and its place among all trees */
	int left, right, top, bottom, column, row, start, order;

	/* The blocks of this tree that are still to be read */
	int nodes;
	Node node[NODES];

	/* The current coding block: its place, the logarithm of its size, how often its
	 * transforms may be divided, and its predictions */
	uint8_t block_x, block_y, block_size, most_depth, parts, exact, corner_around;
	uint8_t modes[4], color_modes[4], same_mode[4];
	/* For squares of 8 x 8 pixels on the left: how often they were divided. For
	 * squares of 4 x 4 on the left and above: their predictions. */
	uint8_t left_depth[SIDE / 8], left_mode[SIDE / 4], above_mode[SIDE / 4];

	/* Quantization of the current block, of the one before, and what is predicted */
	int qp, last_qp, base_qp, qp_known, offsets_known, more_offsets[2];

	uint8_t bytes[FEED + 8];
	/* For each plane, the last column of samples that was built. They have one or two
	 * bytes. */
	uint16_t left_samples[3][SIDE + SIDE];
} Lane;

/* A row of trees of a picture */
typedef struct {
	const Sequence *sequence;
	const Picture *picture;
	int row;
	/* The first of their rows, and how many samples there are up to the next one.
	 * The rows above are still there. */
	void *samples[3];
	int stride[3];
	/* A row above the trees before any filter, and one above the first row that
	 * isn't complete, before the last filter */
	void *plain[3], *before[3], *line;
	Notes notes;
} Strip;

INLINE int
shift_w(const Sequence *s, int plane)
{
	return plane ? s->half_w : 0;
}

INLINE int
shift_h(const Sequence *s, int plane)
{
	return plane ? s->half_h : 0;
}

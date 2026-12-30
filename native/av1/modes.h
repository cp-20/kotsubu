/* How blocks are predicted and transformed */
#pragma once
#include "frame.h"

/* How a square is divided, in the order of the specification: one block, two
 * rows or columns of them, four quarters which can be divided again, two
 * halves of which the first (A) or second one (B) is divided into quarters,
 * or four rows or columns */
enum { WHOLE, ROWS, COLUMNS, QUARTERS, ROWS_A, ROWS_B, COLUMNS_A, COLUMNS_B, ROWS_4, COLUMNS_4 };
int read_partition(Decoder *d, Tile *t, int x, int y, int size);

/* Everything about a block before its coefficients. Returns 0 or 422. */
int read_block(Decoder *d, Tile *t, Block *b);

/* The specification has numbers for the sizes of blocks. This is the one for the
 * logarithms of the width and the height, and 0 where there is none. */
extern const uint8_t size_numbers[6][6];

/* Section 5.11.9. If the block has no coefficients, its segment is the most likely one.
 * Returns 0 or 422. */
int read_segment(Decoder *d, Tile *t, Block *b);
void write_segment(Decoder *d, const Block *b);
/* Section 5.11.11: is there a block without coefficients? */
int read_skip(Decoder *d, Tile *t, const Block *b);

/* Tell the next blocks about this one. */
void write_sides(Decoder *d, const Block *b);
void split_transform(int *w, int *h);

/* The last filter of parts of the picture that start in the square at x, y */
void read_restorations(Decoder *d, Tile *t, int x, int y);

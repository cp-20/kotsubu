/* Vectors of blocks that are copied from other pixels */
#pragma once
#include "frame.h"

/* The vector of a block that is copied from the same frame, section 5.11.26.
 * Returns 0, or 422 if it doesn't lead to pixels that are finished. */
int read_vector(Decoder *d, Tile *t, Block *b);

Motion motion_of(const Block *b);

/* The next blocks predict their vectors from this one. */
void write_motion(Decoder *d, const Block *b);

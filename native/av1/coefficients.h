/* Reads the coefficients of transforms */
#pragma once
#include "frame.h"

/* What is known about the coefficients of a transform. The values themselves
 * are in d->values, one column after the other, and each column has as many
 * rows as the transform, but at most 32. */
typedef struct {
	/* The place after the last one in their order, so 0 if all of them are 0 */
	int end;
	int kind;
	/* All columns and rows from here on are 0. */
	int columns, rows;
	/* Are they small enough for lanes of 16 bits, see transforms.c? Otherwise
	 * only d->items has the right numbers: this many of them, each with its index
	 * in the upper 12 bits and the value in the other ones. */
	int small, count;
} Coefficients;

/* The most that the values in each row and column of a small transform add up to, without their signs.
 * The other limit is for transforms with a cosine or sine in only one direction,
 * and for each single value if there is none at all. */
enum { MOST_SUM = 22000, MOST_VALUE = 8192 };

/* The transform of a plane at unit x, y. tw and th are the logarithms of its
 * size in units. Returns 0, or 422 for a number that is too large. */
int read_coefficients(Decoder *d, Tile *t, const Block *b, int plane, int x, int y, int tw, int th, Coefficients *c);

/* The steps of all quantizers, and the weights of all places in transforms of
 * each size, for frames that have them. Returns 0 if there isn't enough memory. */
int prepare_steps(Decoder *d);

/* The steps between coefficients are different for each segment, and can change
 * with every block. */
void choose_steps(Decoder *d, const Tile *t, const Block *b);

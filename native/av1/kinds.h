/* What the kinds of transforms are in both directions */
#pragma once
#include <stdint.h>

enum { COSINE, SINE, FLIPPED, NOTHING };
static const uint8_t in_columns[16] = {
	COSINE, SINE, COSINE, SINE, FLIPPED, COSINE, FLIPPED, SINE, FLIPPED, NOTHING, COSINE, NOTHING, SINE, NOTHING, FLIPPED, NOTHING
};
static const uint8_t in_rows[16] = {
	COSINE, COSINE, SINE, SINE, COSINE, FLIPPED, FLIPPED, FLIPPED, SINE, NOTHING, NOTHING, COSINE, NOTHING, SINE, NOTHING, FLIPPED
};
/* How much smaller the numbers are after the rows, by both sizes */
static const uint8_t shifts[5][5] = { { 0, 0, 1 }, { 0, 1, 1, 2 }, { 1, 1, 2, 1, 2 }, { 0, 2, 1, 2, 1 }, { 0, 0, 2, 1, 2 } };

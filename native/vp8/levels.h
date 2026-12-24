/* The levels of the frequencies in a macroblock */
#pragma once
#include <stdint.h>

/* Kinds of blocks, in the order of the tables: those of a macroblock whose first
 * levels are in a block of their own, that block, colors, and all others */
enum { WITHOUT_FIRST, SECOND, COLOR, COMPLETE, KINDS };

/* The blocks of a macroblock in the order of the file: maybe one for all first
 * levels, 16 of brightness, and four of each color */
enum { FIRST_BRIGHTNESS = 1, FIRST_COLOR = 17, BLOCKS = 25 };

/* What the blocks add to the predictions: their levels at first, in the order of
 * the file, and then changes of the samples. All are zero again when the
 * macroblock was drawn. */
typedef struct {
	_Alignas(32) int16_t second[1][16];
	int16_t y[16][16], color[8][16];
} Changes;

/* What is known about blocks: 2 bits for each one, from the lowest bits on */
typedef uint64_t Found;
enum { EMPTY, ONE, MANY };           /* nothing, only the first level, or more */

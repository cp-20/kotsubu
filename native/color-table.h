#ifndef KOTSUBU_COLOR_TABLE_H
#define KOTSUBU_COLOR_TABLE_H

#include <stdint.h>

/* Tables that find colors: a color is in the place that a factor gives it, or behind others that follow each other from there on.
 * With any factor, some regular ramps get neighboring places: 64 colors needed up to 29 looks more in the mean. So if a new color ends up
 * FAR_PLACE or more from its own, all of them move to where another factor puts them. That's rare, and nothing else gets slower. */
enum { FAR_PLACE = 16, MOST_MOVES = 8 };
#define FIRST_FACTOR 0x9e3779b1u
#define NEXT_FACTOR(factor) ((factor) * 0x85ebca6bu)

/* The place in a table with 2^bits of them */
static inline uint32_t
color_place(uint32_t color, uint32_t factor, int bits)
{
	return color * factor >> (32 - bits);
}

#endif

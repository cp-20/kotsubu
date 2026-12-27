/* The words of marks, see marks.h: a bit for each pixel of a row */
#pragma once
#include <stdint.h>

/* The words of a row of w pixels */
#define MARK_WORDS(w) (((w) + 15) >> 4)

/* The marks of 16 pixels from column x on. Those behind the last column of the
 * picture are unknown. */
static inline unsigned
marks_from(const uint16_t *row, int x)
{
	return (row[x >> 4] | (x & 15 ? (uint32_t) row[(x >> 4) + 1] << 16 : 0)) >> (x & 15) & 0xffff;
}

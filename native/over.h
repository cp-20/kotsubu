/* One pixel in front of another. Both have straight alpha in their highest byte.
 * The three colors may have any order. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* Every number of the result is the nearest one to the exact mixture. So a
 * color in front of itself stays the same, however many frames do that. */
static inline uint32_t
over(uint32_t top, uint32_t below)
PROMISE(
	needs(1)
	writes()
)
{
	const uint32_t alpha = top >> 24, behind = below >> 24, open = 255 - alpha, two = 0xff00ff;
	if (alpha == 0 || behind == 0)
		return alpha ? top : below;
	if (behind == 255) {
		/* Two colors at a time. For x up to 255 * 255, (x + 128) * 257 >> 16 is
		 * the nearest number to x / 255. */
		uint32_t outer = (top & two) * alpha + (below & two) * open + 0x800080;
		uint32_t inner = (top >> 8 & 255) * alpha + (below >> 8 & 255) * open + 128;
		outer = (outer + (outer >> 8 & two)) >> 8 & two;
		inner = (inner + (inner >> 8)) >> 8;
		return 0xff000000 | outer | inner << 8;
	}
	/* A quotient with a half more above is never so close to a whole number that
	 * the rounded reciprocal matters. */
	const uint32_t rest = behind * open, sum = alpha * 255 + rest;
	const double one = 1. / sum, half = sum / 2 + 0.5;
#define MIXED(shift) ((uint32_t) (((top >> shift & 255) * alpha * 255 + (below >> shift & 255) * rest + half) * one) << shift)
	return (sum + 127) / 255 << 24 | MIXED(16) | MIXED(8) | MIXED(0);
#undef MIXED
}

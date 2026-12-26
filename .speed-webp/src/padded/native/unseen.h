/* What nobody sees of a lossy picture. There, levels only cost bytes and time. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* A macroblock has a bit for each of its 16 squares of 4 x 4 pixels, and behind them one for each of
 * its four squares of 4 x 4 color samples, always row by row. A bit is set if nobody sees any pixel
 * that the square changes. A color sample changes 4 x 4 pixels, because decoders enlarge colors
 * smoothly. So a square of colors reaches one pixel further on each side. */
typedef uint32_t Unseen;
enum {
	UNSEEN_LIGHT = 0xffff, UNSEEN_COLORS = 0xf0000, UNSEEN_ALL = UNSEEN_LIGHT | UNSEEN_COLORS,
	/* The first square of colors */
	UNSEEN_COLOR = 1 << 16,
	/* Not all pixels are opaque. */
	UNSEEN_CLEAR = 1 << 20,
	WIDEST = 1 << 14,
};
/* The macroblocks of a row */
#define UNSEEN_COLUMNS(w) (((w) + 15) >> 4)

/* The squares of a row of macroblocks, from the alpha of its rows of pixels. If `above` and `below`
 * are 1, there is one more in front of these, and one behind them. Nobody sees anything behind the
 * edges of the picture. In a still picture, only macroblocks without any seen pixel have unseen squares.
 * Proof: parts 2 */
void unseen_row(const uint8_t *alpha, int above, int rows, int below, int w, int moving, Unseen *out)
PROMISE(
	needs(w >= 1 && w <= WIDEST && rows >= 1 && rows <= 16)
	needs((above == 0 || above == 1) && (below == 0 || below == 1) && object(alpha, (above + rows + below) * w))
	needs(object(out, sizeof(Unseen) * UNSEEN_COLUMNS(w)))
	writes(whole(out))
);

/* The squares behind the edges of a picture, if so many of its columns and rows are left from the start
 * of a macroblock on */
static inline Unseen
unseen_outside(int w, int h)
PROMISE(needs(w >= 1 && h >= 1) writes() gives(returned <= UNSEEN_ALL))
{
	const unsigned x = w < 16 ? (w + 3) >> 2 : 4, y = h < 16 ? (h + 3) >> 2 : 4;
	const Unseen light = (0xfu << x & 0xf) * 0x1111 | (0xffffu << 4 * y & UNSEEN_LIGHT);
	return light | (w <= 8 ? UNSEEN_COLOR * 10 : 0) | (h <= 8 ? UNSEEN_COLOR * 12 : 0);
}

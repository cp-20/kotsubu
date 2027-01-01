/* Which part of a picture stays if the result has to have another shape. Readers leave out the rest as early as they can, and everything behind them
 * sees a picture that has only this part. */
#pragma once
#include "geometry.h"
#include "lanczos.h"
#include "options.h"
#include "rect.h"

/* Where the part begins at one side, for a place from POINT_IN(). `turned`: the picture will be mirrored there, so its place counts from the end. */
static inline int
first_pixel(int side, int part, int place, int turned)
{
	const int before = between(0, part_begins(side, part, between(1, place, 65537) - 1), side - part);
	return turned ? side - part - before : before;
}

/* The part of a picture with w × h pixels for a result of x × y, all of it before the picture is turned. The places are those in the turned one, see
 * POINT_IN(). Like object-position in CSS, they put the same point of both on top of each other. */
static inline Rect
part_of_picture(int w, int h, int x, int y, int place_x, int place_y, int orientation)
{
	if (place_x == PART_IS_ALL)
		return (Rect) { 0, 0, w, h };
	/* None of these limits is ever passed, see `Sizes` in proofs/Claims.lean. */
	const int across = between(1, part_side(w, h, x, y), w), down = between(1, part_side(h, w, y, x), h), sideways = orientation >= 5;
	/* Orientations 2, 3, 7 and 8 mirror rows, and 3, 4, 6 and 7 columns. */
	return (Rect) { first_pixel(w, across, sideways ? place_y : place_x, 0x18c >> (orientation & 15) & 1),
		first_pixel(h, down, sideways ? place_x : place_y, 0xd8 >> (orientation & 15) & 1), across, down };
}

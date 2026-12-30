/* Where each pixel of a finished strip belongs. The format definition
 * takes the coordinate of a displayed pixel and looks up its source.
 * Here the filter has that source and computes the destination. */
#pragma once

#define STRIP_MIRROR(o) ((o) == 2 || (o) == 3 || (o) == 7 || (o) == 8)
#define STRIP_FLIP(o) ((o) == 3 || (o) == 4 || (o) == 6 || (o) == 7)
#define STRIP_ALONG(x, w, o) (STRIP_MIRROR(o) ? (w) - 1 - (x) : (x))
#define STRIP_LINE(y, h, o) (STRIP_FLIP(o) ? (h) - 1 - (y) : (y))
#define STRIP_WIDTH(w, h, o) ((o) >= 5 ? (h) : (w))
#define STRIP_HEIGHT(w, h, o) ((o) >= 5 ? (w) : (h))
#define STRIP_COLUMN(x, y, w, h, o) ((o) >= 5 ? STRIP_LINE(y, h, o) : STRIP_ALONG(x, w, o))
#define STRIP_ROW(x, y, w, h, o) ((o) >= 5 ? STRIP_ALONG(x, w, o) : STRIP_LINE(y, h, o))

#ifdef STRIP_COORDINATES
static int
strip_column(int x, int y, int w, int h, int o)
{
	return STRIP_COLUMN(x, y, w, h, o);
}

static int
strip_row(int x, int y, int w, int h, int o)
{
	return STRIP_ROW(x, y, w, h, o);
}

static int
strip_width(int w, int h, int o)
{
	return STRIP_WIDTH(w, h, o);
}

static int
strip_height(int w, int h, int o)
{
	return STRIP_HEIGHT(w, h, o);
}
#endif

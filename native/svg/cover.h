/* How much of each pixel is inside of an outline. This is exact for lines
 * between multiples of 1/256 of a pixel, except that the places where a line
 * leaves a row or a column are rounded to such multiples too. */
#pragma once
#include "edges.h"
#include "values.h"
#include "work.h"

enum {
	PLACE_BITS = 8,
	PLACES = 1 << PLACE_BITS,   /* per pixel, in both directions */
	FULL = 2 * PLACES * PLACES, /* the value of a pixel which is covered once */
	MOST_SIDE = 8192,
	MOST_CELLS = 1 << 16,
};

/* What changes while an outline is drawn */
typedef struct {
	/* Only cells in these columns and rows can differ from zero. */
	int left, top, right, bottom;
	Point start, now;           /* of this subpath, in pixels */
	int x, y;                   /* the same place as now */
} Drawn;

typedef struct {
	/* Rows with width + 2 cells. The outline adds to them how much more of a
	 * pixel is covered than of the one on its left. So the sum of all cells in
	 * a row up to a pixel is the value of the pixel. It is negative if the
	 * outline goes around it clockwise. The last two are not used. */
	uint32_t *cells;
	int width, height;
	int crisp;                  /* Pixels are covered if their middle is. */
	Work spent, most;           /* what the edges cost so far, and when to stop */
	Drawn drawn;
	Edges *kept;                /* where to put the lines instead of drawing them, or NULL */
} Cover;

/* Everything that a proof has to know. If the lines are only kept, there can be fewer cells. */
#define COVER(c) (object(c, sizeof(Cover)) && ((c)->kept == NULL || (object((c)->kept, sizeof(Edges)) && EDGES((c)->kept))) && COVER_SIDES(c) && \
	((c)->kept == NULL ? COVER_CELLS(c) : object((c)->cells, sizeof(uint32_t))))
#define COVER_SIDES(c) ((c)->width >= 1 && (c)->width <= MOST_SIDE && (c)->height >= 1 && (c)->height <= MOST_SIDE)
#define COVER_CELLS(c) (LAST_ROW(c) + (c)->width + 2 <= MOST_CELLS && object((c)->cells, sizeof(uint32_t) * (LAST_ROW(c) + (c)->width + 2)))
/* The same for a function that draws */
#define DRAWING(c) (object(c, sizeof(Cover)) && missing((c)->kept) && COVER_SIDES(c) && COVER_CELLS(c))
#define LAST_ROW(c) (((c)->height - 1) * ((c)->width + 2))
#define INSIDE(c) ((c)->drawn.left >= 0 && (c)->drawn.right <= (c)->width && (c)->drawn.top >= 0 && (c)->drawn.bottom <= (c)->height && \
	(c)->drawn.x >= -FAR && (c)->drawn.x <= FAR && (c)->drawn.y >= -FAR && (c)->drawn.y <= FAR)
/* Everything that changes while an outline is drawn. Nothing can follow this in writes(). */
#define COVER_STATE(c) (c)->drawn, (c)->spent, whole((c)->cells), heap; (c)->kept != NULL: bytes((c)->kept, sizeof(Edges))

static inline uint32_t *
row_of(const Cover *c, int row)
PROMISE(
	needs(DRAWING(c) && row >= 0 && row < c->height)
	writes()
	gives(within(c->cells, returned, c->cells + LAST_ROW(c)))
)
{
	return c->cells + row * (c->width + 2);
}

/* Begin an outline. All cells have to be zero. Only `drawn` gets new
 * values. */
void cover_begin(Cover *c)
PROMISE(needs(COVER(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
/* Back to the start of the subpath */
void cover_close(Cover *c)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
/* Close the last subpath, and begin another one. */
void cover_move(Cover *c, Point to)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
void cover_line(Cover *c, Point to)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
/* A line which isn't a part of a subpath. The sum of all of them has to be
 * closed. */
void cover_edge(Cover *c, Point from, Point to)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
/* Draw the lines that were kept in the rows from `top` on, and forget those which end there. */
void cover_kept(Cover *c, Edges *k, int top)
PROMISE(
	needs(DRAWING(c) && INSIDE(c) && object(k, sizeof(Edges)) && EDGES(k) && top >= 0 && top <= MOST_SIDE)
	writes(k->count, COVER_STATE(c))
	gives(INSIDE(c))
);
/* Curves with one or two controls */
void cover_quad(Cover *c, Point control, Point to)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));
void cover_cubic(Cover *c, Point control, Point other, Point to)
PROMISE(needs(COVER(c) && INSIDE(c)) writes(COVER_STATE(c)) gives(INSIDE(c)));

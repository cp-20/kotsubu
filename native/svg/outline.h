/* The outline of a shape, and the area of a line along it. */
#pragma once
#include "cover.h"
#include "path.h"

/* One of several cubic curves that make up an arc, but not the last one. There
 * is no corner at its end. */
enum { PATH_PART = PATH_CLOSE + 1 };

typedef struct {
	/* PATH_MOVE, PATH_LINE, PATH_QUAD, PATH_CUBIC, PATH_CLOSE or PATH_PART. They
	 * take 1, 1, 2, 3, 0 and 3 points. */
	uint8_t *steps;
	Point *points;
	int count, used;                /* how many steps and points there are, */
	int most_steps, most_points;    /* and how many fit */
	int failed;                     /* There wasn't enough memory. */
} Outline;

typedef struct {
	double left, top, right, bottom;
} Box;

static const Box nowhere = { 1e300, 1e300, -1e300, -1e300 };

static inline int
is_empty(const Box *b)
{
	return !(b->left <= b->right && b->top <= b->bottom);
}

static inline void
add_point(Box *b, Point p)
{
	b->left = p.x < b->left ? p.x : b->left;
	b->right = p.x > b->right ? p.x : b->right;
	b->top = p.y < b->top ? p.y : b->top;
	b->bottom = p.y > b->bottom ? p.y : b->bottom;
}

static inline void
add_box(Box *b, const Box *other)
{
	if (is_empty(other))
		return;
	add_point(b, (Point) { other->left, other->top });
	add_point(b, (Point) { other->right, other->bottom });
}

/* The box around a box that is moved */
Box move_box(const Transform *m, const Box *b);

/* Start with { 0 }, and free it with close_outline(). */
void outline_step(Outline *o, int kind, const Point *p);
/* Add the steps of a path up to its end, or up to the first mistake. */
void outline_path(Outline *o, Text d);
void outline_box(Outline *o, double x, double y, double w, double h, double rx, double ry);
void outline_ellipse(Outline *o, Point center, double rx, double ry);
void outline_move(Outline *o, const Transform *m);
void close_outline(Outline *o);
/* How many points a step takes */
static inline int
points_of(int kind)
{
	return kind == PATH_CLOSE ? 0 : kind == PATH_QUAD ? 2 : kind == PATH_CUBIC || kind == PATH_PART ? 3 : 1;
}
/* The smallest box around an outline that is moved */
Box outline_bounds(const Outline *o, const Transform *m);

/* ---- Walking along an outline in straight lines ---- */

enum { WALK_END, WALK_MOVE, WALK_LINE, WALK_CURVE, WALK_CLOSE };

typedef struct {
	const Outline *outline;
	int step, point;            /* the next ones */
	double precision;           /* Curves differ by less than 1/32 of this from their lines. */
	Point start, now;
	/* A curve as at^3 + bt^2 + ct + origin, how many of its lines are done, and
	 * how many there are. That is 0 after a straight line. */
	int line, lines;
	Point a, b, c, origin, end;
} Walk;

/* Returns the kind of the next line, and sets *to to its end. It is WALK_CURVE
 * if the line continues a curve, and WALK_CLOSE if it goes back to the start
 * of a subpath. */
int walk(Walk *w, Point *to);

double outline_length(const Outline *o, double precision);

/* ---- Lines with a width ---- */

typedef struct {
	double radius;              /* half of the width */
	int cap, join;
	double miter_limit;
	/* The lengths of dashes and gaps, in turns. There is an even number of
	 * them, or none for a line without gaps. */
	const double *dashes;
	int count;
	double offset;
} Stroke;

/* Add the area of a line along an outline. The place of its pixels is given by
 * a transform. */
void cover_stroke(Cover *c, const Outline *o, const Stroke *s, const Transform *m);
/* How far a line can reach away from its outline */
double stroke_reach(const Stroke *s);
/* Add an outline. */
void cover_outline(Cover *c, const Outline *o, const Transform *m);

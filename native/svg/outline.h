/* The outline of a shape, and the area of a line along it. */
#pragma once
#include "cover.h"
#include "path.h"

/* One of several cubic curves that make up an arc, but not the last one. There
 * is no corner at its end. */
enum { PATH_PART = PATH_CLOSE + 1 };

enum { MOST_POINTS = 1 << 24 };     /* of an outline, and most of its steps */

/* It starts as { 0 }, gets memory once, and is freed with close_outline(). */
typedef struct {
	/* PATH_MOVE, PATH_LINE, PATH_QUAD, PATH_CUBIC, PATH_CLOSE or PATH_PART. They
	 * take 1, 1, 2, 3, 0 and 3 points. */
	uint8_t *steps;
	Point *points;
	int count, used;            /* how many steps and points there are, */
	int most;                   /* and how many of each fit */
	int failed;                 /* There wasn't enough memory. */
} Outline;

/* What a proof has to know about an outline, and about a new one */
#define OUTLINE(o) (object(o, sizeof(Outline)) && OUTLINE_MEMORY(o))
#define NEW_OUTLINE(o) (object(o, sizeof(Outline)) && !(o)->steps && !(o)->points && !(o)->count && !(o)->used && !(o)->most)
/* The part that is true again after a function has given it memory */
#define OUTLINE_MEMORY(o) (FILLED(o) && ((o)->most ? \
	object((o)->steps, (o)->most) && object((o)->points, sizeof(Point) * (o)->most) : !(o)->steps && !(o)->points))
#define FILLED(o) ((o)->most >= 0 && (o)->most <= MOST_POINTS && \
	(o)->count >= 0 && (o)->count <= (o)->most && (o)->used >= 0 && (o)->used <= (o)->most)
/* The numbers of a step and of its first point, or of what comes after the end */
#define ON(o, step, point) ((step) >= 0 && (step) <= (o)->count && (point) >= 0 && (point) <= (o)->used)
/* What changes when steps are added. In writes(), nothing can follow this. */
#define OUTLINE_STATE(o) (o)->count, (o)->used, (o)->failed; (o)->most: whole((o)->steps); (o)->most: whole((o)->points)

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
Box move_box(const Transform *m, const Box *b)
PROMISE(needs(object(m, sizeof(Transform)) && object(b, sizeof(Box))) writes());

/* How many points a step takes */
#define POINTS_OF(kind) ((kind) == PATH_CLOSE ? 0 : (kind) == PATH_QUAD ? 2 : (kind) == PATH_CUBIC || (kind) == PATH_PART ? 3 : 1)
static inline int
points_of(int kind)
{
	return POINTS_OF(kind);
}

/* Give an outline room for so many steps, and for as many points. Returns
 * whether there was enough memory. */
int open_outline(Outline *o, int most)
PROMISE(
	needs(NEW_OUTLINE(o) && most > 0)
	writes(*o, heap)
	gives(OUTLINE_MEMORY(o))
);
void close_outline(Outline *o)
PROMISE(
	needs(OUTLINE(o))
	writes(*o, heap)
	frees(o->steps, o->points)
	gives(!o->steps && !o->points && !o->count && !o->used && !o->most && !o->failed)
);
/* Add a step. It gets lost if there is no room for it, and then the outline has
 * failed. */
void outline_step(Outline *o, int kind, const Point *p)
PROMISE(
	needs(OUTLINE(o) && (POINTS_OF(kind) == 0 || object(p, sizeof(Point) * POINTS_OF(kind))))
	writes(OUTLINE_STATE(o))
	gives(FILLED(o))
);
/* These open an outline and fill it. A path ends at the first mistake. */
void outline_path(Outline *o, Text d)
PROMISE(
	needs(NEW_OUTLINE(o) && d.length <= MOST_TEXT && d.at <= d.length && object(d.data, d.length))
	writes(*o, heap)
	gives(OUTLINE_MEMORY(o))
);
/* Lines through a list of points */
void outline_points(Outline *o, Text list, int closed)
PROMISE(
	needs(NEW_OUTLINE(o) && list.length <= MOST_TEXT && list.at <= list.length && object(list.data, list.length))
	writes(*o, heap)
	gives(OUTLINE_MEMORY(o))
);
void outline_box(Outline *o, double x, double y, double w, double h, double rx, double ry)
PROMISE(needs(NEW_OUTLINE(o)) writes(*o, heap) gives(OUTLINE_MEMORY(o)));
void outline_ellipse(Outline *o, Point center, double rx, double ry)
PROMISE(needs(NEW_OUTLINE(o)) writes(*o, heap) gives(OUTLINE_MEMORY(o)));
void outline_move(Outline *o, const Transform *m)
PROMISE(needs(OUTLINE(o) && object(m, sizeof(Transform))) writes((o)->most: whole(o->points)));
/* The smallest box around an outline that is moved */
Box outline_bounds(const Outline *o, const Transform *m)
PROMISE(needs(OUTLINE(o) && object(m, sizeof(Transform))) writes());

/* ---- Walking along an outline in straight lines ---- */

enum { WALK_END, WALK_MOVE, WALK_LINE, WALK_CURVE, WALK_CLOSE };
enum { MOST_LINES = 1000 };         /* for one curve */

typedef struct {
	const Outline *outline;
	double precision;           /* Curves differ by less than 1/32 of this from their lines. */
	/* The rest changes on the way. */
	int step, point;            /* the next ones */
	Point start, now;
	/* A curve as at^3 + bt^2 + ct + origin, how many of its lines are done, and
	 * how many there are. That is 0 after a straight line. */
	int line, lines;
	Point a, b, c, origin, end;
} Walk;

/* What a proof has to know about a walk, and what changes in one */
#define WALK(w) (object(w, sizeof(Walk)) && OUTLINE((w)->outline) && WALKING(w))
#define WALKING(w) (ON((w)->outline, (w)->step, (w)->point) && \
	(w)->line >= 0 && (w)->line <= (w)->lines && (w)->lines <= MOST_LINES)
#define WALK_STATE(w) (w)->step, (w)->point, (w)->start, (w)->now, (w)->line, (w)->lines, \
	(w)->a, (w)->b, (w)->c, (w)->origin, (w)->end
/* It ends: there is another step, or another line of the same curve. In
 * lessens(), these numbers get smaller. */
#define WALKS_ON(w) (returned == WALK_END || (w)->step > before((w)->step) || \
	((w)->step == before((w)->step) && (w)->lines == before((w)->lines) && (w)->line > before((w)->line)))
#define WALK_LEFT(w) (w)->outline->count - (w)->step, (w)->lines - (w)->line
/* In keeps(), that a loop goes on like this */
#define WALKED_SINCE(w) ((w)->step > entered((w)->step) || \
	((w)->step == entered((w)->step) && (w)->lines == entered((w)->lines) && (w)->line >= entered((w)->line)))
/* The kind of a line. After a move, a subpath starts with the next step. */
#define WALK_KIND(w, kind) ((kind) >= WALK_END && (kind) <= WALK_CLOSE && ((kind) != WALK_MOVE || (w)->line == (w)->lines))

/* Returns the kind of the next line, and sets *to to its end. It is WALK_CURVE
 * if the line continues a curve, and WALK_CLOSE if it goes back to the start
 * of a subpath. */
int walk(Walk *w, Point *to)
PROMISE(
	needs(WALK(w) && object(to, sizeof(Point)))
	writes(WALK_STATE(w), *to)
	gives(WALKING(w) && WALKS_ON(w) && WALK_KIND(w, returned))
);

double outline_length(const Outline *o, double precision, Work *left)
PROMISE(needs(OUTLINE(o) && object(left, sizeof(Work))) writes(*left));

/* ---- Lines with a width ---- */

enum { MOST_DASHES = 256 };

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

/* What a proof has to know about it */
#define STROKE(s) (object(s, sizeof(Stroke)) && (s)->count >= 0 && (s)->count <= MOST_DASHES && \
	((s)->count == 0 || object((s)->dashes, sizeof(double) * (s)->count)))

/* Add the area of a line along an outline. The place of its pixels is given by
 * a transform. */
void cover_stroke(Cover *c, const Outline *o, const Stroke *s, const Transform *m)
PROMISE(
	needs(COVER(c) && OUTLINE(o) && STROKE(s) && object(m, sizeof(Transform)))
	writes(COVER_STATE(c))
	gives(INSIDE(c))
);
/* How far a line can reach away from its outline */
double stroke_reach(const Stroke *s)
PROMISE(needs(object(s, sizeof(Stroke))) writes());
/* Add an outline. */
void cover_outline(Cover *c, const Outline *o, const Transform *m)
PROMISE(
	needs(COVER(c) && OUTLINE(o) && object(m, sizeof(Transform)))
	writes(COVER_STATE(c))
	gives(INSIDE(c))
);

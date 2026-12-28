#include "outline.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "style.h"
#include "../simd.h"

/* ---- Outlines ---- */

/* Move everything to larger blocks. Without memory for them, the outline is
 * empty afterwards. Proof: object-bits 7 */
static int
grow_outline(Outline *o, int most)
PROMISE(
	needs(OUTLINE(o) && most > 0 && most >= o->most)
	writes(*o, heap)
	frees(o->steps, o->points)
	gives(OUTLINE_MEMORY(o) && (returned ? o->most == most : o->most == 0))
)
{
	uint8_t *steps = most <= MOST_POINTS ? realloc(o->steps, (size_t) most) : NULL;
	Point *points = steps ? realloc(o->points, sizeof(Point) * (size_t) most) : NULL;
	if (!points) {
		free(steps ? steps : o->steps);
		free(o->points);
		*o = (Outline) { .failed = 1 };
		return 0;
	}
	o->steps = steps;
	o->points = points;
	o->most = most;
	return 1;
}

int
open_outline(Outline *o, int most)
{
	return grow_outline(o, most);
}

void
close_outline(Outline *o)
{
	free(o->steps);
	free(o->points);
	*o = (Outline) { 0 };
}

void
outline_step(Outline *o, int kind, const Point *p)
{
	const int n = points_of(kind);
	if (o->count == o->most || o->used > o->most - n) {
		o->failed = 1;
		return;
	}
	o->steps[o->count++] = (uint8_t) kind;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(o->points))
		o->points[o->used + i] = p[i];
	o->used += n;
}

/* What is known between two steps of a path */
typedef struct {
	Path path;
	Point start;                /* of this subpath */
	int closed;
} Steps;

#define STEPS(s) (object(s, sizeof(Steps)) && READS(s) && (s)->path.text.length <= MOST_TEXT && \
	object((s)->path.text.data, (s)->path.text.length))
#define READS(s) ((s)->path.text.at <= (s)->path.text.length && (s)->path.pieces >= 0 && (s)->path.pieces <= 8)
#define STEPS_STATE(s) PATH_STATE(&(s)->path), (s)->start, (s)->closed

/* Add steps of a path as long as there is room for them. Returns whether there
 * can be more. */
static int
add_steps(Outline *o, Steps *s)
PROMISE(
	needs(OUTLINE(o) && STEPS(s))
	writes(STEPS_STATE(s), OUTLINE_STATE(o))
	gives(FILLED(o) && READS(s))
)
{
	Point p[3];
	/* A subpath may need a start in front of its first step. */
	while (o->count <= o->most - 2 && o->used <= o->most - 4)
	LOOP(
		writes(whole(p), STEPS_STATE(s), OUTLINE_STATE(o))
		keeps(FILLED(o) && READS(s))
		lessens(REST(&s->path.text), s->path.pieces)
	)
	{
		const int kind = path_step(&s->path, p);
		if (kind <= PATH_END)
			return 0;
		/* After it has been closed, a subpath can go on from its start. */
		if (kind == PATH_MOVE)
			s->start = p[0];
		else if (s->closed)
			outline_step(o, PATH_MOVE, &s->start);
		s->closed = kind == PATH_CLOSE;
		outline_step(o, s->path.pieces ? PATH_PART : kind, p);
	}
	return 1;
}

/* The same with more room. Proof: object-bits 8 */
static int
fill_outline(Outline *o, Steps *s, int most)
PROMISE(
	needs(OUTLINE(o) && STEPS(s) && most > 0 && most >= o->most)
	writes(*o, heap, STEPS_STATE(s))
	frees(o->steps, o->points)
	gives(OUTLINE_MEMORY(o) && READS(s) && (!returned || o->most == most))
)
{
	return grow_outline(o, most) && add_steps(o, s);
}

/* Proof: object-bits 8 */
void
outline_path(Outline *o, Text d)
{
	Steps s = { .path.text = d };
	/* Nearly every path fits into this. An arc can have twice as many points as
	 * characters, and nothing has more. Since most of them get the same size, the
	 * next one uses memory that is still in the cache. */
	const int most = ((int) REST(&d) / 4 + 16 + 1023) & ~1023;
	if (fill_outline(o, &s, most) && fill_outline(o, &s, 2 * most) && fill_outline(o, &s, 4 * most) && fill_outline(o, &s, 8 * most))
		o->failed = 1;
}

void
outline_points(Outline *o, Text list, int closed)
{
	Point at;
	/* A number takes a character, and another one separates it from the next. */
	open_outline(o, (int) REST(&list) / 4 + 2);
	while (read_item(&list, &at.x) && read_item(&list, &at.y))
	LOOP(
		writes(at, list.at, OUTLINE_STATE(o))
		keeps(READING(&list) && FILLED(o))
		lessens(REST(&list))
	)
		outline_step(o, o->count ? PATH_LINE : PATH_MOVE, &at);
	if (closed && o->count > 1)
		outline_step(o, PATH_CLOSE, NULL);
}

void
outline_box(Outline *o, double x, double y, double w, double h, double rx, double ry)
{
	rx = fmin(rx, w / 2);
	ry = fmin(ry, h / 2);
	if (!(rx > 0 && ry > 0))
		rx = ry = 0;
	/* The controls of a quarter of a circle are this far away from its ends. */
	const double kx = rx * 0.55228475, ky = ry * 0.55228475;
	const double r = x + w, b = y + h;
	const Point corners[4][4] = {
		{ { r - rx, y }, { r - rx + kx, y }, { r, y + ry - ky }, { r, y + ry } },
		{ { r, b - ry }, { r, b - ry + ky }, { r - rx + kx, b }, { r - rx, b } },
		{ { x + rx, b }, { x + rx - kx, b }, { x, b - ry + ky }, { x, b - ry } },
		{ { x, y + ry }, { x, y + ry - ky }, { x + rx - kx, y }, { x + rx, y } },
	};
	const int round = rx > 0;
	open_outline(o, 17);
	/* The start matters for dashes. */
	outline_step(o, PATH_MOVE, round ? &corners[3][3] : &corners[3][0]);
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, OUTLINE_STATE(o)) keeps(i >= 0 && i <= 4 && FILLED(o)) lessens(4 - i))
	{
		if (round || i < 3)
			outline_step(o, PATH_LINE, corners[i]);
		if (round)
			outline_step(o, PATH_CUBIC, &corners[i][1]);
	}
	outline_step(o, PATH_CLOSE, NULL);
}

void
outline_ellipse(Outline *o, Point center, double rx, double ry)
{
	/* Eight parts. Their controls are 4/3 tan(45 / 4 degrees) away from the ends. */
	const double k = 0.265216489839544, h = M_SQRT1_2;
	const Point ends[9] = { { 1, 0 }, { h, h }, { 0, 1 }, { -h, h }, { -1, 0 }, { -h, -h }, { 0, -1 }, { h, -h }, { 1, 0 } };
	const Point start = { center.x + rx, center.y };
	open_outline(o, 25);
	outline_step(o, PATH_MOVE, &start);
	for (int i = 0; i < 8; i++)
	LOOP(writes(i, OUTLINE_STATE(o)) keeps(i >= 0 && i <= 8 && FILLED(o)) lessens(8 - i))
	{
		const Point u = ends[i], v = ends[i + 1];
		const Point p[3] = {
			{ center.x + rx * (u.x - k * u.y), center.y + ry * (u.y + k * u.x) },
			{ center.x + rx * (v.x + k * v.y), center.y + ry * (v.y - k * v.x) },
			{ center.x + rx * v.x, center.y + ry * v.y },
		};
		outline_step(o, i & 1 ? PATH_CUBIC : PATH_PART, p);
	}
	outline_step(o, PATH_CLOSE, NULL);
}

void
outline_move(Outline *o, const Transform *m)
{
	for (int i = 0; i < o->used; i++)
	LOOP(
		writes(i; o->most: whole(o->points))
		keeps(i >= 0 && i <= o->used)
		lessens(o->used - i)
	)
		o->points[i] = apply(m, o->points[i]);
}

Box
move_box(const Transform *m, const Box *b)
{
	Box box = nowhere;
	if (is_empty(b))
		return box;
	add_point(&box, apply(m, (Point) { b->left, b->top }));
	add_point(&box, apply(m, (Point) { b->right, b->top }));
	add_point(&box, apply(m, (Point) { b->left, b->bottom }));
	add_point(&box, apply(m, (Point) { b->right, b->bottom }));
	return box;
}

/* The least and the most of a curve between its ends, in one direction */
static void
curve_range(double p0, double p1, double p2, double p3, double *low, double *high)
PROMISE(needs(object(low, sizeof(double)) && object(high, sizeof(double))) writes(*low, *high))
{
	/* The derivative is 3 (a t^2 + 2 b t + c). */
	const double a = p3 - p0 + 3 * (p1 - p2), b = p0 - 2 * p1 + p2, c = p1 - p0;
	double t[2] = { -1, -1 };
	const double root = b * b - a * c;
	if (root >= 0) {
		/* Also for a derivative that is nearly a line */
		const double q = -(b + (b < 0 ? -sqrt(root) : sqrt(root)));
		t[0] = q / a;
		t[1] = c / q;
	}
	for (int i = 0; i < 2; i++)
	COUNTS(i, 2, *low, *high)
	{
		if (!(t[i] > 0 && t[i] < 1))
			continue;
		const double s = 1 - t[i];
		const double v = s * s * s * p0 + 3 * s * s * t[i] * p1 + 3 * s * t[i] * t[i] * p2 + t[i] * t[i] * t[i] * p3;
		*low = fmin(*low, v);
		*high = fmax(*high, v);
	}
}

/* Two numbers: a point, or the upper left or the lower right corner of a box */
INLINE vec
pair_at(const double *p)
{
	return wasm_v128_load(p);
}

/* A place after it is moved, as apply() does it. The columns of the transform
 * are across, down and away. */
INLINE vec
place_of(const Point *p, vec across, vec down, vec away)
PROMISE(needs(object(p, sizeof(Point))) writes())
{
	const vec x = wasm_f64x2_mul(across, wasm_f64x2_splat(p->x)), y = wasm_f64x2_mul(down, wasm_f64x2_splat(p->y));
	return wasm_f64x2_add(wasm_f64x2_add(x, y), away);
}

/* Add the parts of a curve that are outside of the box of its ends. These are its
 * ends and its controls, which are the same place for a quadratic curve. Rare, so
 * it's apart from the others. */
STEP void
add_curve(Box *box, const Point p[4], int quadratic)
PROMISE(needs(object(box, sizeof(Box)) && object(p, 4 * sizeof(Point))) writes(*box))
{
	const Point from = p[0], a = p[1], b = p[2], to = p[3];
	/* The same curve as a cubic one */
	const Point c1 = quadratic ? (Point) { (from.x + 2 * a.x) / 3, (from.y + 2 * a.y) / 3 } : a;
	const Point c2 = quadratic ? (Point) { (to.x + 2 * a.x) / 3, (to.y + 2 * a.y) / 3 } : b;
	if (fmin(c1.x, c2.x) < box->left || fmax(c1.x, c2.x) > box->right)
		curve_range(from.x, c1.x, c2.x, to.x, &box->left, &box->right);
	if (fmin(c1.y, c2.y) < box->top || fmax(c1.y, c2.y) > box->bottom)
		curve_range(from.y, c1.y, c2.y, to.y, &box->top, &box->bottom);
}

/* The next step of an outline with its points after they are moved. Returns its
 * kind, or -1 at the end. */
static int
next_step(const Outline *o, const Transform *m, int *step, int *point, Point p[3])
PROMISE(
	needs(OUTLINE(o) && object(m, sizeof(Transform)) && object(p, 3 * sizeof(Point)))
	needs(object(step, sizeof(int)) && object(point, sizeof(int)) && ON(o, *step, *point))
	writes(*step, *point, whole(p))
	gives(ON(o, *step, *point) && returned >= -1 && returned <= UINT8_MAX && (returned < 0 || *step > before(*step)))
)
{
	if (*step >= o->count)
		return -1;
	const int kind = o->steps[*step], n = points_of(kind);
	if (n > o->used - *point)
		return -1;
	if (!m->b && !m->c)
		for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(p))
			p[i] = (Point) { m->a * o->points[*point + i].x + m->e, m->d * o->points[*point + i].y + m->f };
	else
		for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(p))
			p[i] = apply(m, o->points[*point + i]);
	*step += 1;
	*point += n;
	return kind;
}

Box
outline_bounds(const Outline *o, const Transform *m)
{
	const vec across = pair_at(&m->a), down = pair_at(&m->c), away = pair_at(&m->e);
#define MOVED(i) place_of(o->points + (i), across, down, away)
	/* The corners of the box around the steps so far. A place that is no number
	 * doesn't change them. */
	vec low = wasm_f64x2_const_splat(1e300), high = wasm_f64x2_const_splat(-1e300);
#define ADD(p) (low = wasm_f64x2_pmin(low, p), high = wasm_f64x2_pmax(high, p))
	/* Of this subpath, and whether there is a line in it */
	vec start = wasm_f64x2_const_splat(0), now = start;
	int drawn = 0, point = 0;
	Box box;
	for (int step = 0; step < o->count; step++)
	LOOP(
		writes(step, point, drawn, low, high, start, now, box)
		keeps(ON(o, step, point))
		lessens(o->count - step)
	)
	{
		const int kind = o->steps[step], n = points_of(kind);
		if (n > o->used - point)
			break;
		if (kind == PATH_MOVE) {
			start = now = MOVED(point);
			drawn = 0;
			point++;
			continue;
		}
		if (!drawn)
			ADD(now);
		drawn = 1;
		if (kind == PATH_CLOSE) {
			now = start;
			continue;
		}
		const vec end = MOVED(point + n - 1);
		ADD(end);
		if (n > 1) {
			const vec a = MOVED(point), b = n == 2 ? a : MOVED(point + 1);
			/* Curves are inside of the box of their controls. */
			const vec below = wasm_v128_or(wasm_f64x2_lt(a, low), wasm_f64x2_lt(b, low));
			const vec above = wasm_v128_or(wasm_f64x2_lt(high, a), wasm_f64x2_lt(high, b));
			if (wasm_v128_any_true(wasm_v128_or(below, above))) {
				Point p[4];
				wasm_v128_store(&p[0], now);
				wasm_v128_store(&p[1], a);
				wasm_v128_store(&p[2], b);
				wasm_v128_store(&p[3], end);
				wasm_v128_store(&box.left, low);
				wasm_v128_store(&box.right, high);
				add_curve(&box, p, n == 2);
				low = pair_at(&box.left);
				high = pair_at(&box.right);
			}
		}
		now = end;
		point += n;
	}
#undef MOVED
#undef ADD
	wasm_v128_store(&box.left, low);
	wasm_v128_store(&box.right, high);
	return box;
}

static void
cover_step(Cover *c, int kind, const Point *p)
PROMISE(
	needs(COVER(c) && INSIDE(c) && object(p, 3 * sizeof(Point)))
	writes(COVER_STATE(c))
	gives(INSIDE(c))
)
{
	if (kind == PATH_MOVE)
		cover_move(c, p[0]);
	else if (kind == PATH_LINE)
		cover_line(c, p[0]);
	else if (kind == PATH_QUAD)
		cover_quad(c, p[0], p[1]);
	else if (kind == PATH_CLOSE)
		cover_close(c);
	else
		cover_cubic(c, p[0], p[1], p[2]);
}

void
cover_outline(Cover *c, const Outline *o, const Transform *m)
{
	Point p[3];
	int step = 0, point = 0, kind;
	cover_begin(c);
	while (c->spent < c->most && (kind = next_step(o, m, &step, &point, p)) >= 0)
	LOOP(
		writes(kind, step, point, whole(p), COVER_STATE(c))
		keeps(ON(o, step, point) && INSIDE(c))
		lessens(o->count - step)
	)
		cover_step(c, kind, p);
	cover_close(c);
}

/* ---- Walking ---- */

/* How many lines a curve with this second derivative needs. See cover_quad(). */
static int
lines_for(Point second, double precision)
PROMISE(needs(1) writes() gives(returned >= 1 && returned <= MOST_LINES))
{
	const double v = (second.x * second.x + second.y * second.y) * (64 / (precision * precision));
	return v < 1e12 ? 1 + limited(sqrt(sqrt(v)), MOST_LINES - 1) : MOST_LINES;
}

/* A place on the curve of a walk, with t from 0 to 1 */
static Point
place_on(const Walk *w, double t)
PROMISE(needs(object(w, sizeof(Walk))) writes())
{
	return (Point) {
		((w->a.x * t + w->b.x) * t + w->c.x) * t + w->origin.x,
		((w->a.y * t + w->b.y) * t + w->c.y) * t + w->origin.y,
	};
}

/* Prepare the curve from one point through controls to another one. */
static void
begin_curve(Walk *w, Point from, const Point *p, int n)
PROMISE(
	needs(object(w, sizeof(Walk)) && (n == 2 || n == 3) && object(p, sizeof(Point) * n))
	writes(w->a, w->b, w->c, w->origin, w->end, w->line, w->lines)
	gives(w->line == 0 && w->lines >= 1 && w->lines <= MOST_LINES)
)
{
	Point a = { 0, 0 }, b, c, second;
	if (n == 2) {
		c = (Point) { 2 * (p[0].x - from.x), 2 * (p[0].y - from.y) };
		b = (Point) { p[1].x - from.x - c.x, p[1].y - from.y - c.y };
		second = b;
	} else {
		c = (Point) { 3 * (p[0].x - from.x), 3 * (p[0].y - from.y) };
		b = (Point) { 3 * (p[1].x - p[0].x) - c.x, 3 * (p[1].y - p[0].y) - c.y };
		a = (Point) { p[2].x - from.x - c.x - b.x, p[2].y - from.y - c.y - b.y };
		/* The second derivative is largest at one of the ends. */
		const Point last = { 3 * a.x + b.x, 3 * a.y + b.y };
		second = b.x * b.x + b.y * b.y > last.x * last.x + last.y * last.y ? b : last;
	}
	w->a = a;
	w->b = b;
	w->c = c;
	w->origin = from;
	w->end = p[n - 1];
	w->line = 0;
	w->lines = lines_for(second, w->precision);
}

/* The next line of a curve */
static int
walk_curve(Walk *w, Point *to)
{
	w->line++;
	*to = w->now = w->line == w->lines ? w->end : place_on(w, (double) w->line / w->lines);
	return w->line > 1 ? WALK_CURVE : WALK_LINE;
}

int
walk(Walk *w, Point *to)
{
	const Outline *o = w->outline;
	if (w->line < w->lines)
		return walk_curve(w, to);
	if (w->step >= o->count)
		return WALK_END;
	const int kind = o->steps[w->step], n = points_of(kind);
	if (o->used - w->point < n)
		return WALK_END;
	const Point *p = &o->points[w->point];
	w->step++;
	w->point += n;
	w->line = w->lines = 0;
	if (kind == PATH_CLOSE) {
		*to = w->now = w->start;
		return WALK_CLOSE;
	}
	if (n == 1) {
		*to = w->now = p[0];
		if (kind != PATH_MOVE)
			return WALK_LINE;
		w->start = p[0];
		return WALK_MOVE;
	}
	begin_curve(w, w->now, p, n);
	return walk_curve(w, to);
}

static double
distance(Point a, Point b)
{
	return hypot(b.x - a.x, b.y - a.y);
}

double
outline_length(const Outline *o, double precision, Work *left)
{
	Walk w = { .outline = o, .precision = precision };
	double length = 0;
	while (spend(left, PRICE_STEP))
	LOOP(writes(WALK_STATE(&w), length, *left) keeps(WALKING(&w)) lessens(WALK_LEFT(&w)))
	{
		const Point from = w.now;
		Point to;
		const int kind = walk(&w, &to);
		if (kind == WALK_END)
			break;
		if (kind != WALK_MOVE)
			length += distance(from, to);
	}
	return length;
}

/* ---- Lines with a width ---- */

/* A part of a line that is straight */
typedef struct {
	Point from, to;
	Point way;                  /* its direction, with a length of 1 */
	double length;
	Point side[2];              /* where its edges start, on the left and on the right */
	double taken[2];            /* how much shorter each edge is because of one corner */
} Straight;

/* What is known about a line while it is drawn */
typedef struct {
	int cap, closed;
	int count;                  /* of its straight parts, where 2 stands for more too */
	Straight now, first;
	Point ends[2];              /* of the first one, if this is closed */
} Line;

typedef struct {
	Cover *cover;
	const Transform *place;
	const Stroke *stroke;
	double radius;
	double smooth;              /* Turns with a larger cosine than this don't need more lines. */
	Line line;
} Pen;

#define PEN(p) (object(p, sizeof(Pen)) && COVER((p)->cover) && INSIDE((p)->cover) && object((p)->place, sizeof(Transform)))
#define PEN_STATE(p) (p)->line

/* An edge on the left (0) or on the right (1) of a line. The left one goes
 * forward, and the right one back. */
static void
draw_edge(Pen *pen, int right, Point from, Point to)
PROMISE(needs(PEN(pen)) writes(COVER_STATE(pen->cover)) gives(INSIDE(pen->cover)))
{
	const Point a = apply(pen->place, from), b = apply(pen->place, to);
	cover_edge(pen->cover, right ? b : a, right ? a : b);
}

/* A place next to a point, on its left (0) or on its right (1) */
static Point
beside(const Pen *pen, Point p, Point way, int right)
{
	const double r = right ? -pen->radius : pen->radius;
	return (Point) { p.x + r * way.y, p.y - r * way.x };
}

static inline Point
opposite(Point way)
{
	return (Point) { -way.x, -way.y };
}

/* The part of a circle around p, from the left of a direction to the left of
 * another one. It is at most a half. */
static void
turn_left(Pen *pen, Point p, Point from, Point to)
PROMISE(needs(PEN(pen)) writes(COVER_STATE(pen->cover)) gives(INSIDE(pen->cover)))
{
	double cosine = from.x * to.x + from.y * to.y, sine = from.x * to.y - from.y * to.x;
	int pieces = 1;
	if (cosine < -0.9999) {
		cosine = -1;
		sine = 0;
	}
	for (; pieces < 256 && cosine < pen->smooth; pieces *= 2)
	LOOP(writes(pieces, cosine, sine) keeps(pieces >= 1 && pieces < 512) lessens(512 - pieces))
	{
		const double half = sqrt(fmax(0, (1 + cosine) / 2));
		sine = sqrt(fmax(0, (1 - cosine) / 2));
		cosine = half;
	}
	Point way = from, at = beside(pen, p, way, 0);
	for (int i = 1; i <= pieces; i++)
	LOOP(
		writes(i, way, at, COVER_STATE(pen->cover))
		keeps(i >= 1 && i <= pieces + 1 && INSIDE(pen->cover))
		lessens(pieces + 1 - i)
	)
	{
		way = i == pieces ? to : (Point) { way.x * cosine - way.y * sine, way.x * sine + way.y * cosine };
		const Point next = beside(pen, p, way, 0);
		draw_edge(pen, 0, at, next);
		at = next;
	}
}

/* How the last part of a line and the next one meet */
typedef struct {
	int outer;                  /* the side of the turn where their edges are apart */
	int sharp;                  /* There, the edges go on to where they meet. */
	int near;                   /* On the other side, both are long enough to meet. */
	double ahead;               /* how far away from the corner they meet */
	Point meet[2];
	Point ends[2], starts[2];   /* of the edges next to the corner, if they don't meet */
} Corner;

static Corner
find_corner(const Pen *pen, const Straight *next, int join)
PROMISE(
	needs(object(pen, sizeof(Pen)) && object(pen->stroke, sizeof(Stroke)) && object(next, sizeof(Straight)))
	writes()
	gives(returned.outer == 0 || returned.outer == 1)
)
{
	const Straight *a = &pen->line.now, *b = next;
	const Point p = a->to;
	const double cosine = a->way.x * b->way.x + a->way.y * b->way.y;
	const double sine = a->way.x * b->way.y - a->way.y * b->way.x;
	const double limit = pen->stroke->miter_limit;
	Corner c = { .outer = sine < 0, .ahead = pen->radius * fabs(sine) / (1 + cosine) };
	for (int i = 0; i < 2; i++)
	COUNTS(i, 2, bytes(c.meet, sizeof(c.meet)), bytes(c.ends, sizeof(c.ends)), bytes(c.starts, sizeof(c.starts)))
	{
		const double more = i == c.outer ? c.ahead : -c.ahead;
		c.ends[i] = beside(pen, p, a->way, i);
		c.starts[i] = beside(pen, p, b->way, i);
		c.meet[i] = (Point) { c.ends[i].x + more * a->way.x, c.ends[i].y + more * a->way.y };
	}
	c.sharp = cosine > pen->smooth || (join <= JOIN_CLIP && (1 + cosine) * limit * limit >= 2);
	c.near = c.ahead <= a->length - a->taken[!c.outer] && c.ahead <= b->length - b->taken[!c.outer];
	if (join == JOIN_CLIP) {
		const double half = sqrt(fmax(0, (1 + cosine) / 2)), across = sqrt(fmax(0, (1 - cosine) / 2));
		const double more = pen->radius * (limit - half) / across;
		if (more > 0) {
			Point *end = &c.ends[c.outer], *start = &c.starts[c.outer];
			*end = (Point) { end->x + more * a->way.x, end->y + more * a->way.y };
			*start = (Point) { start->x - more * b->way.x, start->y - more * b->way.y };
		}
	}
	return c;
}

/* Connect the last part of a line and the next one. Sets where the edges of
 * the last one end, and where those of the next one start. */
static void
join_parts(Pen *pen, Straight *next, int curve, Point ends[2])
PROMISE(
	needs(PEN(pen) && object(pen->stroke, sizeof(Stroke)) && object(next, sizeof(Straight)) && object(ends, 2 * sizeof(Point)))
	writes(bytes(next->side, sizeof(next->side)), bytes(next->taken, sizeof(next->taken)), whole(ends), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover))
)
{
	const int join = curve ? JOIN_ROUND : pen->stroke->join;
	const Corner c = find_corner(pen, next, join);
	const int outer = c.outer, inner = !outer;
	const Point p = pen->line.now.to, a = pen->line.now.way, b = next->way;
	ends[0] = c.ends[0];
	ends[1] = c.ends[1];
	next->side[0] = c.starts[0];
	next->side[1] = c.starts[1];
	if (c.sharp)
		ends[outer] = next->side[outer] = c.meet[outer];
	else if (join == JOIN_ROUND)
		/* On the right, it is the same turn in the other direction. */
		turn_left(pen, p, outer ? opposite(b) : a, outer ? opposite(a) : b);
	else
		draw_edge(pen, outer, ends[outer], next->side[outer]);
	if (c.near) {
		ends[inner] = next->side[inner] = c.meet[inner];
		next->taken[inner] = c.ahead;
	} else {
		/* Go through the corner itself, so that both parts are complete. */
		draw_edge(pen, inner, ends[inner], p);
		draw_edge(pen, inner, p, next->side[inner]);
	}
}

/* Both edges of a part */
static void
draw_straight(Pen *pen, const Straight *s, const Point ends[2])
{
	draw_edge(pen, 0, s->side[0], ends[0]);
	draw_edge(pen, 1, s->side[1], ends[1]);
}

/* The end of a line in this direction */
static void
draw_cap(Pen *pen, Point p, Point way)
PROMISE(needs(PEN(pen)) writes(COVER_STATE(pen->cover)) gives(INSIDE(pen->cover)))
{
	if (pen->line.cap == CAP_ROUND) {
		turn_left(pen, p, way, opposite(way));
		return;
	}
	const Point left = beside(pen, p, way, 0), right = beside(pen, p, way, 1);
	if (pen->line.cap == CAP_BUTT) {
		draw_edge(pen, 0, left, right);
		return;
	}
	const Point ahead = { p.x + pen->radius * way.x, p.y + pen->radius * way.y };
	const Point a = beside(pen, ahead, way, 0), b = beside(pen, ahead, way, 1);
	draw_edge(pen, 0, left, a);
	draw_edge(pen, 0, a, b);
	draw_edge(pen, 0, b, right);
}

static void
begin_line(Pen *pen, int closed, int cap)
{
	pen->line.count = 0;
	pen->line.closed = closed;
	pen->line.cap = cap;
}

static void
continue_line(Pen *pen, Point from, Point to, int curve)
PROMISE(needs(PEN(pen) && STROKE(pen->stroke)) writes(PEN_STATE(pen), COVER_STATE(pen->cover)) gives(INSIDE(pen->cover)))
{
	const double length = distance(from, to);
	if (!(length > 1e-9 * pen->radius) || !(length > 1e-12))
		return;
	Straight next = { from, to, { (to.x - from.x) / length, (to.y - from.y) / length }, length, { { 0, 0 } }, { 0, 0 } };
	if (!pen->line.count) {
		next.side[0] = beside(pen, from, next.way, 0);
		next.side[1] = beside(pen, from, next.way, 1);
		pen->line.first = next;
	} else {
		Point ends[2];
		join_parts(pen, &next, curve, ends);
		if (pen->line.count == 1 && pen->line.closed) {
			/* It isn't known yet where its edges start. */
			pen->line.ends[0] = ends[0];
			pen->line.ends[1] = ends[1];
			pen->line.first.taken[0] = next.taken[0];
			pen->line.first.taken[1] = next.taken[1];
		} else {
			draw_straight(pen, &pen->line.now, ends);
		}
	}
	pen->line.now = next;
	pen->line.count = pen->line.count ? 2 : 1;
}

/* `way` is for a line without a length. */
static void
end_line(Pen *pen, Point p, Point way)
PROMISE(needs(PEN(pen) && STROKE(pen->stroke)) writes(PEN_STATE(pen), COVER_STATE(pen->cover)) gives(INSIDE(pen->cover)))
{
	if (!pen->line.count) {
		if (pen->line.cap != CAP_BUTT) {
			draw_cap(pen, p, way);
			draw_cap(pen, p, opposite(way));
		}
		return;
	}
	Straight first = pen->line.first;
	Point ends[2];
	if (pen->line.closed && pen->line.count > 1) {
		join_parts(pen, &first, 0, ends);
		draw_straight(pen, &pen->line.now, ends);
		draw_straight(pen, &first, pen->line.ends);
		return;
	}
	const Straight *now = &pen->line.now;
	ends[0] = beside(pen, now->to, now->way, 0);
	ends[1] = beside(pen, now->to, now->way, 1);
	draw_straight(pen, now, ends);
	draw_cap(pen, now->to, now->way);
	draw_cap(pen, first.from, opposite(first.way));
}

/* Too many dashes look like a line without gaps, and take too long. */
enum { MOST_PIECES = 100000 };

/* The state of dashes along one subpath */
typedef struct {
	int index;                  /* An even one is a dash. */
	double left;                /* of this dash or gap */
	int drawing;
	int rest;                   /* There aren't more dashes and gaps than this. */
} Dashes;

#define DASHES(d, s) ((d)->index >= 0 && (d)->index < (s)->count && (d)->rest >= 0)

/* Go on with dashes from one point to another one. Stop at the end of the
 * first dash if it is the `last` one, and return 1. */
static int
dash_to(Pen *pen, Dashes *d, Point from, Point to, int curve, int last)
PROMISE(
	needs(PEN(pen) && STROKE(pen->stroke) && object(d, sizeof(Dashes)) && DASHES(d, pen->stroke))
	writes(*d, PEN_STATE(pen), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover) && DASHES(d, pen->stroke))
)
{
	const Stroke *s = pen->stroke;
	const double length = distance(from, to);
	if (!(length > 0))
		return 0;
	const Point way = { (to.x - from.x) / length, (to.y - from.y) / length };
	double done = 0;
	Point now = from;
	for (; length - done > d->left && d->rest; d->rest--)
	LOOP(
		writes(done, now, curve, *d, PEN_STATE(pen), COVER_STATE(pen->cover))
		keeps(INSIDE(pen->cover) && DASHES(d, s))
		lessens(d->rest)
	)
	{
		done += d->left;
		const Point next = { from.x + done * way.x, from.y + done * way.y };
		pen->cover->spent += PRICE_STEP;
		if (d->drawing) {
			continue_line(pen, now, next, curve);
			end_line(pen, next, way);
			if (last)
				return 1;
		}
		d->index = d->index + 1 < s->count ? d->index + 1 : 0;
		d->left = s->dashes[d->index];
		d->drawing = !(d->index & 1);
		if (d->drawing)
			begin_line(pen, 0, s->cap);
		now = next;
		curve = 0;
	}
	d->left -= length - done;
	if (d->drawing)
		continue_line(pen, now, to, curve);
	return 0;
}

/* Whether there is a PATH_CLOSE before the next PATH_MOVE */
static int
is_closed(const Outline *o, int step)
PROMISE(needs(OUTLINE(o) && step >= 0 && step <= o->count) writes())
{
	for (; step < o->count && o->steps[step] != PATH_MOVE; step++)
	COUNTS(step, o->count)
		if (o->steps[step] == PATH_CLOSE)
			return 1;
	return 0;
}

/* The dash or gap at the start of each line. `sum` is the length of all of
 * them. */
static Dashes
first_dash(const Stroke *s, double sum)
PROMISE(
	needs(STROKE(s) && s->count > 0)
	writes()
	gives(returned.index >= 0 && returned.index < s->count && returned.rest >= 0)
)
{
	Dashes d = { .left = fmod(s->offset, sum), .rest = 2 * MOST_PIECES };
	if (d.left < 0)
		d.left += sum;
	/* A dash without a length is still there at its place. */
	while (d.index < s->count - 1 && d.left >= s->dashes[d.index] && (d.left > 0 || d.index & 1))
	LOOP(writes(d.index, d.left) keeps(d.index >= 0 && d.index < s->count) lessens(s->count - d.index))
		d.left -= s->dashes[d.index++];
	d.left = fmax(s->dashes[d.index] - d.left, 0);
	return d;
}

/* Draw the rest of a subpath with dashes. Stop at the end of the first dash if
 * it is the `last` one. If the line `goes_on` behind the end of the subpath,
 * the dash there isn't complete yet. */
static int
dash_along(Pen *pen, Walk *w, Dashes *d, int last, int goes_on)
PROMISE(
	needs(PEN(pen) && STROKE(pen->stroke) && WALK(w) && object(d, sizeof(Dashes)) && DASHES(d, pen->stroke))
	writes(WALK_STATE(w), *d, PEN_STATE(pen), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover) && WALKING(w) && WALKS_ON(w) && WALK_KIND(w, returned) && DASHES(d, pen->stroke))
)
{
	Point way = { 1, 0 };
	for (;;)
	LOOP(
		writes(way, WALK_STATE(w), *d, PEN_STATE(pen), COVER_STATE(pen->cover))
		keeps(INSIDE(pen->cover) && WALKING(w) && DASHES(d, pen->stroke) && WALKED_SINCE(w))
		lessens(WALK_LEFT(w))
	)
	{
		const Point from = w->now;
		Point to;
		const int kind = walk(w, &to);
		pen->cover->spent += PRICE_STEP;
		if (pen->cover->spent >= pen->cover->most)
			return kind;
		if (kind == WALK_END || kind == WALK_MOVE) {
			if (d->drawing && !goes_on)
				end_line(pen, from, way);
			return kind;
		}
		const double length = distance(from, to);
		if (length > 0)
			way = (Point) { (to.x - from.x) / length, (to.y - from.y) / length };
		if (dash_to(pen, d, from, to, kind == WALK_CURVE, last))
			return kind;
	}
}

/* Draw the subpath that has just begun. Both of these return the kind of the
 * line that comes next, which can also be the rest of this subpath. */
static int
dash_subpath(Pen *pen, Walk *w, double sum)
PROMISE(
	needs(PEN(pen) && STROKE(pen->stroke) && pen->stroke->count > 0 && WALK(w) && w->line == w->lines)
	writes(WALK_STATE(w), PEN_STATE(pen), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover) && WALKING(w) && WALKS_ON(w) && WALK_KIND(w, returned))
)
{
	const int cap = pen->stroke->cap;
	const Point start = w->now;
	const int step = w->step, point = w->point;
	Dashes d = first_dash(pen->stroke, sum);
	/* If a closed line begins with a dash, this dash continues the last one. So
	 * it is drawn at the end. */
	const int later = !(d.index & 1) && is_closed(w->outline, w->step);
	const double first = d.left;
	d.drawing = !later && !(d.index & 1);
	if (d.drawing)
		begin_line(pen, 0, cap);
	const int kind = dash_along(pen, w, &d, 0, later);
	if (!later)
		return kind;
	if (!d.drawing)
		begin_line(pen, 0, cap);
	d.index = 0;
	d.left = first;
	d.drawing = 1;
	/* Back to the start of this subpath */
	w->step = step;
	w->point = point;
	w->line = w->lines = 0;
	w->start = w->now = start;
	return dash_along(pen, w, &d, 1, 0);
}

static int
draw_subpath(Pen *pen, Walk *w)
PROMISE(
	needs(PEN(pen) && STROKE(pen->stroke) && WALK(w))
	writes(WALK_STATE(w), PEN_STATE(pen), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover) && WALKING(w) && WALKS_ON(w) && WALK_KIND(w, returned))
)
{
	const Outline *o = w->outline;
	const Stroke *s = pen->stroke;
	const Point start = w->now, way = { 1, 0 };
	/* A line there and back is only one line. Its ends look like joins. */
	const int back = w->step + 1 < o->count && o->steps[w->step] == PATH_LINE && o->steps[w->step + 1] == PATH_CLOSE;
	begin_line(pen, !back && is_closed(o, w->step), !back ? s->cap : s->join == JOIN_ROUND ? CAP_ROUND : CAP_BUTT);
	int any = 0, kind;
	for (;;)
	LOOP(
		writes(any, kind, WALK_STATE(w), PEN_STATE(pen), COVER_STATE(pen->cover))
		keeps(INSIDE(pen->cover) && WALKING(w) && WALKED_SINCE(w))
		lessens(WALK_LEFT(w))
	)
	{
		const Point from = w->now;
		Point to;
		kind = walk(w, &to);
		pen->cover->spent += PRICE_STEP;
		if (kind == WALK_END || kind == WALK_MOVE || pen->cover->spent >= pen->cover->most)
			break;
		any = 1;
		if (!back || kind != WALK_CLOSE)
			continue_line(pen, from, to, kind == WALK_CURVE);
	}
	if (any)
		end_line(pen, start, way);
	return kind;
}

/* Draw what follows a line of this kind. `sum` is 0 for lines without gaps. */
static int
draw_next(Pen *pen, Walk *w, int kind, double sum)
PROMISE(
	needs(PEN(pen) && STROKE(pen->stroke) && WALK(w) && WALK_KIND(w, kind))
	writes(WALK_STATE(w), PEN_STATE(pen), COVER_STATE(pen->cover))
	gives(INSIDE(pen->cover) && WALKING(w) && WALKS_ON(w) && WALK_KIND(w, returned))
)
{
	const Outline *o = w->outline;
	Point to;
	if (kind != WALK_MOVE)
		/* The rest of a line that is drawn already */
		return walk(w, &to);
	if (sum > 0 && pen->stroke->count && w->step < o->count && o->steps[w->step] != PATH_MOVE)
		return dash_subpath(pen, w, sum);
	return draw_subpath(pen, w);
}

double
stroke_reach(const Stroke *s)
{
	double reach = s->cap == CAP_SQUARE ? M_SQRT2 : 1;
	if (s->join <= JOIN_CLIP)
		reach = fmax(reach, s->miter_limit);
	return reach * s->radius;
}

void
cover_stroke(Cover *c, const Outline *o, const Stroke *s, const Transform *m)
{
	const double scale = fmax(hypot(m->a, m->b), hypot(m->c, m->d));
	Pen pen = { .cover = c, .place = m, .stroke = s, .radius = s->radius };
	/* A turn by an angle reaches beyond its lines by at most 1/16 of a pixel. */
	pen.smooth = 1 - 1 / (4 * fmax(scale * s->radius, 0.5));
	double sum = 0;
	for (int i = 0; i < s->count; i++)
	COUNTS(i, s->count, sum)
		sum += s->dashes[i];
	Work left = c->most > c->spent ? c->most - c->spent : 0;
	if (sum > 0 && !(outline_length(o, 1 / scale, &left) / sum * s->count < MOST_PIECES))
		sum = 0;
	c->spent = c->most - left;
	cover_begin(c);
	Walk w = { .outline = o, .precision = 1 / scale };
	Point to;
	int kind = walk(&w, &to);
	while (kind != WALK_END && c->spent < c->most)
	LOOP(
		writes(kind, WALK_STATE(&w), PEN_STATE(&pen), COVER_STATE(c))
		keeps(INSIDE(c) && WALKING(&w) && WALK_KIND(&w, kind))
		lessens(kind != WALK_END, WALK_LEFT(&w))
	)
		kind = draw_next(&pen, &w, kind, sum);
}

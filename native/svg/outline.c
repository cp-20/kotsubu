#include "outline.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "style.h"

enum { MOST_POINTS = 1 << 24 };

/* ---- Outlines ---- */

void
outline_step(Outline *o, int kind, const Point *p)
{
	const int n = points_of(kind);
	if (o->count == o->most_steps || o->most_points - o->used < n) {
		const int steps = 2 * o->most_steps + 16, points = 2 * o->most_points + 32;
		uint8_t *more = points > MOST_POINTS ? NULL : realloc(o->steps, steps);
		if (more) {
			o->steps = more;
			o->most_steps = steps;
		}
		Point *places = more ? realloc(o->points, sizeof(Point) * points) : NULL;
		if (!places) {
			o->failed = 1;
			return;
		}
		o->points = places;
		o->most_points = points;
	}
	o->steps[o->count++] = kind;
	for (int i = 0; i < n; i++)
		o->points[o->used++] = p[i];
}

void
close_outline(Outline *o)
{
	free(o->steps);
	free(o->points);
	*o = (Outline) { 0 };
}

void
outline_path(Outline *o, Text d)
{
	Path path = { .text = d };
	Point p[3], start = { 0, 0 };
	int closed = 0;
	for (int kind = path_step(&path, p); kind > PATH_END; kind = path_step(&path, p)) {
		/* After it has been closed, a subpath can go on from its start. */
		if (kind == PATH_MOVE)
			start = p[0];
		else if (closed)
			outline_step(o, PATH_MOVE, &start);
		closed = kind == PATH_CLOSE;
		outline_step(o, path.pieces ? PATH_PART : kind, p);
	}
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
	/* The start matters for dashes. */
	outline_step(o, PATH_MOVE, round ? &corners[3][3] : &corners[3][0]);
	for (int i = 0; i < 4; i++) {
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
	outline_step(o, PATH_MOVE, &start);
	for (int i = 0; i < 8; i++) {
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
	for (int i = 0; i < 2; i++) {
		if (!(t[i] > 0 && t[i] < 1))
			continue;
		const double s = 1 - t[i];
		const double v = s * s * s * p0 + 3 * s * s * t[i] * p1 + 3 * s * t[i] * t[i] * p2 + t[i] * t[i] * t[i] * p3;
		*low = fmin(*low, v);
		*high = fmax(*high, v);
	}
}

Box
outline_bounds(const Outline *o, const Transform *m)
{
	Box box = nowhere;
	Point now = { 0, 0 }, start = now;
	int used = 0, drawn = 0;
	for (int i = 0; i < o->count; i++) {
		const int kind = o->steps[i], n = points_of(kind);
		Point p[3];
		if (o->used - used < n)
			break;
		for (int k = 0; k < n; k++)
			p[k] = apply(m, o->points[used + k]);
		used += n;
		if (kind == PATH_MOVE) {
			start = now = p[0];
			drawn = 0;
			continue;
		}
		if (!drawn)
			add_point(&box, now);
		drawn = 1;
		if (kind == PATH_CLOSE) {
			now = start;
			continue;
		}
		const Point to = p[n - 1];
		add_point(&box, to);
		if (n > 1) {
			/* Curves are inside of the box of their controls. */
			const Point a = p[0], b = p[n - 2];
			const Point c1 = n == 3 ? a : (Point) { (now.x + 2 * a.x) / 3, (now.y + 2 * a.y) / 3 };
			const Point c2 = n == 3 ? b : (Point) { (to.x + 2 * a.x) / 3, (to.y + 2 * a.y) / 3 };
			if (fmin(c1.x, c2.x) < box.left || fmax(c1.x, c2.x) > box.right)
				curve_range(now.x, c1.x, c2.x, to.x, &box.left, &box.right);
			if (fmin(c1.y, c2.y) < box.top || fmax(c1.y, c2.y) > box.bottom)
				curve_range(now.y, c1.y, c2.y, to.y, &box.top, &box.bottom);
		}
		now = to;
	}
	return box;
}

void
cover_outline(Cover *c, const Outline *o, const Transform *m)
{
	int used = 0;
	cover_begin(c);
	for (int i = 0; i < o->count; i++) {
		const int kind = o->steps[i], n = points_of(kind);
		Point p[3] = { 0 };
		if (o->used - used < n)
			break;
		for (int k = 0; k < n; k++)
			p[k] = apply(m, o->points[used + k]);
		used += n;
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
	cover_close(c);
}

/* ---- Walking ---- */

int
walk(Walk *w, Point *to)
{
	const Outline *o = w->outline;
	if (w->line < w->lines) {
		const double t = (double) ++w->line / w->lines;
		if (w->line == w->lines) {
			*to = w->end;
		} else {
			to->x = ((w->a.x * t + w->b.x) * t + w->c.x) * t + w->origin.x;
			to->y = ((w->a.y * t + w->b.y) * t + w->c.y) * t + w->origin.y;
		}
		w->now = *to;
		return w->line > 1 ? WALK_CURVE : WALK_LINE;
	}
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
	const Point from = w->now;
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
	/* See cover_quad(). */
	const double v = (second.x * second.x + second.y * second.y) * (64 / (w->precision * w->precision));
	w->lines = v < 1e12 ? 1 + (int) sqrt(sqrt(v)) : 1000;
	w->line = 0;
	w->a = a;
	w->b = b;
	w->c = c;
	w->origin = from;
	w->end = p[n - 1];
	return walk(w, to);
}

static double
distance(Point a, Point b)
{
	return hypot(b.x - a.x, b.y - a.y);
}

double
outline_length(const Outline *o, double precision)
{
	Walk w = { .outline = o, .precision = precision };
	double length = 0;
	for (;;) {
		const Point from = w.now;
		Point to;
		const int kind = walk(&w, &to);
		if (kind == WALK_END)
			return length;
		if (kind != WALK_MOVE)
			length += distance(from, to);
	}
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

typedef struct {
	Cover *cover;
	const Transform *place;
	const Stroke *stroke;
	double radius;
	double smooth;              /* Turns with a larger cosine than this don't need more lines. */
	int count, closed;
	Straight now, first;
	Point ends[2];              /* of the first one, if this is closed */
} Pen;

static void
edge(Pen *pen, Point a, Point b)
{
	cover_edge(pen->cover, apply(pen->place, a), apply(pen->place, b));
}

/* A place next to a point, on its left (0) or on its right (1) */
static Point
beside(const Pen *pen, Point p, Point way, int right)
{
	const double r = right ? -pen->radius : pen->radius;
	return (Point) { p.x + r * way.y, p.y - r * way.x };
}

/* The part of a circle around p, from the left of a direction to the left of
 * another one. It is at most a half. */
static void
turn_left(Pen *pen, Point p, Point from, Point to)
{
	double cosine = from.x * to.x + from.y * to.y, sine = from.x * to.y - from.y * to.x;
	int pieces = 1;
	if (cosine < -0.9999) {
		cosine = -1;
		sine = 0;
	}
	for (; pieces < 256 && cosine < pen->smooth; pieces *= 2) {
		const double half = sqrt(fmax(0, (1 + cosine) / 2));
		sine = sqrt(fmax(0, (1 - cosine) / 2));
		cosine = half;
	}
	Point way = from, at = beside(pen, p, way, 0);
	for (int i = 1; i <= pieces; i++) {
		way = i == pieces ? to : (Point) { way.x * cosine - way.y * sine, way.x * sine + way.y * cosine };
		const Point next = beside(pen, p, way, 0);
		edge(pen, at, next);
		at = next;
	}
}

/* Connect two parts at a corner. Returns where the edges of the first one end,
 * and sets where those of the second one start. */
static void
corner(Pen *pen, const Straight *a, Straight *b, int curve, Point ends[2])
{
	const Point p = a->to;
	const double cosine = a->way.x * b->way.x + a->way.y * b->way.y;
	const double sine = a->way.x * b->way.y - a->way.y * b->way.x;
	const int outer = sine < 0, inner = !outer;
	/* Where the edges on one side meet, as a distance from the ends */
	const double ahead = pen->radius * fabs(sine) / (1 + cosine);
	const Stroke *s = pen->stroke;
	const int join = curve ? JOIN_ROUND : s->join;
	Point meet[2];
	for (int i = 0; i < 2; i++) {
		const Point edge_end = beside(pen, p, a->way, i);
		const double more = i == outer ? ahead : -ahead;
		meet[i] = (Point) { edge_end.x + more * a->way.x, edge_end.y + more * a->way.y };
		ends[i] = edge_end;
		b->side[i] = beside(pen, p, b->way, i);
	}
	/* The outer side */
	const int small = cosine > pen->smooth;
	if (small || (join <= JOIN_CLIP && (1 + cosine) * s->miter_limit * s->miter_limit >= 2)) {
		ends[outer] = b->side[outer] = meet[outer];
	} else if (join == JOIN_ROUND) {
		if (outer) {
			/* On the right, it is the same turn in the other direction. */
			const Point from = { -b->way.x, -b->way.y }, to = { -a->way.x, -a->way.y };
			turn_left(pen, p, from, to);
		} else {
			turn_left(pen, p, a->way, b->way);
		}
	} else {
		Point from = ends[outer], to = b->side[outer];
		if (join == JOIN_CLIP) {
			const double half = sqrt(fmax(0, (1 + cosine) / 2)), across = sqrt(fmax(0, (1 - cosine) / 2));
			const double more = pen->radius * (s->miter_limit - half) / across;
			if (more > 0) {
				from = (Point) { from.x + more * a->way.x, from.y + more * a->way.y };
				to = (Point) { to.x - more * b->way.x, to.y - more * b->way.y };
				ends[outer] = from;
				b->side[outer] = to;
			}
		}
		if (outer)
			edge(pen, to, from);
		else
			edge(pen, from, to);
	}
	/* The inner side. If the edges don't meet, go through the corner itself, so
	 * that both parts are complete. */
	if (ahead <= a->length - a->taken[inner] && ahead <= b->length - b->taken[inner]) {
		ends[inner] = b->side[inner] = meet[inner];
		b->taken[inner] = ahead;
	} else if (inner) {
		edge(pen, b->side[inner], p);
		edge(pen, p, ends[inner]);
	} else {
		edge(pen, ends[inner], p);
		edge(pen, p, b->side[inner]);
	}
}

/* Both edges of a part. The left one goes forward, the right one back. */
static void
draw_straight(Pen *pen, const Straight *s, const Point ends[2])
{
	edge(pen, s->side[0], ends[0]);
	edge(pen, ends[1], s->side[1]);
}

/* The end of a line in this direction */
static void
draw_cap(Pen *pen, Point p, Point way)
{
	const Point left = beside(pen, p, way, 0), right = beside(pen, p, way, 1), back = { -way.x, -way.y };
	if (pen->stroke->cap == CAP_ROUND) {
		turn_left(pen, p, way, back);
		return;
	}
	if (pen->stroke->cap == CAP_BUTT) {
		edge(pen, left, right);
		return;
	}
	const Point ahead = { p.x + pen->radius * way.x, p.y + pen->radius * way.y };
	const Point a = beside(pen, ahead, way, 0), b = beside(pen, ahead, way, 1);
	edge(pen, left, a);
	edge(pen, a, b);
	edge(pen, b, right);
}

static void
begin_line(Pen *pen, int closed)
{
	pen->count = 0;
	pen->closed = closed;
}

static void
continue_line(Pen *pen, Point from, Point to, int curve)
{
	const double length = distance(from, to);
	if (!(length > 1e-9 * pen->radius) || !(length > 1e-12))
		return;
	Straight next = { from, to, { (to.x - from.x) / length, (to.y - from.y) / length }, length, { { 0, 0 } }, { 0, 0 } };
	if (!pen->count) {
		next.side[0] = beside(pen, from, next.way, 0);
		next.side[1] = beside(pen, from, next.way, 1);
		pen->first = next;
	} else {
		Point ends[2];
		corner(pen, &pen->now, &next, curve, ends);
		if (pen->count == 1 && pen->closed) {
			/* It isn't known yet where its edges start. */
			pen->ends[0] = ends[0];
			pen->ends[1] = ends[1];
			pen->first.taken[0] = next.taken[0];
			pen->first.taken[1] = next.taken[1];
		} else {
			draw_straight(pen, &pen->now, ends);
		}
	}
	pen->now = next;
	pen->count++;
}

/* `way` is for a line without a length. */
static void
end_line(Pen *pen, Point p, Point way)
{
	const Point back = { -way.x, -way.y };
	if (!pen->count) {
		if (pen->stroke->cap != CAP_BUTT) {
			draw_cap(pen, p, way);
			draw_cap(pen, p, back);
		}
		return;
	}
	Point ends[2];
	if (pen->closed && pen->count > 1) {
		corner(pen, &pen->now, &pen->first, 0, ends);
		draw_straight(pen, &pen->now, ends);
		draw_straight(pen, &pen->first, pen->ends);
		return;
	}
	const Straight *now = &pen->now;
	ends[0] = beside(pen, now->to, now->way, 0);
	ends[1] = beside(pen, now->to, now->way, 1);
	draw_straight(pen, now, ends);
	draw_cap(pen, now->to, now->way);
	const Point out = { -pen->first.way.x, -pen->first.way.y };
	draw_cap(pen, pen->first.from, out);
}

/* The state of dashes along one subpath */
typedef struct {
	int index;                  /* An even one is a dash. */
	double left;                /* of this dash or gap */
	int drawing;
} Dashes;

/* Go on with dashes from one point to another one. Stop at the end of the
 * first dash if it is the `last` one, and return 1. */
static int
dash_to(Pen *pen, Dashes *d, Point from, Point to, int curve, int last)
{
	const Stroke *s = pen->stroke;
	const double length = distance(from, to);
	if (!(length > 0))
		return 0;
	const Point way = { (to.x - from.x) / length, (to.y - from.y) / length };
	double done = 0;
	Point now = from;
	while (length - done > d->left) {
		done += d->left;
		const Point next = { from.x + done * way.x, from.y + done * way.y };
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
			begin_line(pen, 0);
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
{
	for (; step < o->count && o->steps[step] != PATH_MOVE; step++)
		if (o->steps[step] == PATH_CLOSE)
			return 1;
	return 0;
}

static void
dash_line(Pen *pen, Walk *w, double sum)
{
	const Stroke *s = pen->stroke;
	const Walk start = *w;
	Dashes d = { 0, fmod(s->offset, sum), 0 };
	if (d.left < 0)
		d.left += sum;
	/* A dash without a length is still there at its place. */
	while (d.index < s->count - 1 && d.left >= s->dashes[d.index] && (d.left > 0 || d.index & 1))
		d.left -= s->dashes[d.index++];
	d.left = fmax(s->dashes[d.index] - d.left, 0);
	/* If a closed line begins with a dash, this dash continues the last one. So
	 * it is drawn at the end. */
	const int later = !(d.index & 1) && is_closed(w->outline, w->step);
	const double first = d.left;
	int last = 0;
	d.drawing = !later && !(d.index & 1);
	if (d.drawing)
		begin_line(pen, 0);
	Point way = { 1, 0 };
	for (;;) {
		const Point from = w->now;
		Point to;
		const Walk here = *w;
		const int kind = walk(w, &to);
		if (kind != WALK_END && kind != WALK_MOVE) {
			const double length = distance(from, to);
			if (length > 0)
				way = (Point) { (to.x - from.x) / length, (to.y - from.y) / length };
			if (dash_to(pen, &d, from, to, kind == WALK_CURVE, last))
				return;
			continue;
		}
		*w = here;
		if (!later || last) {
			if (d.drawing)
				end_line(pen, from, way);
			return;
		}
		last = 1;
		if (!d.drawing)
			begin_line(pen, 0);
		d = (Dashes) { 0, first, 1 };
		*w = start;
	}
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
	cover_begin(c);
	Walk w = { .outline = o, .precision = 1 / scale };
	double sum = 0;
	for (int i = 0; i < s->count; i++)
		sum += s->dashes[i];
	/* Too many dashes look like a line without gaps, and take too long. */
	const int dashed = s->count && sum > 0 && outline_length(o, 1 / scale) / sum * s->count < 100000;
	Point to;
	int kind = walk(&w, &to);
	while (kind != WALK_END) {
		if (kind != WALK_MOVE) {
			/* The rest of a line that is drawn already */
			kind = walk(&w, &to);
			continue;
		}
		const Point start = w.now, way = { 1, 0 };
		if (dashed && w.step < o->count && o->steps[w.step] != PATH_MOVE) {
			dash_line(&pen, &w, sum);
			kind = walk(&w, &to);
			continue;
		}
		/* A line there and back is only one line. Its ends look like joins. */
		const int back = w.step + 1 < o->count && o->steps[w.step] == PATH_LINE && o->steps[w.step + 1] == PATH_CLOSE;
		Stroke round = *s;
		round.cap = s->join == JOIN_ROUND ? CAP_ROUND : CAP_BUTT;
		pen.stroke = back ? &round : s;
		begin_line(&pen, !back && is_closed(o, w.step));
		int any = 0;
		for (;;) {
			const Point from = w.now;
			kind = walk(&w, &to);
			if (kind == WALK_END || kind == WALK_MOVE)
				break;
			any = 1;
			if (!back || kind != WALK_CLOSE)
				continue_line(&pen, from, to, kind == WALK_CURVE);
		}
		if (any)
			end_line(&pen, start, way);
	}
}

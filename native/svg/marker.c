/* Markers at the corners of lines. */
#include "scene.h"
#include <stdlib.h>

/* The directions at both ends of a step. They are zero if there is none. */
typedef struct {
	float start[2], end[2];
} Ends;

static int
is_same(Point a, Point b)
{
	return fabs(a.x - b.x) <= 1e-7 * (fabs(a.x) + fabs(b.x)) && fabs(a.y - b.y) <= 1e-7 * (fabs(a.y) + fabs(b.y));
}

/* The direction from the first of n points to the first one that differs. For
 * step -1, begin at the last one. */
static void
find_way(const Point *p, int n, int step, float way[2])
{
	const Point from = step > 0 ? p[0] : p[n - 1];
	way[0] = way[1] = 0;
	for (int i = 1; i < n; i++) {
		const Point to = step > 0 ? p[i] : p[n - 1 - i];
		if (is_same(from, to))
			continue;
		const double x = (to.x - from.x) * step, y = (to.y - from.y) * step, length = hypot(x, y);
		way[0] = (float) (x / length);
		way[1] = (float) (y / length);
		return;
	}
}

static int
is_way(const float way[2])
{
	return way[0] != 0 || way[1] != 0;
}

/* Use another direction for a step without one. */
static void
replace(float way[2], const float other[2])
{
	if (!is_way(way)) {
		way[0] = other[0];
		way[1] = other[1];
	}
}

/* Find the directions of all steps. */
static void
find_ends(const Outline *o, Ends *ends)
{
	Point start = { 0, 0 }, now = start;
	float last[2] = { 0, 0 };
	const Point *p = o->points;
	for (int i = 0; i < o->count; i++) {
		const int kind = o->steps[i], n = points_of(kind);
		Point all[4] = { now };
		for (int k = 0; k < n; k++)
			all[k + 1] = p[k];
		if (kind == PATH_CLOSE)
			all[1] = start;
		p += n;
		ends[i] = (Ends) { { 0, 0 }, { 0, 0 } };
		if (kind == PATH_MOVE) {
			start = now = all[1];
			last[0] = last[1] = 0;
			continue;
		}
		const int count = n ? n + 1 : 2;
		now = all[count - 1];
		find_way(all, count, 1, ends[i].start);
		find_way(all, count, -1, ends[i].end);
		/* A step without a length goes on in the direction of the one before. */
		if (is_way(ends[i].end)) {
			last[0] = ends[i].end[0];
			last[1] = ends[i].end[1];
		} else {
			replace(ends[i].start, last);
		}
	}
	/* Its end has the direction of the next one, if there is one. */
	float next[2] = { 0, 0 };
	for (int i = o->count - 1; i >= 0; i--) {
		if (o->steps[i] == PATH_MOVE) {
			next[0] = next[1] = 0;
			continue;
		}
		const float before[2] = { ends[i].start[0], ends[i].start[1] };
		const int any = is_way(ends[i].end);
		replace(ends[i].start, next);
		replace(ends[i].end, next);
		replace(ends[i].end, before);
		if (any) {
			next[0] = ends[i].start[0];
			next[1] = ends[i].start[1];
		}
	}
}

/* An angle between two directions, in degrees */
static double
middle_of(const float in[2], const float out[2])
{
	const float *from = is_way(in) ? in : out, *to = is_way(out) ? out : in;
	if (!is_way(from))
		return 0;
	const double full = 2 * M_PI;
	const double a = fmod(atan2(from[1], from[0]) + full, full), b = fmod(atan2(to[1], to[0]) + full, full);
	const double half = (b - a) / 2;
	return (a + half - (fabs(half) > M_PI / 2 ? M_PI : 0)) * 180 / M_PI;
}

/* A marker and what it says about its size */
typedef struct {
	uint32_t node;
	Place place;                /* `matrix` is not used. */
	Transform fit;              /* from its content to its viewport */
	Box viewport;               /* with the reference point as the origin */
	double scale;
	double angle;
	int follows, reversed;      /* the direction of the line */
} Marker;

static int
read_marker(const Scene *s, uint32_t node, const Place *here, double width, const Style *style, Marker *m)
{
	const Node *n = node_at(s->document, node);
	*m = (Marker) { .node = node, .place = *here, .scale = 1, .fit = unchanged };
	m->place.style = style;
	m->place.opacity = 1;
	double x = 0, y = 0, w = 3, h = 3;
	find_length(s, &m->place, n, A_REF_X, ACROSS, &x);
	find_length(s, &m->place, n, A_REF_Y, DOWN, &y);
	find_length(s, &m->place, n, A_MARKER_WIDTH, ACROSS, &w);
	find_length(s, &m->place, n, A_MARKER_HEIGHT, DOWN, &h);
	if (!find_word(s, n, A_MARKER_UNITS, "strokeWidth userSpaceOnUse", 0))
		m->scale = width;
	if (!(w > 0 && h > 0 && m->scale > 0))
		return 0;
	Box view;
	m->place.width = w;
	m->place.height = h;
	if (find_view_box(s, n, &view)) {
		m->fit = fit_view_box(s, n, &view, w, h);
		m->place.width = view.right - view.left;
		m->place.height = view.bottom - view.top;
	}
	const Point at = apply(&m->fit, (Point) { x, y });
	m->fit.e -= at.x;
	m->fit.f -= at.y;
	m->viewport = (Box) { -at.x, -at.y, w - at.x, h - at.y };
	const Attribute *a = find_attribute(s->document, n, A_ORIENT);
	if (a) {
		const int word = find_word(s, n, A_ORIENT, "- auto auto-start-reverse", 0);
		Text t = text_of(s->document, a->value);
		m->follows = word > 0;
		m->reversed = word == 2;
		if (!word && read_number(&t, &m->angle)) {
			if (SKIP_WORD(&t, "rad"))
				m->angle *= 180 / M_PI;
			else if (SKIP_WORD(&t, "grad"))
				m->angle *= 0.9;
			else if (SKIP_WORD(&t, "turn"))
				m->angle *= 360;
		}
	}
	return 1;
}

static void
draw_marker(Scene *s, Target *t, const Marker *m, const Place *here, Point p, double angle)
{
	Place around = *here;
	double sine, cosine;
	turn(angle, &sine, &cosine);
	const Transform moved = { cosine * m->scale, sine * m->scale, -sine * m->scale, cosine * m->scale, p.x, p.y };
	around.matrix = combine(&here->matrix, &moved);
	Place inside = m->place;
	inside.context = here->context;
	inside.matrix = combine(&around.matrix, &m->fit);
	if (inside.style->overflows)
		draw_children(s, t, m->node, &inside);
	else
		draw_inside(s, t, &around, &m->viewport, m->node, &inside);
}

void
draw_markers(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, double width)
{
	Ends *ends = malloc(sizeof(Ends) * (size_t) (o->count ? o->count : 1));
	if (!ends) {
		fail(s, 413);
		return;
	}
	find_ends(o, ends);
	const Context context = { .place = *here, .object = *object };
	Place place = *here;
	place.context = &context;
	Target inner = *t;
	for (int which = 0; which < 3; which++) {
		const uint32_t node = here->style->all.markers[which];
		Style style;
		Marker m;
		if (node_at(s->document, node)->kind != E_MARKER || !enter(s, node))
			continue;
		style_of(s, node, &style);
		if (read_marker(s, node, here, width, &style, &m)) {
			const Point *p = o->points;
			Point start = { 0, 0 };
			int first = 0;      /* the step that begins this subpath */
			int closes = 0;     /* the step that closes it, or 0 */
			for (int i = 0; i < o->count && !s->status; i++) {
				const int kind = o->steps[i];
				p += points_of(kind);
				const Point at = kind == PATH_CLOSE ? start : p[-1];
				if (kind == PATH_MOVE) {
					start = at;
					first = i;
					closes = 0;
					for (int k = i + 1; k < o->count && o->steps[k] != PATH_MOVE; k++)
						closes = o->steps[k] == PATH_CLOSE ? k : 0;
				}
				if (which != (i ? i < o->count - 1 ? 1 : 2 : 0))
					continue;
				/* The first and the last corner of a closed subpath are the same. */
				const float none[2] = { 0, 0 };
				const float *in = i > first ? ends[i].end : none, *out = none;
				if (closes && (i == first || i == closes)) {
					in = ends[closes].end;
					out = ends[first + 1].start;
				} else if (i + 1 < o->count && o->steps[i + 1] != PATH_MOVE) {
					out = ends[i + 1].start;
				}
				const double angle = m.follows ? middle_of(in, out) + (m.reversed && !i ? 180 : 0) : m.angle;
				if ((kind != PATH_CLOSE || which != 1) && kind != PATH_PART)
					draw_marker(s, &inner, &m, &place, at, angle);
			}
		}
		leave(s, node);
	}
	/* Markers don't belong to the box of the shape. */
	add_box(&t->drawn, &inner.drawn);
	free(ends);
}

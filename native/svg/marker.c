/* Markers at the corners of lines. */
#include "scene.h"
#include <stdlib.h>

/* A direction. Both are zero if there is none. */
typedef struct {
	float x, y;
} Way;

/* The directions at both ends of a step */
typedef struct {
	Way start, end;
} Ends;

/* What a proof has to know about the directions of all steps of an outline */
#define ENDS(ends, o) object(ends, sizeof(Ends) * (o)->count)

/* The end of a step. Markers are at such places. */
typedef struct {
	int step, point;            /* the next ones */
	Point start;                /* of the subpath */
	Point from, to;             /* the places before the step and after it */
} Corner;

/* Go to the end of the next step. Returns its kind, or -1 after the last one. */
static int
next_corner(const Outline *o, Corner *c)
PROMISE(
	needs(OUTLINE(o) && object(c, sizeof(Corner)) && ON(o, c->step, c->point))
	writes(*c)
	gives(ON(o, c->step, c->point) && returned >= -1)
	gives(returned < 0 || (c->step == before(c->step) + 1 && c->point >= POINTS_OF(returned)))
)
{
	if (c->step >= o->count)
		return -1;
	const int kind = o->steps[c->step], n = points_of(kind);
	if (n > o->used - c->point)
		return -1;
	c->step++;
	c->point += n;
	c->from = c->to;
	c->to = kind == PATH_CLOSE ? c->start : o->points[c->point - 1];
	if (kind == PATH_MOVE)
		c->start = c->to;
	return kind;
}

/* ---- Directions ---- */

static int
is_same(Point a, Point b)
{
	return fabs(a.x - b.x) <= 1e-7 * (fabs(a.x) + fabs(b.x)) && fabs(a.y - b.y) <= 1e-7 * (fabs(a.y) + fabs(b.y));
}

/* The direction from the first of n points to the first one that differs. For
 * step -1, begin at the last one. */
static Way
find_way(const Point *p, int n, int step)
PROMISE(
	needs(n >= 1 && n <= 4 && object(p, sizeof(Point) * n) && (step == 1 || step == -1))
	writes()
)
{
	const Point from = step > 0 ? p[0] : p[n - 1];
	for (int i = 1; i < n; i++)
	COUNTS(i, n)
	{
		const Point to = step > 0 ? p[i] : p[n - 1 - i];
		if (is_same(from, to))
			continue;
		const double x = (to.x - from.x) * step, y = (to.y - from.y) * step, length = hypot(x, y);
		return (Way) { (float) (x / length), (float) (y / length) };
	}
	return (Way) { 0, 0 };
}

static int
is_way(Way w)
{
	return w.x != 0 || w.y != 0;
}

static Way
way_or(Way w, Way other)
{
	return is_way(w) ? w : other;
}

/* The directions of the step before a corner */
static Ends
ends_of(const Outline *o, const Corner *c, int kind)
PROMISE(
	needs(OUTLINE(o) && object(c, sizeof(Corner)) && c->point >= POINTS_OF(kind) && c->point <= o->used)
	writes()
)
{
	const int n = points_of(kind);
	Point all[4] = { c->from, c->to };
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(all))
		all[i + 1] = o->points[c->point - n + i];
	const int count = n ? n + 1 : 2;
	return (Ends) { find_way(all, count, 1), find_way(all, count, -1) };
}

/* Find the directions of all steps. There are none in `ends` yet. */
static void
find_ends(const Outline *o, Ends *ends)
PROMISE(
	needs(OUTLINE(o) && ENDS(ends, o))
	writes(whole(ends))
)
{
	Corner c = { 0 };
	Way last = { 0, 0 };
	int kind;
	while ((kind = next_corner(o, &c)) >= 0)
	LOOP(writes(kind, c, last, whole(ends)) keeps(ON(o, c.step, c.point)) lessens(o->count - c.step))
	{
		if (kind == PATH_MOVE) {
			last = (Way) { 0, 0 };
			continue;
		}
		Ends own = ends_of(o, &c, kind);
		/* A step without a length goes on in the direction of the one before. */
		if (is_way(own.end))
			last = own.end;
		else
			own.start = way_or(own.start, last);
		ends[c.step - 1] = own;
	}
	/* Its end has the direction of the next one, if there is one. */
	Way next = { 0, 0 };
	for (int i = o->count - 1; i >= 0; i--)
	LOOP(writes(i, next, whole(ends)) keeps(i >= -1 && i < o->count) lessens(i + 1))
	{
		if (o->steps[i] == PATH_MOVE) {
			next = (Way) { 0, 0 };
			continue;
		}
		const Ends own = ends[i];
		const Way start = way_or(own.start, next);
		ends[i] = (Ends) { start, way_or(way_or(own.end, next), own.start) };
		if (is_way(own.end))
			next = start;
	}
}

/* An angle between two directions, in degrees */
static double
middle_of(Way in, Way out)
{
	const Way from = way_or(in, out), to = way_or(out, in);
	if (!is_way(from))
		return 0;
	const double full = 2 * M_PI;
	const double a = fmod(atan2(from.y, from.x) + full, full), b = fmod(atan2(to.y, to.x) + full, full);
	const double half = (b - a) / 2;
	return (a + half - (fabs(half) > M_PI / 2 ? M_PI : 0)) * 180 / M_PI;
}

/* The step that closes the subpath which begins with step i, or 0 */
static int
closing_step(const Outline *o, int i)
PROMISE(
	needs(OUTLINE(o) && i >= 0 && i < o->count)
	writes()
	gives(returned == 0 || (returned > i && returned < o->count))
)
{
	int next = i + 1;
	while (next < o->count && o->steps[next] != PATH_MOVE)
	COUNTS(next, o->count)
		next++;
	return next - 1 > i && o->steps[next - 1] == PATH_CLOSE ? next - 1 : 0;
}

/* The angle of a marker at the end of step i. Its subpath begins with the step
 * `first`, and `closes` closes it if that isn't 0. */
static double
angle_at(const Outline *o, const Ends *ends, int i, int first, int closes)
PROMISE(
	needs(OUTLINE(o) && ENDS(ends, o) && i >= 0 && i < o->count)
	needs(closes == 0 || (first >= 0 && first < closes && closes < o->count))
	writes()
)
{
	/* The first and the last corner of a closed subpath are the same. */
	if (closes && (i == first || i == closes))
		return middle_of(ends[closes].end, ends[first + 1].start);
	const Way none = { 0, 0 };
	const int ahead = i + 1 < o->count && o->steps[i + 1] != PATH_MOVE;
	return middle_of(i > first ? ends[i].end : none, ahead ? ends[i + 1].start : none);
}

/* ---- Markers ---- */

/* A marker and what it says about its size */
typedef struct {
	uint32_t node;
	double width, height;       /* for percentages in it */
	Transform fit;              /* from its content to its viewport */
	Box viewport;               /* with the reference point as the origin */
	double scale;
	double angle;
	int follows, reversed;      /* the direction of the line */
} Marker;

/* Read a marker for a shape with this width of its line. Returns whether it can
 * be seen. */
static int
read_marker(const Scene *s, uint32_t node, const Style *style, const Place *shape, double width, Marker *m)
PROMISE(
	needs(SOURCE(s) && object(style, sizeof(Style)) && object(shape, sizeof(Place)) && object(m, sizeof(Marker)))
	writes(*m)
)
{
	const Node *n = node_at(s->document, node);
	*m = (Marker) { .node = node, .fit = unchanged, .scale = 1 };
	Place place = *shape;
	place.style = style;
	double x = 0, y = 0, w = 3, h = 3;
	find_length(s, &place, n, A_REF_X, ACROSS, &x);
	find_length(s, &place, n, A_REF_Y, DOWN, &y);
	find_length(s, &place, n, A_MARKER_WIDTH, ACROSS, &w);
	find_length(s, &place, n, A_MARKER_HEIGHT, DOWN, &h);
	if (!find_word(s, n, A_MARKER_UNITS, "strokeWidth userSpaceOnUse", 0))
		m->scale = width;
	if (!(w > 0 && h > 0 && m->scale > 0))
		return 0;
	Box view;
	m->width = w;
	m->height = h;
	const int found = find_view_box(s, n, &view);
	if (found < 0)
		return 0;
	if (found) {
		m->fit = fit_view_box(s, n, &view, w, h);
		m->width = view.right - view.left;
		m->height = view.bottom - view.top;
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
draw_marker(Scene *s, Target *t, const Marker *m, const Place *place, const Transform *shape, Point at, double angle)
PROMISE(
	needs(SCENE(s) && object(m, sizeof(Marker)) && PLACE(place) && object(shape, sizeof(Transform)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	double sine, cosine;
	turn(angle, &sine, &cosine);
	const Transform moved = { cosine * m->scale, sine * m->scale, -sine * m->scale, cosine * m->scale, at.x, at.y };
	const Transform around = combine(shape, &moved);
	Place inside = *place;
	inside.matrix = combine(&around, &m->fit);
	if (place->style->overflows)
		draw_children(s, t, m->node, &inside);
	else
		draw_inside(s, t, &around, &m->viewport, m->node, &inside);
}

/* Draw the markers of a shape at its first corner (0), at its last one (2), or
 * at all others (1). */
static void
draw_some(Scene *s, Target *t, const Outline *o, const Ends *ends, const Place *shape, const Context *context, double width, int which)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && ENDS(ends, o) && object(shape, sizeof(Place)) && object(shape->style, sizeof(Style)))
	needs(object(context, sizeof(Context)) && which >= 0 && which < 3)
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const uint32_t node = shape->style->all.markers[which];
	if (node_at(s->document, node)->kind != E_MARKER || !enter(s, node))
		return;
	Style style;
	Marker m;
	style_of(s, node, &style);
	if (read_marker(s, node, &style, shape, width, &m)) {
		const Place place = { .style = &style, .width = m.width, .height = m.height, .opacity = 1, .context = context };
		Corner c = { 0 };
		int kind;
		int first = 0;      /* the step that begins this subpath */
		int closes = 0;     /* the step that closes it, or 0 */
		while (!s->status && (kind = next_corner(o, &c)) >= 0)
		LOOP(
			writes(kind, c, first, closes, DRAWS(s, t))
			keeps(ON(o, c.step, c.point) && (closes == 0 || (first >= 0 && first < closes && closes < o->count)) && s->depth == entered(s->depth))
			lessens(o->count - c.step)
		)
		{
			const int i = c.step - 1;
			if (kind == PATH_MOVE) {
				first = i;
				closes = closing_step(o, i);
			}
			if (which != (i ? i < o->count - 1 ? 1 : 2 : 0) || (kind == PATH_CLOSE && which == 1) || kind == PATH_PART)
				continue;
			const double angle = m.follows ? angle_at(o, ends, i, first, closes) + (m.reversed && !i ? 180 : 0) : m.angle;
			charge(s, PRICE_ELEMENT);
			draw_marker(s, t, &m, &place, &shape->matrix, c.to, angle);
		}
	}
	leave(s, node);
}

void
draw_markers(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, double width)
{
	Ends *ends = charge(s, (uint64_t) o->count * PRICE_STEP) ? calloc((size_t) (o->count ? o->count : 1), sizeof(Ends)) : NULL;
	if (!ends) {
		fail(s, 413);
		return;
	}
	find_ends(o, ends);
	const Context context = context_of(here, object);
	Target inner = *t;
	for (int which = 0; which < 3; which++)
	LOOP(writes(which, DRAWS(s, &inner)) keeps(which >= 0 && which <= 3 && s->depth == entered(s->depth)) lessens(3 - which))
		draw_some(s, &inner, o, ends, here, &context, width, which);
	/* Markers don't belong to the box of the shape. */
	add_box(&t->drawn, &inner.drawn);
	free(ends);
}

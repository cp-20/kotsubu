#include "path.h"
#include "../simd.h"
#include <float.h>
#include <math.h>

/* Write both numbers at once. A point is copied as a whole soon after this, and
 * a processor can't take that from two writes before both have reached the
 * cache. */
INLINE void
put_point(Point *p, double x, double y)
PROMISE(needs(object(p, sizeof(Point))) writes(*p))
{
	wasm_v128_store(p, wasm_f64x2_make(x, y));
}

/* Prepare an arc of an ellipse from p->now to p->to. Returns whether it has
 * an extent. See "Elliptical arc implementation notes" in the specification
 * of SVG. */
static int
start_arc(Path *p, double rx, double ry, double degrees, int large, int sweep)
PROMISE(
	needs(PATH(p))
	writes(p->pieces, p->from, p->step, p->reach, p->ellipse)
	gives(returned ? p->pieces >= 1 && p->pieces <= 8 : p->pieces == before(p->pieces))
)
{
	const Point a = p->now, b = p->to;
	rx = fabs(rx);
	ry = fabs(ry);
	if (!rx || !ry || (a.x == b.x && a.y == b.y))
		return 0;
	/* Turn and scale the ellipse to a unit circle, with the origin between
	 * both ends. Then the arc goes from (x, y) to (-x, -y). */
	double s, c;
	turn(degrees, &s, &c);
	const double dx = (a.x - b.x) / 2, dy = (a.y - b.y) / 2;
	const double u = c * dx + s * dy, v = c * dy - s * dx;
	double x = u / rx, y = v / ry;
	const double square = x * x + y * y;
	double away = 0;
	if (square > DBL_MAX) {
		/* When the scale overflows, the enlarged radii themselves can
		 * still be small. Multiply through by each radius first. */
		const double ratio = rx / ry;
		rx = hypot(u, v * ratio);
		ry = hypot(u / ratio, v);
		x = u / rx;
		y = v / ry;
	} else if (square > 1) {
		/* Too small to reach both ends */
		const double scale = sqrt(square);
		x /= scale;
		y /= scale;
		rx *= scale;
		ry *= scale;
	} else {
		away = sqrt((1 - square) / square) * (large == sweep ? -1 : 1);
	}
	const Point center = { away * y, -away * x };
	const Point from = { x - center.x, y - center.y }, to = { -x - center.x, -y - center.y };
	/* The cosine and the sine of the angle in the direction of the arc.
	 * Halve it until it is at most 45 degrees. A cubic curve differs from
	 * such an arc by less than a 200,000th of the radius. */
	double cosine = from.x * to.x + from.y * to.y;
	double sine = (from.x * to.y - from.y * to.x) * (sweep ? 1 : -1);
	int pieces = 1;
	for (; pieces < 8 && (large || cosine < 0.7071); pieces *= 2)
	LOOP(
		writes(pieces, sine, cosine, large)
		keeps(pieces == 1 || pieces == 2 || pieces == 4 || pieces == 8)
		lessens(8 - pieces)
	)
	{
		const double half = sqrt(fmax(0, (1 + cosine) / 2));
		sine = half > 0.5 ? fabs(sine) / (2 * half) : sqrt(fmax(0, (1 - cosine) / 2));
		cosine = large ? -half : half;
		large = 0;
	}
	const double tangent = sine / (1 + cosine);
	p->reach = 4. / 3 * tangent / (1 + sqrt(1 + tangent * tangent)) * (sweep ? 1 : -1);
	p->step = (Point) { cosine, sweep ? sine : -sine };
	p->from = from;
	p->pieces = pieces;
	p->ellipse = (Transform) { c * rx, s * rx, -s * ry, c * ry, 0, 0 };
	const Point middle = apply(&p->ellipse, center);
	p->ellipse.e = middle.x + (a.x + b.x) / 2;
	p->ellipse.f = middle.y + (a.y + b.y) / 2;
	return 1;
}

/* The next curve of an arc */
static int
continue_arc(Path *p, Point to[3])
PROMISE(
	needs(PATH(p) && p->pieces >= 1 && object(to, 3 * sizeof(Point)))
	writes(p->pieces, p->from, p->now, whole(to))
	gives(p->pieces == before(p->pieces) - 1 && returned == PATH_CUBIC)
)
{
	const Point u = p->from, step = p->step;
	const double k = p->reach;
	const Point v = { u.x * step.x - u.y * step.y, u.y * step.x + u.x * step.y };
	to[0] = apply(&p->ellipse, (Point) { u.x - k * u.y, u.y + k * u.x });
	to[1] = apply(&p->ellipse, (Point) { v.x + k * v.y, v.y - k * v.x });
	p->from = v;
	p->pieces--;
	const Point end = p->pieces ? apply(&p->ellipse, v) : p->to;
	put_point(&to[2], end.x, end.y);
	p->now = to[2];
	return PATH_CUBIC;
}

static int
read_point(Text *t, Point origin, Point *p)
PROMISE(
	needs(TEXT(t) && object(p, sizeof(Point)))
	writes(t->at, *p)
	gives(FINDS(t))
)
{
	double pair[2] = { 0, 0 };
	const int found = read_items(t, pair);
	wasm_v128_store(p, wasm_f64x2_add(wasm_f64x2_make(origin.x, origin.y), wasm_v128_load(pair)));
	return found;
}

int
path_step(Path *p, Point to[3])
{
	Text *t = &p->text;
	if (p->pieces)
		return continue_arc(p, to);
	skip_spaces(t);
	/* Several close commands are like a single one. */
	while (p->last == 'z' && (next_of(t) | 32) == 'z')
	LOOP(writes(t->at) keeps(READING(t)) lessens(REST(t)))
	{
		t->at++;
		skip_spaces(t);
	}
	const int c = next_of(t);
	if (c < 0)
		return PATH_END;
	if (is_letter(c)) {
		if (!p->command && (c | 32) != 'm')
			return PATH_ERROR;
		p->command = c;
		t->at++;
	} else if (!p->command || (p->command | 32) == 'z') {
		return PATH_ERROR;
	} else if ((p->command | 32) == 'm') {
		/* More places after the first one are lines. */
		p->command += 'l' - 'm';
	}
	const int kind = p->command | 32, last = p->last;
	const Point now = p->now, origin = p->command == kind ? now : (Point) { 0, 0 };
	const Point control = { 2 * now.x - p->control.x, 2 * now.y - p->control.y };
	p->last = kind;
	switch (kind) {
	case 'm':
		if (!read_point(t, origin, &to[0]))
			return PATH_ERROR;
		p->start = p->now = to[0];
		return PATH_MOVE;
	case 'l':
		if (!read_point(t, origin, &to[0]))
			return PATH_ERROR;
		p->now = to[0];
		return PATH_LINE;
	case 'h':
	case 'v':
		{
			double v;
			if (!read_item(t, &v))
				return PATH_ERROR;
			put_point(&to[0], kind == 'h' ? origin.x + v : now.x, kind == 'h' ? now.y : origin.y + v);
			p->now = to[0];
			return PATH_LINE;
		}
	case 'c':
	case 's':
		p->last = 'c';
		if (kind == 's')
			put_point(&to[0], last == 'c' ? control.x : now.x, last == 'c' ? control.y : now.y);
		if ((kind == 'c' && !read_point(t, origin, &to[0])) || !read_point(t, origin, &to[1]) || !read_point(t, origin, &to[2]))
			return PATH_ERROR;
		p->control = to[1];
		p->now = to[2];
		return PATH_CUBIC;
	case 'q':
	case 't':
		p->last = 'q';
		if (kind == 't')
			put_point(&to[0], last == 'q' ? control.x : now.x, last == 'q' ? control.y : now.y);
		if ((kind == 'q' && !read_point(t, origin, &to[0])) || !read_point(t, origin, &to[1]))
			return PATH_ERROR;
		p->control = to[0];
		p->now = to[1];
		return PATH_QUAD;
	case 'a':
		{
			double rx, ry, degrees;
			int large, sweep;
			if (!read_item(t, &rx) || !read_item(t, &ry) || !read_item(t, &degrees) ||
				!read_flag(t, &large) || !read_flag(t, &sweep) || !read_point(t, origin, &p->to))
				return PATH_ERROR;
			if (start_arc(p, rx, ry, degrees, large, sweep))
				return continue_arc(p, to);
			p->now = to[0] = p->to;
			return PATH_LINE;
		}
	case 'z':
		p->now = p->start;
		return PATH_CLOSE;
	default:
		return PATH_ERROR;
	}
}

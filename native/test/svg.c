/* The parts that draw SVG files: numbers, colors, transforms, paths, areas and
 * whole files. The references here follow the specifications, are slow, and
 * share no code with them. */
#include "../svg/cover.h"
#include "../svg/document.h"
#include "../svg/outline.h"
#include "../svg/path.h"
#include "../svg/picture.h"
#include "../svg/svg.h"
#include "../svg/work.h"
#include "check.h"
#include <time.h>

static double
real(double low, double high)
{
	return low + (high - low) * some(1 << 20) / ((1 << 20) - 1);
}

/* The text that a check has built */
static char text[1 << 16];
static size_t length;

static __attribute__((format(printf, 1, 2))) void
add(const char *format, ...)
{
	va_list args;
	va_start(args, format);
	length += vsnprintf(text + length, sizeof(text) - length, format, args);
	va_end(args);
}

/* A copy without anything behind it, so that the sanitizer notices if more is
 * read */
static Text
copied(void)
{
	char *data = malloc(length);
	memcpy(data, text, length);
	return (Text) { data, 0, length };
}

static const char *
pick(const char *const *list)
{
	int n = 0;
	while (list[n])
		n++;
	return list[some(n)];
}
#define PICK(...) pick((const char *const[]) { __VA_ARGS__, NULL })

/* Write a number in one of the ways that are possible. */
static double
add_number(double v)
{
	const size_t start = length;
	switch (some(5)) {
	case 0:
		add("%.*f", (int) some(8), v);
		break;
	case 1:
		add("%.*e", (int) some(8), v);
		break;
	case 2:
		add("%.17g", v);
		break;
	default:
		add("%.*g", 1 + (int) some(6), v);
	}
	/* The zero in front of the point can be left out. */
	char *zero = text + start + (text[start] == '-');
	if (zero[0] == '0' && zero[1] == '.' && some(2)) {
		memmove(zero, zero + 1, strlen(zero));
		length--;
	}
	return strtod(text + start, NULL);
}

static int
close_to(double a, double b, double relative)
{
	return fabs(a - b) <= relative * fmax(fabs(a), fabs(b));
}

static void
numbers(void)
{
	length = 0;
	add("%s", PICK("", " ", "\n\t", "\r  "));
	double expected;
	if (some(4)) {
		expected = add_number(real(-1, 1) * pow(10, real(-12, 12)));
	} else {
		/* Many digits, or powers at the end of what is possible */
		const size_t start = length;
		add("%s", PICK("", "-", "+"));
		for (int i = some(30); i >= 0; i--)
			add("%u", some(10));
		if (some(2))
			add(".");
		for (int i = some(30); i > 0; i--)
			add("%u", some(10));
		if (some(2))
			add("%s%s%u", PICK("e", "E"), PICK("", "-", "+"), some(some(2) ? 340 : 30));
		expected = strtod(text + start, NULL);
	}
	const size_t end = length;
	int digits = 0, exponent = 0;
	for (size_t i = 0; i < end; i++) {
		digits += text[i] >= '0' && text[i] <= '9';
		exponent |= (text[i] | 32) == 'e';
	}
	add("%s", PICK("", " ", ",", "-1", "+", "em", "ex", "q", "%"));
	/* What follows may be read at the same time. */
	if (some(4))
		add("%s", PICK(" 12.5 8,3 -7.25 0.1", "                ", "L10.75.5-3e2 1 0 0", "zzzzzzzzzzzzzzzzzzz"));
	Text t = copied();
	double v = 0;
	const int found = read_number(&t, &v);
	/* All digits are written, so a second point doesn't belong to it. */
	const double relative = digits <= 15 && !exponent ? 0 : 1e-15;
	if (found != isfinite(expected) || (found && (t.at != end || !close_to(v, expected, relative))))
		if (!(fabs(expected) < 1e-300 && fabs(v) < 1e-300))
			fail("number %.*s: %d %.17g %.17g, %zu of %zu", (int) length, text, found, v, expected, t.at, end);
	free((char *) t.data);
	for (int i = 0; i < 9; i++) {
		static const char *const wrong[] = { "", "-", "+", ".", "-.", "e5", "1e", "2e+", "x" };
		Text w = { wrong[i], 0, strlen(wrong[i]) };
		if (read_number(&w, &v))
			fail("%s isn't a number", wrong[i]);
	}
}

/* CSS Color, 7.1: how to convert HSL colors to sRGB */
static double
hue_part(double h, double s, double l, int n)
{
	const double k = fmod(n + h / 30, 12), a = s * fmin(l, 1 - l);
	return l - a * fmax(-1, fmin(fmin(k - 3, 9 - k), 1));
}

static void
colors_of_css(void)
{
	static const struct {
		const char *name;
		uint8_t c[4];
	} names[] = {
		{ "aliceblue", { 240, 248, 255, 255 } }, { "yellowgreen", { 154, 205, 50, 255 } }, { "Red", { 255, 0, 0, 255 } },
		{ "rebeccapurple", { 102, 51, 153, 255 } }, { "TRANSPARENT", { 0, 0, 0, 0 } }, { "tan", { 210, 180, 140, 255 } },
		{ "lightgoldenrodyellow", { 250, 250, 210, 255 } }, { "lime", { 0, 255, 0, 255 } }, { "green", { 0, 128, 0, 255 } },
	};
	const char *const comma = PICK(",", " , ", " ", ", ");
	const int alpha = some(2), kind = some(6), percent = some(2);
	double c[4] = { some(256), some(256), some(256), alpha ? some(256) : 255 }, off = 0;
	length = 0;
	add("%s", PICK("", " ", "\n"));
	switch (kind) {
	case 0:
		add("#");
		for (int i = 0; i < 3 + alpha; i++)
			add(some(2) ? "%02x" : "%02X", (unsigned) c[i]);
		break;
	case 1:
		add("#");
		for (int i = 0; i < 3 + alpha; i++) {
			const unsigned digit = some(16);
			c[i] = 17 * digit;
			add(some(2) ? "%x" : "%X", digit);
		}
		break;
	case 2:
		{
			const int i = some(sizeof(names) / sizeof(names[0]));
			add("%s", names[i].name);
			for (int k = 0; k < 4; k++)
				c[k] = names[i].c[k];
			break;
		}
	case 3:
	case 4:
		off = 0.5;
		add("%s(%s", PICK("rgb", "rgba", "RGB"), PICK("", " "));
		for (int i = 0; i < 3; i++) {
			c[i] = real(-20, 280);
			add(percent ? "%.9f%%%s" : "%.9f%s", percent ? c[i] / 2.55 : c[i], i < 2 ? comma : "");
		}
		break;
	default:
		{
			const double h = real(-720, 720), s = real(0, 1), l = real(0, 1), hue = fmod(fmod(h, 360) + 360, 360);
			const char *unit = PICK("", "deg", "DEG", "rad", "grad", "turn");
			const double angle = h * (*unit == 'r' ? M_PI / 180 : *unit == 'g' ? 10. / 9 : *unit == 't' ? 1. / 360 : 1);
			off = 0.5;
			add("%s(%.12f%s%s%.9f%%%s%.9f%%", PICK("hsl", "hsla", "Hsl"), angle, unit, comma, s * 100, comma, l * 100);
			c[0] = 255 * hue_part(hue, s, l, 0);
			c[1] = 255 * hue_part(hue, s, l, 8);
			c[2] = 255 * hue_part(hue, s, l, 4);
		}
	}
	if (kind >= 3) {
		const int part = some(2);
		if (alpha)
			add(part ? "%s%.9f%%" : "%s%.9f", PICK(",", " / ", " , "), c[3] / 255 * (part ? 100 : 1));
		add("%s)", PICK("", " "));
	}
	const size_t end = length;
	add("%s", PICK("", " ", ";"));
	Text t = copied();
	uint8_t found[4];
	if (!read_color(&t, found) || t.at != end)
		fail("color %.*s: not read, %zu of %zu", (int) length, text, t.at, end);
	else
		for (int i = 0; i < 4; i++)
			if (fabs(found[i < 3 ? 2 - i : 3] - fmin(fmax(c[i], 0), 255)) > (i < 3 ? off : 0) + 1e-5)
				fail("color %.*s: %d is %d instead of %.2f", (int) length, text, i, found[i < 3 ? 2 - i : 3], c[i]);
	free((char *) t.data);
	for (int i = 0; i < 9; i++) {
		static const char *const wrong[] = { "", "#", "#ab", "#12345", "#1234567", "#123456789", "rgb(1,2)", "blu", "rgb 1,2,3" };
		Text w = { wrong[i], 0, strlen(wrong[i]) };
		if (read_color(&w, found))
			fail("%s isn't a color", wrong[i]);
	}
}

/* Each step of a list of transforms applies to what the ones behind it did. */
static void
transforms(void)
{
	struct {
		int kind, count;
		double v[6];
	} steps[4];
	static const char *const names[] = { "matrix", "translate", "scale", "rotate", "skewX", "skewY" };
	const int n = some(5);
	length = 0;
	for (int i = 0; i < n; i++) {
		const int kind = some(6), count = (int[]) { 6, 1 + some(2), 1 + some(2), some(2) ? 1 : 3, 1, 1 }[kind];
		steps[i].kind = kind;
		steps[i].count = count;
		add("%s%s%s(%s", PICK("", " ", "\n"), names[kind], PICK("", " "), PICK("", " "));
		for (int k = 0; k < count; k++) {
			steps[i].v[k] = add_number(kind == 3 && !k && some(2) ? 90. * ((int) some(9) - 4) : real(-60, 60));
			if (kind == 1) {
				const char *unit = PICK("", "px", "em", "pt", "%");
				add("%s", unit);
				/* The viewport is 80 across and 40 high. */
				steps[i].v[k] *= *unit == '%' ? (k ? 0.4 : 0.8) : *unit == 'e' ? 12 : !strcmp(unit, "pt") ? 4. / 3 : 1;
			} else if (kind >= 3 && !k) {
				const char *unit = PICK("", "deg", "GRAD");
				add("%s", unit);
				if (*unit == 'G')
					steps[i].v[k] *= 0.9;
			}
			add("%s", k + 1 < count ? PICK(",", " ", " , ") : PICK("", " "));
		}
		add(")%s", PICK("", " ", ",", " , "));
	}
	Text t = copied();
	TransformList list;
	if (!read_transform(&t, 12, &list) || t.at != length) {
		fail("transform %.*s: not read, %zu", (int) length, text, t.at);
	} else {
		const Transform m = transform_in(&list, 80, 40);
		const Point p = { real(-50, 50), real(-50, 50) }, found = apply(&m, p);
		double x = p.x, y = p.y;
		for (int i = n; i--;) {
			const double *v = steps[i].v, count = steps[i].count, left = x, top = y, angle = v[0] * M_PI / 180;
			switch (steps[i].kind) {
			case 0:
				x = v[0] * left + v[2] * top + v[4];
				y = v[1] * left + v[3] * top + v[5];
				break;
			case 1:
				x += v[0];
				y += count > 1 ? v[1] : 0;
				break;
			case 2:
				x *= v[0];
				y *= count > 1 ? v[1] : v[0];
				break;
			case 3:
				{
					const double cx = count > 1 ? v[1] : 0, cy = count > 1 ? v[2] : 0;
					x = cx + cos(angle) * (left - cx) - sin(angle) * (top - cy);
					y = cy + sin(angle) * (left - cx) + cos(angle) * (top - cy);
					break;
				}
			case 4:
				x += tan(angle) * top;
				break;
			default:
				y += tan(angle) * left;
			}
		}
		if (hypot(found.x - x, found.y - y) > 1e-9 * (1 + 1e6 * n + hypot(x, y)))
			fail("transform %.*s: %g %g instead of %g %g", (int) length, text, found.x, found.y, x, y);
	}
	free((char *) t.data);
	for (int i = 0; i < 8; i++) {
		static const char *const wrong[] = { "rotate(4", "rotate(1 2)", "scale()", "matrix(1 2 3 4 5)", "move(1)", "scale(1 2 3)",
			"translate 3 4", "scale(1) x" };
		Text w = { wrong[i], 0, strlen(wrong[i]) };
		if (read_transform(&w, 12, &list))
			fail("%s isn't a transform", wrong[i]);
	}
}

/* Write a list of numbers with as few or many separators as possible. */
static void
add_numbers(const double *v, int n, double *read)
{
	for (int i = 0; i < n; i++) {
		const int digit = length && (is_digit(text[length - 1]) || text[length - 1] == '.');
		const size_t at = length;
		size_t whole = at;
		while (whole && is_digit(text[whole - 1]))
			whole--;
		const int fraction = whole && strchr(".e-+", text[whole - 1]) && whole > 1 && text[whole - 1] != '-';
		add(" ");
		read[i] = add_number(v[i]);
		/* The space isn't necessary behind a letter, in front of a sign, or in
		 * front of a point if the number before can't have another one. */
		if ((!digit || text[at + 1] == '-' || (text[at + 1] == '.' && fraction)) && some(2)) {
			memmove(text + at, text + at + 1, strlen(text + at));
			length--;
		} else if (digit) {
			text[at] = " ,\n"[some(3)];
		}
	}
}

/* Whether a point is on an arc from a to b, as the specification of SVG
 * defines it by its center and angles */
typedef struct {
	double cx, cy, rx, ry, turned, start, sweep;
} Ellipse;

static Ellipse
ellipse(Point a, Point b, double rx, double ry, double degrees, int large, int sweep)
{
	/* Appendix B.2.4 */
	const double angle = degrees * M_PI / 180, c = cos(angle), s = sin(angle);
	rx = fabs(rx);
	ry = fabs(ry);
	const double x = c * (a.x - b.x) / 2 + s * (a.y - b.y) / 2, y = -s * (a.x - b.x) / 2 + c * (a.y - b.y) / 2;
	const double size = x * x / rx / rx + y * y / ry / ry;
	if (size > 1) {
		rx *= sqrt(size);
		ry *= sqrt(size);
	}
	const double top = rx * rx * ry * ry - rx * rx * y * y - ry * ry * x * x, bottom = rx * rx * y * y + ry * ry * x * x;
	const double k = (large == sweep ? -1 : 1) * sqrt(fmax(top, 0) / bottom), u = k * rx * y / ry, v = -k * ry * x / rx;
	Ellipse e = { c * u - s * v + (a.x + b.x) / 2, s * u + c * v + (a.y + b.y) / 2, rx, ry, angle, 0, 0 };
	e.start = atan2((y - v) / ry, (x - u) / rx);
	e.sweep = atan2((-y - v) / ry, (-x - u) / rx) - e.start;
	if (sweep && e.sweep < 0)
		e.sweep += 2 * M_PI;
	if (!sweep && e.sweep > 0)
		e.sweep -= 2 * M_PI;
	return e;
}

static Point
on_ellipse(const Ellipse *e, double t)
{
	const double a = e->start + e->sweep * t, x = e->rx * cos(a), y = e->ry * sin(a);
	return (Point) { e->cx + cos(e->turned) * x - sin(e->turned) * y, e->cy + sin(e->turned) * x + cos(e->turned) * y };
}

static Point
on_cubic(const Point p[4], double t)
{
	const double u = 1 - t, w[4] = { u * u * u, 3 * u * u * t, 3 * u * t * t, t * t * t };
	Point sum = { 0, 0 };
	for (int i = 0; i < 4; i++) {
		sum.x += w[i] * p[i].x;
		sum.y += w[i] * p[i].y;
	}
	return sum;
}

static double
distance(Point a, Point b)
{
	return hypot(a.x - b.x, a.y - b.y);
}

/* Write a path in one of the many ways, and compare what is read. */
static void
paths(void)
{
	static struct {
		int kind;
		Point p[3];
		int arc;                    /* the first of several curves for this ellipse */
		Ellipse e;
	} steps[64];
	int n = 0, count = 1 + some(40), command = 0, last = 0;
	Point now = { 0, 0 }, start = now, control = now;
	length = 0;
	for (int i = 0; i < count; i++) {
		int kind = i ? "mlhvcsqtaz"[some(10)] : 'm';
		const int relative = some(2), letter = relative ? kind : kind - 32;
		const Point o = relative ? now : (Point) { 0, 0 };
		/* The letter can be left out if it is the same again, or for lines
		 * behind a move. */
		const int same = i && kind != 'z' && kind != 'm' && (command == letter || (command == letter + 1 && kind == 'l'));
		if (!same || some(2)) {
			add("%s%c", PICK("", " ", "\n"), letter);
			command = letter;
		}
		double v[7], r[7];
		for (int k = 0; k < 7; k++)
			v[k] = real(-40, 40);
		if (steps[n].kind = 0, steps[n].arc = 0, kind == 'z') {
			if (last != 'z')
				steps[n++].kind = PATH_CLOSE;
			now = start;
		} else if (kind == 'h' || kind == 'v') {
			add_numbers(v, 1, r);
			if (kind == 'h')
				now.x = o.x + r[0];
			else
				now.y = o.y + r[0];
			steps[n].kind = PATH_LINE;
			steps[n++].p[0] = now;
		} else if (kind == 'a') {
			const Point from = now;
			if (!some(8))
				v[some(2)] = 0;
			else if (!some(8)) {
				v[0] = 1e-6;
				v[1] = 2e-6;
			}
			add_numbers(v, 3, r);
			const int large = some(2), sweep = some(2);
			add("%s%d%s%d", PICK(" ", ",", "\n"), large, PICK("", " ", ",", " , "), sweep);
			if (some(2))
				add(" ");
			else
				v[5] = 0.5 + some(9);
			/* A digit directly behind the flag is the next number. */
			const size_t at = length;
			add("%.3f", v[5]);
			now.x = o.x + strtod(text + at, NULL);
			add_numbers(v + 6, 1, r + 6);
			now.y = o.y + r[6];
			steps[n].p[0] = now;
			if (r[0] == 0 || r[1] == 0 || distance(from, now) < 1e-9) {
				steps[n++].kind = PATH_LINE;
			} else {
				steps[n].kind = PATH_CUBIC;
				steps[n].arc = 1;
				steps[n++].e = ellipse(from, now, r[0], r[1], r[2], large, sweep);
			}
		} else {
			const int points = kind == 'c' ? 3 : kind == 's' || kind == 'q' ? 2 : 1, smooth = kind == 's' || kind == 't';
			Point *const p = steps[n].p;
			add_numbers(v, 2 * points, r);
			if (smooth) {
				const int follows = kind == 's' ? last == 'c' || last == 's' : last == 'q' || last == 't';
				p[0] = follows ? (Point) { 2 * now.x - control.x, 2 * now.y - control.y } : now;
			}
			for (int k = 0; k < points; k++)
				p[k + smooth] = (Point) { o.x + r[2 * k], o.y + r[2 * k + 1] };
			now = p[points + smooth - 1];
			steps[n].kind = kind == 'm' ? PATH_MOVE : kind == 'l' ? PATH_LINE : points + smooth == 3 ? PATH_CUBIC : PATH_QUAD;
			control = p[points + smooth - 2 + (points + smooth < 2)];
			n++;
			if (kind == 'm')
				start = now;
		}
		last = kind;
	}
	add("%s", PICK("", " ", "\n"));
	Path path = { .text = copied() };
	Point p[4] = { { 0, 0 } };
	for (int i = 0; i < n; i++) {
		int kind = path_step(&path, p + 1);
		static const int points[] = { 0, 1, 1, 2, 3, 0 };
		if (kind != steps[i].kind) {
			fail("path %.*s: step %d is %d instead of %d", (int) length, text, i, kind, steps[i].kind);
			break;
		}
		if (steps[i].arc) {
			/* As many curves as it takes, which end where the arc does */
			const double r = fmax(steps[i].e.rx, steps[i].e.ry), near = 1e-5 * r + 1e-6;
			const int pieces = path.pieces + 1;
			for (int k = 0; k < pieces; k++) {
				if (k && (kind = path_step(&path, p + 1)) != PATH_CUBIC)
					fail("path %.*s: the arc of step %d ends early", (int) length, text, i);
				for (int j = 0; j <= 8; j++) {
					/* The angles are nearly even along a curve, but not quite. */
					const Point q = on_cubic(p, j / 8.);
					double least = 1e9;
					for (int m = -8; m <= 8; m++)
						least = fmin(least, distance(q, on_ellipse(&steps[i].e, (k + j / 8. + m * 1e-4) / pieces)));
					if (least > near + r * 3e-4)
						fail("path %.*s: the arc of step %d is %g away", (int) length, text, i, least);
				}
				p[0] = p[3];
			}
			if (distance(p[3], steps[i].p[0]) > 1e-9)
				fail("path %.*s: the arc of step %d ends elsewhere", (int) length, text, i);
			continue;
		}
		for (int k = 0; k < points[kind]; k++)
			if (distance(p[1 + k], steps[i].p[k]) > 1e-9)
				fail("path %.*s: step %d is at %g %g instead of %g %g", (int) length, text, i, p[1 + k].x, p[1 + k].y,
					steps[i].p[k].x, steps[i].p[k].y);
		p[0] = path.now;
	}
	if (!failures && path_step(&path, p) != PATH_END)
		fail("path %.*s doesn't end", (int) length, text);
	free((char *) path.text.data);
}

/* The area of a polygon within one pixel, by cutting off what is outside of
 * its four edges. It is negative if the polygon goes clockwise. */
static double
area(const Point *polygon, int n, int x, int y)
{
	static Point a[2][4096];
	Point *from = a[0], *to = a[1];
	for (int i = 0; i < n; i++)
		from[i] = (Point) { polygon[i].x - x, polygon[i].y - y };
	for (int edge = 0; edge < 4 && n; edge++) {
		int m = 0;
		for (int i = 0; i < n; i++) {
			const Point p = from[i], q = from[i + 1 < n ? i + 1 : 0];
			const double d = (double[]) { p.x, 1 - p.x, p.y, 1 - p.y }[edge], e = (double[]) { q.x, 1 - q.x, q.y, 1 - q.y }[edge];
			if (d >= 0)
				to[m++] = p;
			if ((d >= 0) != (e >= 0))
				to[m++] = (Point) { p.x + (q.x - p.x) * d / (d - e), p.y + (q.y - p.y) * d / (d - e) };
		}
		Point *const t = from;
		from = to;
		to = t;
		n = m;
	}
	double sum = 0;
	for (int i = 0; i < n; i++) {
		const Point p = from[i], q = from[i + 1 < n ? i + 1 : 0];
		sum += (q.x * p.y - p.x * q.y) / 2;
	}
	return sum;
}

/* Compare the cells with the exact areas of these polygons. A line may add
 * this error to each pixel that it goes through. */
static void
compare_cover(Cover *c, const Point *polygon, const int *ends, int count, double off, const char *what)
{
	for (int y = 0; y < c->height; y++) {
		uint32_t sum = 0;
		for (int x = 0; x < c->width; x++) {
			const uint32_t cell = c->cells[y * (c->width + 2) + x];
			if (cell && !(x >= c->drawn.left && x < c->drawn.right && y >= c->drawn.top && y < c->drawn.bottom))
				fail("%s: %d %d is outside of the bounds", what, x, y);
			sum += cell;
			double exact = 0, lines = 0;
			for (int i = 0, from = 0; i < count; from = ends[i++]) {
				exact += area(polygon + from, ends[i] - from, x, y);
				for (int k = from; k < ends[i]; k++) {
					const Point p = polygon[k], q = polygon[k + 1 < ends[i] ? k + 1 : from];
					lines += fmin(p.x, q.x) <= x + 1 && fmax(p.x, q.x) >= x && fmin(p.y, q.y) <= y + 1 && fmax(p.y, q.y) >= y;
				}
			}
			const double found = (double) (int32_t) sum / FULL;
			if (fabs(found - exact) > off * lines + 1e-9)
				fail("%s: %d %d of %d %d is covered %.5f instead of %.5f, %g lines", what, x, y, c->width, c->height, found, exact, lines);
		}
	}
}

static Cover
new_cover(int width, int height)
{
	Cover c = { .cells = calloc((width + 2) * height, sizeof(uint32_t)), .width = width, .height = height };
	cover_begin(&c);
	return c;
}

static void
polygons(void)
{
	static Point p[64];
	Cover c = new_cover(1 + some(12), 1 + some(12));
	int ends[4], n = 0;
	const int count = 1 + some(4);
	/* Nearly always, some of it is outside of the picture. */
	const double beyond = some(3) ? 1 : some(2) ? 30 : 1e5;
	const int grid = some(3) ? 1 : some(2) ? 64 : 256;
	for (int i = 0; i < count; i++) {
		const int from = n;
		for (int k = 1 + some(12); k; k--, n++) {
			p[n].x = floor(real(-beyond, c.width + beyond) * PLACES / grid) * grid / PLACES;
			p[n].y = floor(real(-beyond, c.height + beyond) * PLACES / grid) * grid / PLACES;
			if (n > from && !some(4))
				p[n].x = p[n - 1].x;
			else if (n > from && !some(4))
				p[n].y = p[n - 1].y;
			if (n > from)
				cover_line(&c, p[n]);
			else
				cover_move(&c, p[n]);
		}
		ends[i] = n;
	}
	cover_close(&c);
	compare_cover(&c, p, ends, count, 1.5 / PLACES, "polygon");
	free(c.cells);
}

/* The whole path backwards on top of it leaves nothing. */
static void
opposites(void)
{
	Cover c = new_cover(1 + some(30), 1 + some(30));
	Point p[20];
	const int n = 2 + some(18);
	for (int i = 0; i < n; i++)
		p[i] = (Point) { real(-9, c.width + 9), real(-9, c.height + 9) };
	cover_move(&c, p[0]);
	for (int i = 1; i < n; i++)
		cover_line(&c, p[i]);
	cover_move(&c, p[n - 1]);
	for (int i = n - 1; i--;)
		cover_line(&c, p[i]);
	cover_close(&c);
	for (int i = 0; i < (c.width + 2) * c.height; i++)
		if (i % (c.width + 2) < c.width && c.cells[i])
			fail("opposite lines leave %d at %d of %d %d", (int) c.cells[i], i, c.width, c.height);
	free(c.cells);
}

/* Lines that are kept and then drawn in bands of rows are the same as if they are drawn at once. Without enough room
 * for them, this is known. */
static void
bands(void)
{
	Cover all = new_cover(1 + some(30), 1 + some(60)), keeps = all;
	Edges k = { 0 };
	keeps.kept = &k;
	keeps.cells = NULL;
	keeps.crisp = all.crisp = !some(4);
	/* Rarely, there isn't enough memory for them. */
	const int full = !some(8), n = 2 + (full || some(99) ? some(40) : some(4000));
	if (full)
		k = (Edges) { .edges = malloc(sizeof(Edge) * MOST_EDGES), .count = MOST_EDGES - some(20), .room = MOST_EDGES };
	const int before = k.count;
	const double beyond = some(3) ? 9 : 1e7;
	for (int i = 0; i < n; i++) {
		const Point p = { real(-beyond, all.width + beyond), some(3) ? real(-beyond, all.height + beyond) : some(all.height + 1) };
		Cover *const both[] = { &all, &keeps };
		const int line = i && some(6);
		for (int j = 0; j < 2; j++)
			if (line)
				cover_line(both[j], p);
			else
				cover_move(both[j], p);
	}
	cover_close(&all);
	cover_close(&keeps);
	if (k.count > k.room || k.count < before || (k.lost && k.count < MOST_EDGES))
		fail("%d lines in room for %d", k.count, k.room);
	for (int top = 0, rows; top < all.height && !full; top += rows) {
		rows = 1 + some(all.height - top);
		Cover part = new_cover(all.width, rows);
		part.crisp = all.crisp;
		cover_kept(&part, &k, top);
		for (int y = 0; y < rows; y++)
			for (int x = 0; x < all.width; x++)
				if (part.cells[y * (all.width + 2) + x] != all.cells[(top + y) * (all.width + 2) + x])
					fail("kept lines: cell %d %d of %d %d is different in the rows from %d on", x, top + y, all.width, all.height, top);
				else if (part.cells[y * (all.width + 2) + x] && (y < part.drawn.top || y >= part.drawn.bottom || x < part.drawn.left || x >= part.drawn.right))
					fail("kept lines: cell %d %d is outside of what is drawn", x, y);
		free(part.cells);
	}
	free(k.edges);
	free(all.cells);
}

static void
curves(void)
{
	static Point p[4000];
	Cover c = new_cover(1 + some(16), 1 + some(16));
	const double beyond = some(3) ? 2 : 40;
	Point k[4];
	for (int i = 0; i < 4; i++)
		k[i] = (Point) { real(-beyond, c.width + beyond), real(-beyond, c.height + beyond) };
	const int quad = some(2);
	cover_move(&c, k[0]);
	if (quad) {
		cover_quad(&c, k[1], k[2]);
		k[3] = k[2];
		k[2] = (Point) { (k[3].x + 2 * k[1].x) / 3, (k[3].y + 2 * k[1].y) / 3 };
		k[1] = (Point) { (k[0].x + 2 * k[1].x) / 3, (k[0].y + 2 * k[1].y) / 3 };
	} else {
		cover_cubic(&c, k[1], k[2], k[3]);
	}
	cover_close(&c);
	int n = 0;
	for (; n < 1000; n++)
		p[n] = on_cubic(k, n / 999.);
	/* The curve can be up to 1/32 away along the whole pixel, for each of the
	 * times that it goes through there. */
	double most = 0;
	for (int y = 0; y < c.height; y++) {
		uint32_t sum = 0;
		for (int x = 0; x < c.width; x++) {
			sum += c.cells[y * (c.width + 2) + x];
			most = fmax(most, fabs((double) (int32_t) sum / FULL - area(p, n, x, y)));
		}
	}
	if (most > 0.1)
		fail("curve: %.4f away in %d %d", most, c.width, c.height);
	free(c.cells);
}

/* A shape of an icon: what is written about it, and its exact outline */
typedef struct {
	char text[4096];
	Point p[4000];
	int ends[8], count, even_odd;
	uint8_t color[3];
	double opacity;
} Shape;

static void
add_corner(Shape *s, const Transform *m, double x, double y)
{
	s->p[s->ends[s->count]++] = apply(m, (Point) { x, y });
}

/* Attributes in any order, with either kind of quotes */
static void
add_attributes(char (*list)[2048], int n)
{
	for (; n; n--) {
		const int i = some(n);
		const char quote = "'\""[some(2)];
		const size_t name = strcspn(list[i], "=");
		add("%s%.*s%s=%s%c%s%c", PICK(" ", "\n", "  "), (int) name, list[i], PICK("", " "), PICK("", " "), quote, list[i] + name + 1, quote);
		memcpy(list[i], list[n - 1], sizeof(*list));
	}
}

static void
new_shape(Shape *s, const Transform *outer, int even_odd, double scale)
{
	static char list[16][2048];
	int n = 0;
	length = 0;
	s->count = s->ends[0] = 0;
	const Transform own = { some(4) ? 1 : real(-1, 1), some(4) ? 0 : real(-1, 1), some(4) ? 0 : real(-1, 1), some(4) ? 1 : real(-1, 1),
		real(-5, 5), real(-5, 5) };
	Transform m = *outer;
	if (some(2)) {
		m = combine(outer, &own);
		sprintf(list[n++], "transform=matrix(%.17g %.17g %.17g %.17g %.17g %.17g)", own.a, own.b, own.c, own.d, own.e, own.f);
	}
	m = combine(&(Transform) { scale, 0, 0, scale, 0, 0 }, &m);
	for (int i = 0; i < 3; i++)
		s->color[i] = some(256);
	sprintf(list[n++], "fill=#%02x%02x%02x", s->color[0], s->color[1], s->color[2]);
	s->opacity = 1;
	for (int i = 0; i < 2; i++)
		if (!some(3)) {
			const double v = some(9) / 8.;
			s->opacity *= v;
			sprintf(list[n++], "%s=%g", i ? "opacity" : "fill-opacity", v);
		}
	s->even_odd = even_odd;
	if (some(2)) {
		s->even_odd = some(2);
		sprintf(list[n++], "fill-rule=%s", s->even_odd ? "evenodd" : "nonzero");
	}
	if (!some(4))
		sprintf(list[n++], "id=a%u", some(100));
	if (!some(4))
		sprintf(list[n++], "clip-rule=evenodd");
	const char *name = "path";
	if (some(2)) {
		/* Several subpaths, which can be left open */
		char *d = list[n++];
		d += sprintf(d, "d=");
		for (int i = 1 + some(3); i; i--) {
			Point k[4] = { { real(-6, 42), real(-6, 42) } };
			const Point start = k[0];
			d += sprintf(d, "M%.17g %.17g", k[0].x, k[0].y);
			add_corner(s, &m, k[0].x, k[0].y);
			for (int step = 1 + some(4); step; step--) {
				for (int j = 1; j < 4; j++)
					k[j] = (Point) { real(-6, 42), real(-6, 42) };
				if (some(2)) {
					k[1] = k[3];
					d += sprintf(d, "L%.17g %.17g", k[3].x, k[3].y);
					add_corner(s, &m, k[3].x, k[3].y);
				} else {
					d += sprintf(d, "C%.17g %.17g %.17g %.17g %.17g %.17g", k[1].x, k[1].y, k[2].x, k[2].y, k[3].x, k[3].y);
					for (int j = 1; j <= 200; j++) {
						const Point p = on_cubic(k, j / 200.);
						add_corner(s, &m, p.x, p.y);
					}
				}
				k[0] = k[3];
			}
			if (some(2)) {
				d += sprintf(d, "z");
				/* The next subpath can go on from its start. */
				if (i > 1 && some(2)) {
					const Point p = { real(0, 36), real(0, 36) }, q = { real(0, 36), real(0, 36) };
					d += sprintf(d, "L%.17g %.17g %.17g %.17g", p.x, p.y, q.x, q.y);
					s->ends[s->count + 1] = s->ends[s->count];
					s->count++;
					add_corner(s, &m, start.x, start.y);
					add_corner(s, &m, p.x, p.y);
					add_corner(s, &m, q.x, q.y);
				}
			}
			s->ends[s->count + 1] = s->ends[s->count];
			s->count++;
		}
	} else {
		const int kind = some(3);
		name = (const char *[]) { "rect", "circle", "ellipse" }[kind];
		double x = real(-5, 30), y = real(-5, 30), w = real(0, 30), h = real(0, 30), rx = real(0, 20), ry = real(0, 20);
		if (!kind) {
			const int round = some(4);
			sprintf(list[n++], "x=%.17g", x);
			sprintf(list[n++], "y=%.17g", y);
			sprintf(list[n++], "width=%.17g", w);
			sprintf(list[n++], "height=%.17g", h);
			/* If there is only one radius, it is that for both axes. */
			if (round & 1)
				sprintf(list[n++], "rx=%.17g", rx);
			if (round & 2)
				sprintf(list[n++], "ry=%.17g", ry);
			rx = round & 1 ? rx : round & 2 ? ry : 0;
			ry = round & 2 ? ry : rx;
			rx = fmin(rx, w / 2);
			ry = fmin(ry, h / 2);
		} else {
			if (kind == 1)
				ry = rx;
			sprintf(list[n++], "cx=%.17g", x);
			sprintf(list[n++], "cy=%.17g", y);
			sprintf(list[n++], kind == 1 ? "r=%.17g" : "rx=%.17g", rx);
			if (kind == 2)
				sprintf(list[n++], "ry=%.17g", ry);
			x -= rx;
			y -= ry;
			w = 2 * rx;
			h = 2 * ry;
		}
		for (int i = 0; i < 4; i++) {
			const double cx = i == 1 || i == 2 ? x + rx : x + w - rx, cy = i < 2 ? y + h - ry : y + ry;
			for (int j = 0; j <= 50; j++)
				add_corner(s, &m, cx + rx * cos((i + j / 50.) * M_PI / 2), cy + ry * sin((i + j / 50.) * M_PI / 2));
		}
		s->ends[++s->count] = 0;
	}
	add("<%s", name);
	add_attributes(list, n);
	if (some(3))
		add("%s/>", PICK("", " "));
	else
		add("%s>%s</%s%s>", PICK("", " "), PICK("", "\n"), name, PICK("", " "));
	memcpy(s->text, text, length + 1);
}

/* ---- Whole files ---- */

enum { READ_AGAIN = 2 };          /* groups of codes, for the price */
/* Pictures inside of a file have a red left half and a blue right one. The real
 * decoders have their own checks. */
int
decode_picture(uint8_t *file, size_t bytes, int across, int down, Picture *p)
{
	const int damaged = bytes < 33;
	p->again = READ_AGAIN;
	free(file);
	if (damaged)
		return 422;
	const double scale = fmin(1, fmin((double) across / p->width, (double) down / p->height));
	p->across = 1 + (int) ((p->width - 1) * scale);
	p->down = 1 + (int) ((p->height - 1) * scale);
	p->pixels = malloc(sizeof(uint32_t) * p->across * p->down);
	for (int i = 0; i < p->across * p->down; i++)
		p->pixels[i] = i % p->across < p->across / 2 ? 0xffff0000 : 0xff0000ff;
	return 0;
}

static Drawing
draw_file(int width, int height, int needed)
{
	char *data = malloc(length + !length);
	memcpy(data, text, length);
	Drawing g;
	const int status = open_drawing(&g, data, length, width, height, needed);
	if (status)
		g.status = status;
	return g;
}

enum { EDGE = 40 };

/* A file with this content, drawn with 40 × 40 pixels */
static Drawing
draw_content(const char *content)
{
	length = 0;
	add("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 40 40\">%s</svg>", content);
	return draw_file(EDGE, EDGE, DRAW_PIXELS | DRAW_VECTOR);
}

/* Put the file in the text into another one, as a picture that fills it. */
static void
put_inside(const char *more)
{
	static char inner[sizeof(text)];
	const size_t n = length;
	memcpy(inner, text, n);
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'><g fill='lime' stroke='red' id='x'><image width='36' height='36' %s href='data:image/svg+xml,", more);
	for (size_t i = 0; i < n; i++)
		add((inner[i] && strchr("%#<>&'\"", inner[i])) || inner[i] < ' ' || inner[i] > '~' ? "%%%02X" : "%c", (uint8_t) inner[i]);
	add("'/></g></svg>");
}

/* Random shapes: first each of them on its own, and then all on top of each
 * other */
static void
icons(void)
{
	static Shape shapes[4];
	const int edge = 1 + some(some(8) ? 20 : 60), n = 1 + some(4), group = some(2), rule = group && some(2);
	const Transform outer = group ? (Transform) { real(0.5, 1), real(-0.5, 0.5), real(-0.5, 0.5), real(0.5, 1), real(-5, 5), real(-5, 5) } : unchanged;
	Drawing drawn[5];
	for (int i = 0; i <= n; i++) {
		if (i < n)
			new_shape(&shapes[i], &outer, rule, edge / 36.);
		length = 0;
		add("<svg %s xmlns='http://www.w3.org/2000/svg' viewBox=\"0 0 36 36\"%s>%s", PICK("", "xml:space='preserve'"),
			PICK("", " xmlns:xlink=\"http://www.w3.org/1999/xlink\"", " id='x' "), PICK("", "\n  "));
		if (group)
			add("<g transform='matrix(%.17g,%.17g,%.17g,%.17g,%.17g,%.17g)' fill-rule='%s'>", outer.a, outer.b, outer.c, outer.d,
				outer.e, outer.f, rule ? "evenodd" : "nonzero");
		for (int k = i < n ? i : 0; k <= smaller(i, n - 1); k++)
			add("%s%s", shapes[k].text, PICK("", "\n"));
		add("%s</svg>%s", group ? "</g>" : "", PICK("", "\n"));
		drawn[i] = draw_file(edge, edge, DRAW_PIXELS);
		if (drawn[i].status || drawn[i].width != edge || drawn[i].height != edge) {
			fail("icon %.*s: %d", (int) length, text, drawn[i].status);
			for (; i >= 0; i--)
				close_drawing(&drawn[i]);
			return;
		}
		if (i == n)
			continue;
		const Shape *s = &shapes[i];
		for (int at = 0; at < edge * edge; at++) {
			double exact = 0;
			for (int k = 0, from = 0; k < s->count; from = s->ends[k++])
				exact += area(s->p + from, s->ends[k] - from, at % edge, at / edge);
			exact = fabs(exact);
			exact = s->even_odd ? fabs(exact - 2 * floor(exact / 2 + 0.5)) : fmin(exact, 1);
			const uint8_t *found = (const uint8_t *) &drawn[i].pixels[at];
			/* Eight levels, and a tolerance for the curves */
			if (fabs(found[3] - 255 * exact * s->opacity) > 255 * s->opacity * (0.5 / 8 + 0.06) + 1)
				fail("icon %.*s of %d: %d %d has the opacity %d instead of %.2f", (int) length, text, edge, at % edge, at / edge,
					found[3], 255 * exact * s->opacity);
			/* Each rounding of a color that is multiplied with alpha, and the
			 * one of alpha itself, moves it by up to half a unit. There is
			 * only one of them for an opaque shape. */
			for (int k = 0; k < 3; k++)
				if (found[3] && abs(found[2 - k] - s->color[k]) > (s->opacity < 1 ? 383 : 128) / found[3] + 1)
					fail("icon %.*s: %d has the color %d instead of %d", (int) length, text, at, found[2 - k], s->color[k]);
		}
	}
	/* The same file inside of another one. Places are rounded in another way then. */
	put_inside(PICK("", "opacity='.999'", "style='isolation:isolate'"));
	Drawing inside = draw_file(edge, edge, DRAW_PIXELS | DRAW_VECTOR);
	for (int at = 0; at < edge * edge && !failures; at++) {
		const uint8_t *a = inside.pixels ? (const uint8_t *) &inside.pixels[at] : NULL, *b = (const uint8_t *) &drawn[n].pixels[at];
		if (!a || abs(a[3] - b[3]) > 34)
			fail("icon %.*s: %d has the opacity %d in another file instead of %d", (int) length, text, at, a ? a[3] : -1, b[3]);
	}
	close_drawing(&inside);
	/* Damaged ones are read without a mistake, too. */
	for (int i = some(4); i > 0; i--)
		text[some((int) length)] = some(3) ? PICK("<", ">", "'", "%", "&", "#", "/", "=")[0] : 32 + some(95);
	inside = draw_file(edge, edge, DRAW_PIXELS | DRAW_VECTOR);
	close_drawing(&inside);
	for (int at = 0; at < edge * edge && !failures; at++) {
		double c[4] = { 0, 0, 0, 0 };
		for (int i = 0; i < n; i++) {
			const uint8_t *top = (const uint8_t *) &drawn[i].pixels[at];
			const double a = top[3] / 255.;
			for (int k = 0; k < 3; k++)
				c[k] = c[k] * (1 - a) + shapes[i].color[2 - k] * a;
			c[3] = c[3] * (1 - a) + a;
		}
		const uint8_t *found = (const uint8_t *) &drawn[n].pixels[at];
		if (fabs(found[3] - 255 * c[3]) > 0.5 * n + 1e-6)
			fail("icon %.*s: %d has the opacity %d instead of %g", (int) length, text, at, found[3], 255 * c[3]);
		for (int k = 0; k < 3; k++)
			if (found[3] && fabs(found[k] - c[k] / c[3]) > (n + 1) / c[3] + 1)
				fail("icon %.*s: %d has the color %d instead of %g, opacity %d", (int) length, text, at, found[k], c[k] / c[3], found[3]);
	}
	for (int i = 0; i <= n; i++)
		close_drawing(&drawn[i]);
}

#define STOPS "<stop stop-color='red'/><stop offset='1' stop-color='blue'/>"
#define EVERY "width='40' height='40'"
#define TEN_NUMBERS "0 1 0 1 0 1 0 1 0 1 "
#define FILTER(content) "<filter id='a' filterUnits='userSpaceOnUse' x='0' y='0' width='40' height='40' color-interpolation-filters='sRGB'>" content "</filter>"
/* The first bytes of a PNG file with 80 × 40 pixels, and of a JPEG file with the
 * same size that has to be turned */
#define PNG_FILE "iVBORw0KGgoAAAANSUhEUgAAAFAAAAAoCAYAAABpYH0B"
#define JPEG_FILE "/9j/4QAiRXhpZgAATU0AKgAAAAgAAQESAAMAAAABAAYAAAAAAAD/wAARCAAoAFADASIAAhEBAxEB"

/* The color of a pixel, 0xaarrggbb, and how much its parts can differ */
static const struct {
	const char *content;
	int x, y;
	uint32_t color;
	int most;
} known[] = {
	/* Shapes. The area goes on behind the right border. */
	{ "<path d='M20 10H60V20H20Z'/>", 39, 15, 0xff000000, 0 },
	{ "<path d='M20 10H60V20H20Z'/>", 19, 15, 0, 0 },
	{ "<path d='M-90 10H20V20H-90Z' fill='red'/>", 0, 15, 0xffff0000, 0 },
	{ "<g opacity='.5'><rect " EVERY " fill='blue'/><rect " EVERY " fill='red'/></g>", 9, 9, 0x80ff0000, 1 },
	{ "<rect " EVERY " fill='rgba(0, 128, 0, 0.5)'/>", 9, 9, 0x80008000, 1 },
	{ "<rect " EVERY " fill='rgba(0%, 50%, 0%, 50%)'/>", 9, 9, 0x80008000, 1 },
	/* Percentages next to numbers aren't valid if there are commas. */
	{ "<rect " EVERY " fill='rgba(0, 50%, 0, 0.5)'/>", 9, 9, 0xff000000, 0 },
	{ "<rect width='20' height='10' rx='15' fill='red'/>", 0, 0, 0, 0 },
	{ "<svg width='10' height='10'><rect " EVERY "/></svg>", 20, 20, 0, 0 },
	{ "<svg width='10' height='10' overflow='visible'><rect " EVERY "/></svg>", 20, 20, 0xff000000, 0 },
	{ "<svg viewBox='0 0 4 4'><rect x='1' width='1' height='4' fill='red'/></svg>", 15, 15, 0xffff0000, 0 },
	/* A viewBox with a zero side turns off this element. */
	{ "<svg viewBox='0 0 40 0'><rect " EVERY "/></svg>", 15, 15, 0, 0 },
	{ "<symbol id='a' viewBox='0 0 0 40'><rect " EVERY "/></symbol><use href='#a'/>", 15, 15, 0, 0 },
	{ "<marker id='a' viewBox='0 0 0 2'><rect " EVERY "/></marker><path d='M5 5H10' marker-end='url(#a)'/>", 11, 6, 0, 0 },
	{ "<pattern id='a' width='1' height='1' viewBox='0 0 4 0'><rect " EVERY "/></pattern>"
		"<pattern id='b' href='#a'/><rect " EVERY " fill='url(#b) red'/>", 15, 15, 0, 0 },
	/* Lines. A dash without length still has caps. */
	{ "<path d='M5 20H35' stroke='red' stroke-width='6' stroke-linecap='square' stroke-dasharray='0 10'/>", 5, 20, 0xffff0000, 0 },
	{ "<path d='M5 20H35' stroke='red' stroke-width='6' stroke-linecap='square' stroke-dasharray='0 10'/>", 10, 20, 0, 0 },
	{ "<path d='M5 20H35' stroke='red' stroke-width='6' stroke-linecap='square' stroke-dasharray='0 10'/>", 15, 20, 0xffff0000, 0 },
	{ "<path d='M20 5V35' stroke='red' stroke-width='10' stroke-dasharray='5'/>", 20, 7, 0xffff0000, 0 },
	{ "<path d='M20 5V35' stroke='red' stroke-width='10' stroke-dasharray='5'/>", 20, 12, 0, 0 },
	{ "<path d='M-9 9L20 9L-9 9.01' stroke='red' stroke-width='8' stroke-miterlimit='99999'/>", 35, 9, 0xffff0000, 0 },
	/* Clips, masks and links */
	{ "<clipPath id='a'><rect width='20' height='40'/></clipPath><rect " EVERY " fill='blue' clip-path='url(#a)'/>", 9, 9, 0xff0000ff, 0 },
	{ "<clipPath id='a'><rect width='20' height='40'/></clipPath><rect " EVERY " fill='blue' clip-path='url(#a)'/>", 29, 9, 0, 0 },
	/* The background fills the canvas, but the second rectangle doubles the group's width. */
	{ "<clipPath id='a' clipPathUnits='objectBoundingBox'><rect width='.5' height='1'/></clipPath>"
		"<g clip-path='url(#a)'><rect " EVERY " fill='red'/><rect x='40' " EVERY "/></g>", 29, 9, 0xffff0000, 0 },
	{ "<clipPath id='a' clipPathUnits='objectBoundingBox'><rect width='.5' height='1'/></clipPath>"
		"<clipPath id='b' clip-path='url(#a)'><rect " EVERY "/></clipPath>"
		"<g clip-path='url(#b)'><rect " EVERY " fill='red'/><rect x='40' " EVERY "/></g>", 29, 9, 0xffff0000, 0 },
	{ "<clipPath id='a'><rect width='20' height='40'/></clipPath><g clip-path='url(#a)'>"
		"<rect " EVERY " fill='red'/><rect " EVERY " fill='blue'/></g>", 9, 9, 0xff0000ff, 0 },
	{ "<mask id='a'><rect " EVERY " fill='white' fill-opacity='.5'/></mask><rect " EVERY " fill='blue' mask='url(#a)'/>", 9, 9, 0x800000ff, 1 },
	{ "<mask id='a'><rect " EVERY " fill='lime'/></mask><rect " EVERY " fill='blue' mask='url(#a)'/>", 9, 9, 0xb60000ff, 1 },
	{ "<symbol id='a' viewBox='0 0 2 2'><rect width='1' height='2' fill='red'/></symbol><use href='#a' x='20' width='20' height='20'/>", 25, 9, 0xffff0000, 0 },
	{ "<symbol id='a' viewBox='0 0 2 2'><rect width='1' height='2' fill='red'/></symbol><use href='#a' x='20' width='20' height='20'/>", 35, 9, 0, 0 },
	/* Gradients and patterns, which take what they don't have from others */
	/* A link to another kind of element takes the fallback paint. A gradient
	 * with no stops is a paint server in its own right and paints nothing. */
	{ "<defs><rect id='a'/></defs><rect " EVERY " fill='url(#a) red'/>", 7, 7, 0xffff0000, 0 },
	{ "<g id='a'/><path d='M1 9H39' color='red' stroke='url(#a) currentColor' stroke-width='4'/>", 7, 9, 0xffff0000, 0 },
	{ "<linearGradient id='a'/><rect " EVERY " fill='url(#a) red'/>", 7, 7, 0, 0 },
	{ "<radialGradient id='a' gradientUnits='userSpaceOnUse'/><path d='M1 9H39' stroke='url(#a) red' stroke-width='4'/>", 7, 9, 0, 0 },
	{ "<linearGradient id='a'>" STOPS "</linearGradient><rect " EVERY " fill='url(#a)'/>", 20, 9, 0xff7c0083, 1 },
	{ "<linearGradient id='b'>" STOPS "</linearGradient><linearGradient id='a' href='#b' x2='.5' spreadMethod='reflect'/><rect " EVERY " fill='url(#a)'/>", 39, 9, 0xfff90006, 2 },
	{ "<radialGradient id='a' r='.5'>" STOPS "</radialGradient><rect " EVERY " fill='url(#a)'/>", 20, 20, 0xfff60009, 2 },
	{ "<radialGradient id='a' r='.5'>" STOPS "</radialGradient><rect " EVERY " fill='url(#a)'/>", 0, 0, 0xff0000ff, 0 },
	{ "<pattern id='a' width='10' height='10' patternUnits='userSpaceOnUse'><rect width='5' height='10' fill='red'/></pattern><rect " EVERY " fill='url(#a)'/>", 12, 22, 0xffff0000, 0 },
	{ "<pattern id='a' width='10' height='10' patternUnits='userSpaceOnUse'><rect width='5' height='10' fill='red'/></pattern><rect " EVERY " fill='url(#a)'/>", 17, 22, 0, 0 },
	/* All shapes can have markers. */
	{ "<marker id='a' markerWidth='10' markerHeight='10' markerUnits='userSpaceOnUse'><rect width='9' height='9' fill='red'/></marker>"
		"<rect x='5' y='5' width='20' height='20' fill='none' marker-start='url(#a)'/>", 9, 9, 0xffff0000, 0 },
	{ "<marker id='a' orient='auto' markerWidth='10' markerHeight='10' markerUnits='userSpaceOnUse'><rect width='9' height='9' fill='red'/></marker>"
		"<path d='M30 5V15' fill='none' marker-end='url(#a)'/>", 25, 20, 0xffff0000, 0 },
	/* Style sheets */
	/* Keep the rule after an escaped selector. */
	{ "<style>.a\\\"b{fill:blue}rect{fill:red}</style><rect " EVERY "/>", 9, 9, 0xffff0000, 0 },
	{ "<style>.a\\{b{fill:blue}rect{fill:red}</style><rect " EVERY "/>", 9, 9, 0xffff0000, 0 },
	{ "<style>@media print{.a\\\"b{/* don't } */fill:blue}}rect{fill:red}</style><rect " EVERY "/>", 9, 9, 0xffff0000, 0 },
	{ "<style type='TEXT/CSS'>/* a */rect/**/{fill/**/:/**/lime/**/}</style><rect " EVERY " fill='red'/>", 9, 9, 0xff00ff00, 0 },
	{ "<style>g > .b:first-child, #none { fill: blue } rect { fill: red }</style><g><rect class='a b' " EVERY "/></g>", 9, 9, 0xff0000ff, 0 },
	{ "<style>:root { color:red }</style><rect " EVERY " fill='currentColor'/>", 9, 9, 0xffff0000, 0 },
	{ "<style media='sCrEeN'>rect { fill:red }</style><rect " EVERY "/>", 9, 9, 0xffff0000, 0 },
	{ "<style>:ROOT > .a:FIRST-child { fill:red }</style><g class='a'><rect " EVERY "/></g>", 9, 9, 0xff000000, 0 },
	{ "<style>:ROOT > .a:LAST-child { fill:red }</style><rect " EVERY " class='a'/>", 9, 9, 0xffff0000, 0 },
	{ "<style>:root > rect { fill:red }</style><svg><rect " EVERY "/></svg>", 9, 9, 0xff000000, 0 },
	{ "<style>[class=\"\"] { fill:red }</style><rect " EVERY " class=''/>", 9, 9, 0xffff0000, 0 },
	{ "<style>[class=\"\"] { fill:red }</style><rect " EVERY "/>", 9, 9, 0xff000000, 0 },
	{ "<style>[class=' '] { fill:red }</style><rect " EVERY " class=' '/>", 9, 9, 0xffff0000, 0 },
	{ "<style>[class^='a'] { fill:red }</style><rect " EVERY " class=' ab'/>", 9, 9, 0xff000000, 0 },
	{ "<style>.ab { fill:red }</style><rect " EVERY " class=' ab '/>", 9, 9, 0xffff0000, 0 },
	/* The CSS names ignore case. The class, id, element and attribute names do not. */
	{ "<style>.Logo{FiLl:ReD}.logo,#mark,RECT,[ID]{fill:blue!important}</style>"
		"<rect class='Logo' id='Mark' " EVERY "/>", 9, 9, 0xffff0000, 0 },
	{ "<style>rect { fill: blue !important }</style><rect " EVERY " style='fill: red'/>", 9, 9, 0xff0000ff, 0 },
	{ "<style>rect { fill: rgb(0, 0, 255) !IMPORTANT }</style><rect " EVERY " style='fill: red'/>", 9, 9, 0xff0000ff, 0 },
	/* Filters. A color can stand in front of the lengths of a shadow.
	 * Functions have no region: They change everything that they reach. */
	{ "<rect width='10' height='10' filter='drop-shadow(red 20px 0)'/>", 25, 5, 0xffff0000, 0 },
	{ "<rect width='10' height='10' filter='drop-shadow(1px 1px) drop-shadow(red 20px 0)'/>", 30, 10, 0xffff0000, 0 },
	{ "<path d='M20 5V35' stroke='red' stroke-width='20' filter='invert(1)'/>", 11, 20, 0xff00ffff, 0 },
	{ "<rect x='19' width='2' height='40' fill='red' filter='blur(4px)'/>", 12, 20, 0x0bff0000, 3 },
	{ FILTER("<feColorMatrix type='luminanceToAlpha'/>") "<rect " EVERY " fill='lime' filter='url(#a)'/>", 9, 9, 0xb6000000, 1 },
	{ FILTER("<feColorMatrix type='hueRotate' values='0'/>") "<rect " EVERY " fill='#123456' filter='url(#a)'/>", 9, 9, 0xff123456, 1 },
	/* The matrix is turned by 180 degrees. */
	{ FILTER("<feConvolveMatrix order='3' targetX='0' kernelMatrix='1 0 0 0 0 0 0 0 0'/>") "<rect x='10' y='10' width='10' height='10' fill='red' filter='url(#a)'/>", 8, 9, 0xffff0000, 0 },
	{ FILTER("<feConvolveMatrix order='3' targetX='0' kernelMatrix='1 0 0 0 0 0 0 0 0'/>") "<rect x='10' y='10' width='10' height='10' fill='red' filter='url(#a)'/>", 7, 9, 0, 0 },
	{ FILTER("<feConvolveMatrix order='3' targetX='0' kernelMatrix='1 0 0 0 0 0 0 0 0'/>") "<rect x='10' y='10' width='10' height='10' fill='red' filter='url(#a)'/>", 18, 9, 0, 0 },
	/* The sum of these numbers is 0, so the divisor is 1. */
	{ FILTER("<feConvolveMatrix order='3 1' kernelMatrix='.1 .2 -.3' preserveAlpha='true'/>") "<rect " EVERY " fill='white' filter='url(#a)'/>", 9, 9, 0xff000000, 1 },
	/* A filter result named sourcealpha is distinct from SourceAlpha. */
	{ FILTER("<feFlood flood-color='red' result='sourcealpha'/><feFlood flood-color='blue'/><feOffset in='sourcealpha'/>")
		"<rect " EVERY " filter='URL(#a)'/>", 9, 9, 0xffff0000, 0 },
	{ "<filter id='b' filterUnits='userSpaceOnUse' x='10' y='0' width='9' height='40'><feFlood flood-color='red'/></filter><filter id='a' href='#b'/>"
		"<rect " EVERY " filter='url(#a)'/>", 15, 9, 0xffff0000, 0 },
	{ "<filter id='b' filterUnits='userSpaceOnUse' x='10' y='0' width='9' height='40'><feFlood flood-color='red'/></filter><filter id='a' href='#b'/>"
		"<rect " EVERY " filter='url(#a)'/>", 25, 9, 0, 0 },
	/* A slope of 2 for each pixel, and light from the side */
	{ "<linearGradient id='b'><stop stop-opacity='0'/><stop offset='1'/></linearGradient>"
		FILTER("<feDiffuseLighting surfaceScale='40' lighting-color='white'><feDistantLight azimuth='180' elevation='0'/></feDiffuseLighting>")
		"<rect " EVERY " fill='url(#b)' filter='url(#a)'/>", 20, 20, 0xffe4e4e4, 4 },
	/* Linear RGB, and back again */
	{ "<filter id='a'><feOffset/></filter><rect " EVERY " fill='#204060' fill-opacity='.5' filter='url(#a)'/>", 9, 9, 0x80204060, 2 },
	{ FILTER("<feGaussianBlur stdDeviation='4'/>") "<rect width='20' height='40' fill='red' filter='url(#a)'/>", 19, 20, 0x8cff0000, 4 },
	/* The left half of a picture. The one of a turned file is upright. */
	{ "<image " EVERY " href='data:image/png;base64," PNG_FILE "'/>", 9, 20, 0xffff0000, 0 },
	{ "<image " EVERY " href='data:image/png;base64," PNG_FILE "'/>", 29, 20, 0xff0000ff, 0 },
	{ "<image " EVERY " href='data:image/png;base64," PNG_FILE "'/>", 9, 5, 0, 0 },
	{ "<image " EVERY " preserveAspectRatio='xMinYMin slice' href='data:image/png;base64," PNG_FILE "'/>", 35, 5, 0xffff0000, 0 },
	{ "<image " EVERY " href='data:image/jpeg;base64," JPEG_FILE "'/>", 15, 1, 0xffff0000, 0 },
	{ "<image " EVERY " href='data:image/jpeg;base64," JPEG_FILE "'/>", 5, 20, 0, 0 },
	/* The text is as high as its letters. */
	{ "<text x='-10' y='40' font-size='80'>l</text>", 3, 30, 0, 0 },
};

/* Markers which aren't symmetric at all corners of a path, and one of them somewhere */
#define MARKED(orient, path) "<marker id='a' orient='" orient "' overflow='visible' markerUnits='userSpaceOnUse'>" \
	"<path d='M0 0H9V3z' fill='red'/></marker><path d='" path "' fill='none' style='marker: url(#a)'/>"
#define PLACED(x, y, angle) "<path d='M0 0H9V3z' fill='red' transform='translate(" x " " y ") rotate(" angle ")'/>"

/* Both have to look the same. */
static const char *const same[][2] = {
	{ "<rect width='20' height='10' rx='15'/>", "<rect width='20' height='10' rx='10' ry='5'/>" },
	/* CSS ignores the case of keywords and units. A URL keeps its id. */
	{ "<g color='red'><rect " EVERY " fill='CURRENTcolor'/></g>", "<rect " EVERY " fill='red'/>" },
	{ "<rect " EVERY " style='fill:NONE'/>", "<g/>" },
	{ "<g style='display:NONE'><rect " EVERY "/></g>", "<g/>" },
	{ "<g fill='blue'><rect " EVERY " fill='red' style='fill:INHERIT'/></g>", "<rect " EVERY " fill='blue'/>" },
	{ "<linearGradient id='Ab'><stop stop-color='red'/></linearGradient><rect " EVERY " fill='URL(#Ab) blue'/>",
		"<rect " EVERY " fill='red'/>" },
	{ "<linearGradient id='Ab'><stop stop-color='red'/></linearGradient><rect " EVERY " fill='Url(#ab) blue'/>",
		"<rect " EVERY " fill='blue'/>" },
	{ "<linearGradient id='a'><stop stop-color='red'/></linearGradient><defs><rect id='b' " EVERY " fill='CONTEXT-FILL'/></defs>"
		"<use href='#b' fill='url(#a)'/>", "<rect " EVERY " fill='red'/>" },
	{ "<linearGradient id='a'><stop stop-color='red'/></linearGradient><defs><rect id='b' " EVERY " style='fill:cOnTeXt-StRoKe' stroke='none'/></defs>"
		"<use href='#b' stroke='url(#a)'/>", "<rect " EVERY " fill='red'/>" },
	{ "<style>.Face{FiLl:CoNTeXt-FiLL}</style><linearGradient id='Grad'><stop stop-color='red'/></linearGradient>"
		"<defs><rect class='Face' id='Mark' " EVERY "/></defs><use href='#Mark' fill='URL(#Grad)'/>", "<rect " EVERY " fill='red'/>" },
	{ "<rect width='25PX' height='10pX'/>", "<rect width='25' height='10'/>" },
	{ "<rect font-size='10' width='2EM' height='3eX'/>", "<rect width='20' height='15'/>" },
	{ "<rect " EVERY " fill='red' filter='OPACITY(0)'/>", "<g/>" },
	{ "<path d='M15 15H25' stroke='red' stroke-width='10' stroke-linecap='ROUND'/>",
		"<path d='M15 15H25' stroke='red' stroke-width='10' stroke-linecap='round'/>" },
	{ "<text y='30' style='font:ITALIC BOLD 15pX sans-serif'>ABC</text>", "<text y='30' style='font:italic bold 15px sans-serif'>ABC</text>" },
	{ "<text y='25'>A<tspan baseline-shift='SUPER'>2</tspan></text>", "<text y='25'>A<tspan baseline-shift='super'>2</tspan></text>" },
	/* Absolute font sizes keep their meaning inside a larger label. */
	{ "<g font-size='28'><text y='26' font-size='medium'>A</text></g>", "<text y='26' font-size='medium'>A</text>" },
	{ "<text y='26' font-size='28'><tspan font-size='small'>A</tspan></text>", "<text y='26' font-size='small'>A</text>" },
	{ "<g font-size='8'><text y='26' font-size='xx-large'>A</text></g>", "<text y='26' font-size='xx-large'>A</text>" },
	{ "<text y='26' font-size='20'><tspan font-size='larger'>A</tspan></text>", "<text y='26' font-size='24'>A</text>" },
	{ "<text y='26' font-size='24'><tspan font-size='smaller'>A</tspan></text>", "<text y='26' font-size='20'>A</text>" },
	{ "<rect " EVERY " fill='hsl(-.5turn 100% 50%)'/>", "<rect " EVERY " fill='cyan'/>" },
	{ "<rect " EVERY " fill='hsl(200grad,100%,50%)'/>", "<rect " EVERY " fill='cyan'/>" },
	{ "<rect " EVERY " fill='hsl(3.14159265359RAD 100% 50%)'/>", "<rect " EVERY " fill='cyan'/>" },
	{ "<rect " EVERY " fill='red' filter='hue-rotate(0.5TURN)'/>", "<rect " EVERY " fill='red' filter='hue-rotate(180deg)'/>" },
	/* Even very small positive radii grow to reach the end of an arc. */
	{ "<path d='M5 20a.000001 .000001 0 1 1 30 0Z'/>", "<path d='M5 20a15 15 0 1 1 30 0Z'/>" },
	{ "<path d='M5 20A2e-180 1e-180 0 0 0 35 20Z'/>", "<path d='M5 20A15 7.5 0 0 0 35 20Z'/>" },
	{ "<path d='M5 20a0 1e-6 0 1 1 30 0Z'/>", "<path d='M5 20H35Z'/>" },
	/* Only the children of the clip use the bounding box as their coordinate system. */
	{ "<clipPath id='a' clipPathUnits='objectBoundingBox' transform='translate(20 0)'><rect width='.5' height='1'/></clipPath>"
		"<g clip-path='url(#a)'><rect " EVERY "/></g>", "<rect x='20' width='20' height='40'/>" },
	{ "<clipPath id='a' clipPathUnits='objectBoundingBox'><rect transform='translate(.5 0)' width='.5' height='1'/></clipPath>"
		"<rect " EVERY " clip-path='url(#a)'/>", "<rect x='20' width='20' height='40'/>" },
	{ "<clipPath id='a' clipPathUnits='objectBoundingBox' transform='scale(.5)' transform-origin='25% 75%'>"
		"<rect width='1' height='1'/></clipPath><rect x='8' y='6' width='24' height='16' clip-path='url(#a)'/>",
		"<rect x='9' y='18' width='12' height='4'/>" },
	{ "<circle cx='20' cy='20' r='9' stroke='red' paint-order='stroke fill stroke'/>", "<circle cx='20' cy='20' r='9' stroke='red'/>" },
	{ "<circle cx='20' cy='20' r='9' stroke='red' paint-order='stroke none'/>", "<circle cx='20' cy='20' r='9' stroke='red'/>" },
	{ "<g paint-order='stroke'><circle cx='20' cy='20' r='9' stroke='red' paint-order='normal'/></g>", "<circle cx='20' cy='20' r='9' stroke='red'/>" },
	{ "<text y='30' rotate='5mm'>AB</text>", "<text y='30'>AB</text>" },
	/* A missing glyph only matters when it can affect the drawing. */
	{ "<text y='25' visibility='hidden'>&#x65e5;</text>", "<g/>" },
	{ "<text y='25'><tspan visibility='hidden'>&#x65e5;</tspan></text>", "<g/>" },
	{ "<text y='25' opacity='0'>&#x65e5;</text>", "<g/>" },
	{ "<g opacity='0'><text y='25'>&#x65e5;</text></g>", "<g/>" },
	{ "<text y='25' fill='none'>&#x65e5;</text>", "<g/>" },
	{ "<text y='25' fill-opacity='0' stroke='blue' stroke-width='0'>&#x65e5;</text>", "<g/>" },
	{ "<text y='25' fill='transparent'>&#x65e5;</text>", "<g/>" },
	{ "<text y='25' visibility='hidden'><tspan visibility='visible'>A</tspan></text>", "<text y='25'>A</text>" },
	{ "<text y='25'><tspan opacity='0'>ABC</tspan></text>", "<g/>" },
	{ "<text y='25'><tspan opacity='0'><tspan>&#x65e5;</tspan></tspan></text>", "<g/>" },
	{ "<text y='25'>A<tspan opacity='0'>B</tspan>C</text>", "<text y='25'>A<tspan visibility='hidden'>B</tspan>C</text>" },
	{ "<text y='25'><tspan opacity='.5'>ABC</tspan></text>", "<text y='25' opacity='.5'>ABC</text>" },
	{ "<text y='25'><tspan><tspan opacity='.5'>A<tspan>B</tspan>C</tspan></tspan></text>",
		"<text y='25' opacity='.5'>ABC</text>" },
	{ "<text y='25'><tspan opacity='.5'><tspan opacity='.5'>ABC</tspan></tspan></text>",
		"<g opacity='.5'><text y='25' opacity='.5'>ABC</text></g>" },
	/* The fill, stroke and overlapping children get the opacity together. */
	{ "<text y='25'><tspan opacity='.5' fill='red' stroke='blue' stroke-width='2'>A<tspan x='0' fill='lime'>A</tspan>B</tspan></text>",
		"<text y='25' opacity='.5' fill='red' stroke='blue' stroke-width='2'>A<tspan x='0' fill='lime'>A</tspan>B</text>" },
	{ "<text y='25'>A<tspan x='10' opacity='.5'>B</tspan><tspan x='20' opacity='.25'>C</tspan><tspan x='30'>D</tspan></text>",
		"<text y='25'>A</text><text x='10' y='25' opacity='.5'>B</text><text x='20' y='25' opacity='.25'>C</text><text x='30' y='25'>D</text>" },
	{ "<text y='25' fill='none'><tspan fill='red'>A</tspan></text>", "<text y='25' fill='red'>A</text>" },
	{ "<text y='30'>A<textPath href='#none'>B</textPath>C</text>", "<text y='30'>AC</text>" },
	{ "<text y='30'>&#x41;&#66;&amp;</text>", "<text y='30'>AB<![CDATA[&]]></text>" },
	{ "<text y='30'>A<tspan text-rendering='optimizeSpeed'>B</tspan></text>", "<text y='30'>A<tspan>B</tspan></text>" },
	{ "<text y='30'>  A \n  B  </text>", "<text y='30'>A B</text>" },
	{ "<text y='30' xml:space='preserve'>A  B</text>", "<text y='30'>A&#xa0;&#xa0;B</text>" },
	/* A change of style needn't start a new textLength. */
	{ "<text y='25' textLength='36'>A<tspan>B</tspan>C</text>", "<text y='25' textLength='36'>ABC</text>" },
	{ "<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs'><tspan>ABC</tspan></text>",
		"<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs'>ABC</text>" },
	{ "<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs'>A<tspan>B</tspan>C</text>",
		"<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs'>ABC</text>" },
	{ "<text y='25'><tspan textLength='3em'>A<tspan>B</tspan>C</tspan></text>", "<text y='25' textLength='36'>ABC</text>" },
	{ "<text y='25' textLength='36'><tspan textLength='24'>ABC</tspan></text>", "<text y='25' textLength='24'>ABC</text>" },
	/* For spacing the gap also follows the span. A pair with normal spacing
	 * then ends at twice the requested length. */
	{ "<text y='25' font-kerning='none'><tspan textLength='16'>AA</tspan>AA</text>",
		"<text y='25' textLength='16' font-kerning='none'>AA</text><text x='32' y='25' text-anchor='end' font-kerning='none'>AA</text>" },
	{ "<text y='25'><tspan textLength='16' lengthAdjust='spacingAndGlyphs'>AB</tspan>CD</text>",
		"<text y='25' textLength='16' lengthAdjust='spacingAndGlyphs'>AB</text><text x='16' y='25'>CD</text>" },
	{ "<text y='25' textLength='36'>A<tspan textLength='12'>BC</tspan>D</text>",
		"<text y='25' textLength='36'>A<tspan textLength='12'><tspan>BC</tspan></tspan>D</text>" },
	{ "<text y='25' textLength='36' font-kerning='none'>A<tspan textLength='12'>AA</tspan>A</text>",
		"<text y='25'>A</text><text x='12' y='25' textLength='12' font-kerning='none'>AA</text>"
		"<text x='36' y='25' text-anchor='end'>A</text>" },
	{ "<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs' font-kerning='none'>A"
		"<tspan textLength='12' lengthAdjust='spacingAndGlyphs'>AA</tspan>A</text>",
		"<text y='25' textLength='12' lengthAdjust='spacingAndGlyphs'>A</text>"
		"<text x='12' y='25' textLength='12' lengthAdjust='spacingAndGlyphs' font-kerning='none'>AA</text>"
		"<text x='24' y='25' textLength='12' lengthAdjust='spacingAndGlyphs'>A</text>" },
	/* Distances between letters are a part of it, but not the one in front of the first letter. */
	{ "<text y='25' textLength='36' font-kerning='none'>A<tspan dx='9'>A</tspan></text>", "<text y='25' textLength='36' font-kerning='none'>AA</text>" },
	{ "<text y='25' textLength='36' font-kerning='none' dx='4 -5'>AA</text>", "<text x='4' y='25' textLength='36' font-kerning='none'>AA</text>" },
	{ "<text x='20' y='2' textLength='36' font-kerning='none' writing-mode='tb'>A<tspan dy='9'>A</tspan></text>",
		"<text x='20' y='2' textLength='36' font-kerning='none' writing-mode='tb'>AA</text>" },
	{ "<text y='25' textLength='36' font-kerning='none'>A<tspan dx='6'>A</tspan>A</text>",
		"<text y='25'>A</text><text x='21' y='25' text-anchor='middle'>A</text><text x='36' y='25' text-anchor='end'>A</text>" },
	{ "<text y='25' textLength='36' font-kerning='none'>A<tspan dx='6' textLength='12'>AA</tspan></text>",
		"<text y='25'>A</text><text x='24' y='25' textLength='12' font-kerning='none'>AA</text>" },
	{ "<text y='25' textLength='36' font-kerning='none'>A<tspan textLength='12'>A<tspan dx='3'>A</tspan></tspan>A</text>",
		"<text y='25' textLength='36' font-kerning='none'>A<tspan textLength='12'>AA</tspan>A</text>" },
	{ "<text y='25' textLength='36' lengthAdjust='spacingAndGlyphs' font-kerning='none'>A<tspan dx='12'>A</tspan></text>",
		"<text y='25' textLength='12' lengthAdjust='spacingAndGlyphs'>A</text><text x='24' y='25' textLength='12' lengthAdjust='spacingAndGlyphs'>A</text>" },
	{ "<linearGradient id='b' x2='.5'>" STOPS "</linearGradient><linearGradient id='a' href='#b' x2='foo'/><rect " EVERY " fill='url(#a)'/>",
		"<linearGradient id='a' x2='.5'>" STOPS "</linearGradient><rect " EVERY " fill='url(#a)'/>" },
	{ "<rect width='9' height='9' style='transform: TRANSLATE(10px,4PX)'/>", "<rect x='10' y='4' width='9' height='9'/>" },
	{ "<rect width='9' height='9' style='transform: translate(1em,6pt); font-size: 14px'/>", "<rect x='14' y='8' width='9' height='9'/>" },
	{ "<style>rect { transform: translate(25px) rotate(.25turn) }</style><rect width='9' height='7'/>",
		"<rect x='18' width='7' height='9'/>" },
	{ "<rect width='9' height='9' style='transform: skewX(10deg) skewY(50grad)'/>",
		"<rect width='9' height='9' transform='skewX(10) skewY(45)'/>" },
	/* Percentages use the closest viewport, before a rotation or scale. */
	{ "<svg x='4' y='4' width='32' height='16' viewBox='0 0 16 8'><rect width='8' height='6' style='transform:translate(50%,25%)'/></svg>",
		"<rect x='20' y='8' width='16' height='12'/>" },
	{ "<rect width='8' height='6' style='transform:translate(30px,0px) rotate(90deg) translate(25%,25%)'/>",
		"<rect x='14' y='10' width='6' height='8'/>" },
	{ "<rect width='8' height='6' style='transform:translate(10%,10%) scale(1.5) translate(20%,20%)'/>",
		"<rect x='16' y='16' width='12' height='9'/>" },
	{ "<rect width='8' height='6' style='transform:translate(25%,25%) scale(.5);transform-origin:center'/>",
		"<rect x='20' y='20' width='4' height='3'/>" },
	{ "<g style='transform:translate(25%,10%)'><rect width='8' height='6' style='transform:inherit'/></g>",
		"<rect x='20' y='8' width='8' height='6'/>" },
	{ "<rect width='8' height='6' style='transform:translate(25%);transform:none'/>", "<rect width='8' height='6'/>" },
	/* Declarations that aren't valid don't count, wherever they are. */
	{ "<rect " EVERY " style='fill: red; fill: color(display-p3 1 0 0)'/>", "<rect " EVERY " fill='red'/>" },
	{ "<rect " EVERY " fill='red' style='fill: foo'/>", "<rect " EVERY " fill='red'/>" },
	{ "<style>rect { fill: red; fill: foo !important } rect { fill: 1 }</style><rect " EVERY "/>", "<rect " EVERY " fill='red'/>" },
	{ "<rect " EVERY " style='display: none; display: foo'/>", "<g/>" },
	{ "<rect width='9' height='9' style='filter: drop-shadow(red 20px 0); filter: blur(-1px) blur(foo)'/>",
		"<rect width='9' height='9' filter='drop-shadow(red 20px 0)'/>" },
	{ "<rect width='9' height='9' style='transform: translate(9, 9); transform: foo(1)'/>", "<rect x='9' y='9' width='9' height='9'/>" },
	{ "<g transform-origin='20 20'><rect width='9' height='9' transform='rotate(90)' transform-origin='inherit'/></g>", "<rect x='31' width='9' height='9'/>" },
	{ "<text y='30' style='font: 20px a; font: bold; font-size: -; letter-spacing: 5px; letter-spacing: foo'>AB</text>",
		"<text y='30' font-size='20' letter-spacing='5'>AB</text>" },
	{ "<path d='M5 20H35' stroke='red' style='stroke-dasharray: 5; stroke-dasharray: 5 foo; stroke-width: 6; stroke-width: red'/>",
		"<path d='M5 20H35' stroke='red' stroke-dasharray='5' stroke-width='6'/>" },
	{ "<rect " EVERY " fill='url(#none) red'/>", "<rect " EVERY " fill='red'/>" },
	{ "<path d='M5 5 10 20z20 20 0 0'/>", "<path d='M5 5 10 20z'/>" },
	{ "<path d='m5,5l5,15h9.5.5v-5-5t3 3 6 6s1-2 3-4M1 1'/>", "<path d='M5 5L10 20H19.5H20V15V10Q20 10 23 13Q26 16 29 19C29 19 30 17 32 15'/>" },
	/* The direction of a marker is in the middle between those of both lines. */
	{ MARKED("auto", "M5 5H25V30"), PLACED("5", "5", "0") PLACED("25", "5", "45") PLACED("25", "30", "90") },
	{ MARKED(".25TURN", "M10 10H30"), PLACED("10", "10", "90") PLACED("30", "10", "90") },
	{ MARKED("auto-start-reverse", "M15 5H25V30"), PLACED("15", "5", "180") PLACED("25", "5", "45") PLACED("25", "30", "90") },
	/* A closed line has the same one at its start and its end. */
	{ MARKED("auto", "M10 10H30V30z"), PLACED("10", "10", "-67.5") PLACED("30", "10", "45") PLACED("30", "30", "157.5") PLACED("10", "10", "-67.5") },
	/* A step without a length has the directions of those around it. */
	{ MARKED("auto", "M5 5H25V5V30"), PLACED("5", "5", "0") PLACED("25", "5", "0") PLACED("25", "5", "90") PLACED("25", "30", "90") },
	{ MARKED("auto", "M25 5h0V25"), PLACED("25", "5", "90") PLACED("25", "5", "90") PLACED("25", "25", "90") },
	{ MARKED("auto", "M5 5C5 5 25 5 25 30M9 9V9"), PLACED("5", "5", "0") PLACED("25", "30", "90") PLACED("9", "9", "0") PLACED("9", "9", "0") },
	/* An arc is one line, also if it needs several curves. */
	{ MARKED("auto", "M5 20A15 15 0 0 1 35 20"), PLACED("5", "20", "-90") PLACED("35", "20", "90") },
	/* The size of a marker limits what is drawn, straight and turned. */
	{ "<marker id='a' markerWidth='6' markerHeight='6' markerUnits='userSpaceOnUse'><rect x='-9' width='30' height='30' fill='red'/>"
		"<g opacity='.5'><rect y='3' width='30' height='30'/></g></marker><path d='M20 20H30' marker-start='url(#a)'/>",
		"<rect x='20' y='20' width='6' height='6' fill='red'/><g opacity='.5'><rect x='20' y='23' width='6' height='3'/></g>" },
	{ "<marker id='a' orient='30' refX='3' refY='3' markerWidth='6' markerHeight='6' markerUnits='userSpaceOnUse'><rect x='-9' y='-9' width='30' height='30' "
		"fill='red'/></marker><path d='M20 20H30' marker-start='url(#a)'/>",
		"<rect width='6' height='6' fill='red' transform='translate(20 20) rotate(30) translate(-3 -3)'/>" },
	/* An element can't be inside of itself. The rest of it is drawn. */
	{ "<use href='#a'/><g id='a'><use href='#a'/><rect width='9' height='9'/></g>", "<rect width='9' height='9'/>" },
	{ "<switch><g systemLanguage='xx'><rect " EVERY "/></g><g><rect width='9' height='9'/></g><rect " EVERY "/></switch>", "<rect width='9' height='9'/>" },
	{ "<switch><g systemLanguage='ja, EN , fr'><rect " EVERY "/></g></switch>", "<rect " EVERY "/>" },
	{ "<switch><g systemLanguage='en ,fr'><rect " EVERY "/></g></switch>", "<rect " EVERY "/>" },
	{ "<switch><g systemLanguage='En-GB'><rect " EVERY "/></g></switch>", "<rect " EVERY "/>" },
	{ "<switch><g systemLanguage='eng'><rect " EVERY "/></g></switch>", "<g/>" },
	{ "<g visibility='hidden'><rect " EVERY "/><rect visibility='visible' width='9' height='9'/></g>", "<rect width='9' height='9'/>" },
	{ "<text y='30'>A<![CDATA[B]]>&amp;</text>", "<text y='30'>AB&amp;</text>" },
	{ "<image " EVERY " href='data:image/png;base64,iVBORw0KGgo='/>", "<g/>" },
	{ "<image " EVERY " href='data:image/png;base64," PNG_FILE "'/>", "<image " EVERY " href='data:image/png,"
		"%89PNG%0D%0A%1A%0A%00%00%00%0DIHDR%00%00%00%50%00%00%00%28%08%06%00%00%00%69%60%7d%01'/>" },
};

/* What nobody can draw, but what doesn't end the program either */
static const char *const strange[] = {
	"<filter id='a'><feImage href='#r'/></filter><rect id='r' " EVERY " filter='url(#a)'/>",
	"<pattern id='a' " EVERY "><rect " EVERY " fill='url(#a)'/></pattern><rect " EVERY " fill='url(#a)'/>",
	"<mask id='a' mask='url(#a)'><rect " EVERY " mask='url(#a)'/></mask><rect " EVERY " mask='url(#a)'/>",
	"<clipPath id='a' clip-path='url(#b)'><rect " EVERY "/></clipPath><clipPath id='b' clip-path='url(#a)'><use href='#c'/></clipPath><rect id='c' " EVERY " clip-path='url(#a)'/>",
	"<marker id='a' markerWidth='9' markerHeight='9'><path d='M0 0H9' marker-start='url(#a)'/></marker><path d='M0 0H9' marker-start='url(#a)' stroke='red'/>",
	"<linearGradient id='a' href='#b'/><linearGradient id='b' href='#a'/><rect " EVERY " fill='url(#a)'/>",
	"<style>* { fill: url(#a) } *:first-child * > * + * { stroke: red }</style><path d='M1e30 1e30L-1e30 1e-30Z' transform='scale(1e30)'/>",
	"<rect x='-1e300' width='2e300' height='1e300' stroke='red' stroke-width='1e200' stroke-dasharray='1e-300 1e-9'/>",
	"<text font-size='1e30' x='1 2 3' dx='4,5' rotate='1 2 3' textLength='1e9' letter-spacing='1e20'>abc<tspan x='1e30'>de</tspan></text>",
	"<path id='p' d='M0 20Q20 0 40 20'/><text letter-spacing='2'><textPath href='#p' startOffset='50%' text-anchor='middle'>abcdef</textPath></text>",
	FILTER("<feTurbulence baseFrequency='.1' numOctaves='3' seed='4' stitchTiles='stitch'/><feDisplacementMap in='SourceGraphic' in2='SourceAlpha' scale='9' xChannelSelector='R' yChannelSelector='A'/>")
		"<rect " EVERY " filter='url(#a)'/>",
	FILTER("<feMorphology radius='3 4' result='b'/><feComposite in='b' in2='SourceGraphic' operator='arithmetic' k1='1' k2='2' k3='3' k4='-1'/><feTile/><feBlend in2='b' mode='multiply'/>")
		"<circle cx='9' cy='9' r='5' filter='url(#a)'/>",
	FILTER("<feSpecularLighting specularExponent='4' surfaceScale='9'><fePointLight x='9' y='9' z='9'/></feSpecularLighting><feMerge><feMergeNode/><feMergeNode in='SourceGraphic'/></feMerge>")
		"<circle cx='9' cy='9' r='5' filter='url(#a) blur(2px) sepia(50%) hue-rotate(50deg)'/>",
	FILTER("<feDiffuseLighting><feSpotLight x='9' z='9' pointsAtX='30' limitingConeAngle='30'/></feDiffuseLighting><feComponentTransfer><feFuncR type='table' tableValues='0 1 0'/>"
		"<feFuncG type='gamma' exponent='2'/><feFuncB type='discrete' tableValues='1 0'/></feComponentTransfer>") "<circle cx='9' cy='9' r='5' filter='url(#a)'/>",
	/* Numbers which are too large for any place in a picture */
	FILTER("<feOffset dx='1e20' dy='1e20'/>") "<rect x='9' y='9' width='9' height='9' filter='url(#a)'/>",
	"<filter id='a' filterUnits='userSpaceOnUse' x='-9' y='-9' width='40' height='40'><feOffset dx='1e20' dy='-1e20'/><feMerge><feMergeNode/><feMergeNode in='SourceGraphic'/></feMerge></filter>"
		"<rect x='-9' y='-9' width='19' height='19' filter='url(#a)'/>",
	FILTER("<feMorphology operator='dilate' radius='1e20'/><feGaussianBlur stdDeviation='1e20 1'/><feConvolveMatrix order='3 2' kernelMatrix='1e20 0 -1e20 9 9 9' bias='1e20' edgeMode='wrap'/>")
		"<rect x='-1e20' y='9' width='2e20' height='9' filter='url(#a)'/>",
	FILTER("<feTurbulence baseFrequency='1e20 1e14' numOctaves='99' seed='-1e20' stitchTiles='stitch'/><feDisplacementMap in='SourceGraphic' scale='1e20'/>")
		"<circle cx='1e20' r='1e20' filter='url(#a)'/>",
	FILTER("<feDiffuseLighting surfaceScale='1e20' diffuseConstant='1e20'><fePointLight x='1e20' z='-1e20'/></feDiffuseLighting><feTile x='1e20' width='1e20' y='-1e20' height='1e20'/>")
		"<circle cx='9' cy='9' r='5' filter='url(#a)'/>",
	"<g style='isolation: isolate; mix-blend-mode: soft-light' opacity='.3'><ellipse cx='20' cy='20' rx='30' ry='2' transform='rotate(30 20 20) skewX(20)' transform-origin='center'/></g>",
};

static int
differs(uint32_t a, uint32_t b, int most)
{
	for (int i = 0; i < 32; i += 8)
		if (abs((int) (a >> i & 255) - (int) (b >> i & 255)) > most)
			return 1;
	return 0;
}

/* Whether two pixels would look different on some background. Their colors
 * don't matter as much if they are transparent. */
static int
looks_different(uint32_t a, uint32_t b)
{
	const int first = a >> 24, second = b >> 24;
	int differs = abs(first - second) > 2;
	for (int i = 0; i < 24; i += 8)
		differs |= abs((int) (a >> i & 255) * first - (int) (b >> i & 255) * second) > 2 * 255;
	return differs;
}

static void
same_picture(const char *first, const char *second)
{
	Drawing a = draw_content(first), b = draw_content(second);
	int most = 0;
	for (int k = 0; a.pixels && b.pixels && k < EDGE * EDGE; k++)
		while (differs(a.pixels[k], b.pixels[k], most))
			most++;
	if (!a.pixels || !b.pixels || most > 1)
		fail("%s: %d %d, up to %d away from %s", first, a.status, b.status, most, second);
	close_drawing(&a);
	close_drawing(&b);
}

/* Splitting a label into words changes neither its length nor its opacity. */
static void
badges(void)
{
	const char *word = PICK("go", "up", "ok", "zip", "new"), *value = PICK("1", "25", "88", "no");
	const char *opacity = PICK("1", ".25", ".5", ".85"), *adjust = PICK("spacing", "spacingAndGlyphs");
	const int anchor = some(3);
	char start[192], plain[256], split[320];
	snprintf(start, sizeof(start), "<text x='%d' y='%u' font-size='%u' text-anchor='%s' textLength='%u' lengthAdjust='%s'",
		2 + anchor * 18, 14 + some(20), 8 + some(3), (const char *[]) { "start", "middle", "end" }[anchor], 32 + some(5), adjust);
	snprintf(plain, sizeof(plain), "%s opacity='%s'>%s %s</text>", start, opacity, word, value);
	snprintf(split, sizeof(split), "%s><tspan opacity='%s'>%s<tspan> %s</tspan></tspan></text>", start, opacity, word, value);
	same_picture(split, plain);
}

/* After the turn, the triangle covers x = 20 to 30. Turning the box
 * around the original triangle would give x = 10 to 30 instead. */
static void
clipped_triangles(void)
{
	static const char *const effects[] = {
		"", "opacity='.5'", "style='isolation:isolate'", "style='mix-blend-mode:multiply'",
		"clip-path='url(#b)'", "mask='url(#m)'", "filter='url(#f)'",
	};
	for (size_t i = 0; i < sizeof(effects) / sizeof(effects[0]); i++) {
		char group[420], relative[580], absolute[580];
		snprintf(group, sizeof(group), "<clipPath id='b'><rect " EVERY "/></clipPath>"
			"<mask id='m'><rect " EVERY " fill='white'/></mask><filter id='f'><feOffset/></filter>"
			"<g clip-path='url(#a)'><g transform='matrix(1 1 -1 1 20 5)' %s><path d='M0 0H10V10Z'/></g></g>", effects[i]);
		snprintf(relative, sizeof(relative), "<clipPath id='a' clipPathUnits='objectBoundingBox'><rect width='.5' height='1'/></clipPath>%s", group);
		snprintf(absolute, sizeof(absolute), "<clipPath id='a'><rect x='20' y='5' width='5' height='20'/></clipPath>%s", group);
		same_picture(relative, absolute);
	}
}

static void
files(void)
{
	clipped_triangles();
	for (size_t i = 0; i < sizeof(known) / sizeof(known[0]); i++) {
		Drawing g = draw_content(known[i].content);
		if (!g.pixels || differs(g.pixels[known[i].y * EDGE + known[i].x], known[i].color, known[i].most))
			fail("%s: %d, %d %d is %08x instead of %08x", known[i].content, g.status, known[i].x, known[i].y,
				g.pixels ? g.pixels[known[i].y * EDGE + known[i].x] : 0, known[i].color);
		close_drawing(&g);
	}
	for (size_t i = 0; i < sizeof(same) / sizeof(same[0]); i++)
		same_picture(same[i][0], same[i][1]);
	for (size_t i = 0; i < sizeof(strange) / sizeof(strange[0]); i++) {
		Drawing g = draw_content(strange[i]);
		if (!g.pixels)
			fail("%s: %d", strange[i], g.status);
		close_drawing(&g);
	}
}

/* A shape in several bands of rows, whose lines are kept, and with so many more that they aren't. Those lead there and
 * back, so both have the same pixels. */
static void
too_many_lines(void)
{
	enum { WIDTH = 900, HEIGHT = 300, MORE = MOST_EDGES / 2 + 1 };
	static const char start[] = "<svg xmlns='http://www.w3.org/2000/svg' width='900' height='300'><path fill-rule='evenodd' d='"
		"M9 5L850 40L700 299L20 280ZM100 20L800 200L30 260ZM400 9", end[] = "'/></svg>";
	Drawing g[2];
	for (int i = 0; i < 2; i++) {
		char *const file = malloc(sizeof(start) + sizeof(end) + 5 * MORE), *to = file + sizeof(start) - 1;
		memcpy(file, start, sizeof(start) - 1);
		for (int k = 0; i && k < MORE; k++, to += 5)
			memcpy(to, "v9v-9", 5);
		memcpy(to, end, sizeof(end) - 1);
		const int status = open_drawing(&g[i], file, (size_t) (to - file) + sizeof(end) - 1, WIDTH, HEIGHT, DRAW_PIXELS);
		if (status || g[i].status || !g[i].pixels)
			fail("too many lines: %d %d", status, g[i].status);
	}
	int drawn = 0;
	for (int k = 0; g[0].pixels && g[1].pixels && k < WIDTH * HEIGHT; k++) {
		drawn += g[0].pixels[k] != 0;
		if (g[0].pixels[k] != g[1].pixels[k])
			fail("too many lines: %d %d is %08x instead of %08x", k % WIDTH, k / WIDTH, g[1].pixels[k], g[0].pixels[k]);
	}
	if (drawn < WIDTH * HEIGHT / 9)
		fail("too many lines: only %d pixels", drawn);
	close_drawing(&g[0]);
	close_drawing(&g[1]);
}

/* What takes long has its price each time, so that no file can have as much of
 * it as it likes. The content is repeated after what comes before it. */
static void
prices(void)
{
	enum { ALL = EDGE * EDGE, MANY = 20 };
	static const struct {
		const char *before, *content;
		double least;
	} costly[] = {
		{ "", "<g/>", PRICE_ELEMENT },
		{ "<defs><g id='a'><g/><g/><g/></g></defs>", "<use href='#a'/>", 5 * PRICE_ELEMENT },
		{ "<g id='a'><desc/><desc/><desc/><desc/><desc/><desc/><desc/><desc/><desc/><desc/></g>", "<use href='#a'/>", 2 * PRICE_ELEMENT + 10 * PRICE_NODE },
		{ "<style>g g g g{fill:red}</style>", "<g/>", PRICE_ELEMENT + PRICE_RULE + PRICE_CONDITION },
		{ "<path id='a' d='M0 0L1 1L2 2L3 3L4 4L5 5L6 6L7 7L8 8'/>", "<use href='#a'/>", 2 * PRICE_ELEMENT + 34 * PRICE_CHARACTER + 9 * PRICE_EDGE + 16 * PRICE_ROW },
		{ "", "<path fill='none' stroke='red' stroke-dasharray='.1' d='M0 9H40'/>", 400 * PRICE_STEP },
		{ "", "<rect " EVERY "/>", ALL * PRICE_COLOR },
		{ "<linearGradient id='a'>" STOPS "</linearGradient>", "<rect " EVERY " fill='url(#a)'/>", ALL * PRICE_LINEAR + 2 * PRICE_STOP },
		{ "<radialGradient id='a'>" STOPS "</radialGradient>", "<rect " EVERY " fill='url(#a)'/>", ALL * PRICE_RADIAL + 2 * PRICE_STOP },
		{ "<pattern id='a' width='1' height='1'><rect " EVERY "/></pattern>", "<rect " EVERY " fill='url(#a)'/>", ALL * (PRICE_SMOOTH + PRICE_LAYER + PRICE_COLOR) },
		{ "", "<g opacity='.5'><rect " EVERY "/><rect " EVERY "/></g>", ALL * (PRICE_LAYER + 2 * PRICE_COLOR) },
		{ "", "<g style='mix-blend-mode:hue'><rect " EVERY "/></g>", ALL * (PRICE_LAYER + PRICE_BLEND) },
		{ "<mask id='a'><rect " EVERY "/></mask>", "<rect " EVERY " mask='url(#a)'/>", ALL * (2 * PRICE_LAYER + PRICE_FILTER) },
		{ "<clipPath id='a'><circle r='40'/></clipPath>", "<rect " EVERY " clip-path='url(#a)'/>", ALL * 2 * PRICE_LAYER },
		{ FILTER("<feGaussianBlur stdDeviation='3'/>"), "<rect " EVERY " filter='url(#a)'/>", ALL * PRICE_FILTER },
		{ FILTER("<feMorphology radius='3'/>"), "<rect " EVERY " filter='url(#a)'/>", ALL * PRICE_FILTER },
		{ FILTER("<feConvolveMatrix order='5' kernelMatrix='1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1'/>"), "<rect " EVERY " filter='url(#a)'/>", ALL * 25 * PRICE_WEIGHT },
		{ FILTER("<feTurbulence baseFrequency='.1' numOctaves='9'/>"), "<rect " EVERY " filter='url(#a)'/>", ALL * 9 * PRICE_OCTAVE },
		{ FILTER("<feDiffuseLighting><feDistantLight/></feDiffuseLighting>"), "<rect " EVERY " filter='url(#a)'/>", ALL * PRICE_LIGHT },
		{ FILTER("<feComponentTransfer><feFuncR type='gamma'/><feFuncR type='gamma'/></feComponentTransfer>"), "<rect " EVERY " filter='url(#a)'/>", 2 * PRICE_FUNCTION },
		{ "", "<text y='9'>abcdefghi</text>", 9 * PRICE_LETTER },
		{ "<path id='a' d='M0 0L1 1L2 2L3 3L4 4L5 5L6 6L7 7L8 8L99 99'/>", "<text><textPath href='#a'>ab</textPath></text>", 2 * PRICE_LETTER + 9 * PRICE_STEP },
		{ "<marker id='a'/>", "<path marker-mid='url(#a)' d='M0 0L1 1L2 2L3 3L4 4'/>", 3 * PRICE_ELEMENT },
		{ "", "<image " EVERY " href='data:image/png;base64," PNG_FILE "'/>",
			PRICE_PICTURE + 33 * PRICE_BYTE + (80 + 40) * PRICE_LINE + 80 * 40 * PRICE_LOADED + READ_AGAIN * PRICE_CODES },
		/* Three more scans in each of these groups of letters */
		{ "", "<image " EVERY " href='data:image/jpeg;base64," JPEG_FILE "/9r/2v/a/9r/2v/a/9r/2v/a/9r/2v/a'/>",
			PRICE_PICTURE + 84 * PRICE_BYTE + 80 * 40 * (PRICE_LOADED + 12 / SCANS_LOADED) },
		{ FILTER("<feComponentTransfer><feFuncR type='table' tableValues='" TEN_NUMBERS TEN_NUMBERS "'/></feComponentTransfer>"), "<rect " EVERY " filter='url(#a)'/>",
			PRICE_FUNCTION + 40 * PRICE_CHARACTER },
		{ FILTER("<title/><title/><title/><title/><title/><feFlood/>"), "<rect " EVERY " filter='url(#a)'/>", 5 * PRICE_NODE + PRICE_ELEMENT },
		{ "", "<g style='r:1;r:1;r:1;r:1;r:1;r:1;r:1;r:1;r:1;r:1;'/>", PRICE_ELEMENT + 40 * PRICE_CHARACTER + 10 * PRICE_DECLARATION },
		{ "", "<switch><g systemLanguage='de,fr,it,es,nl,pt,sv,da,no,fi'/><g systemLanguage='de,fr,it,es,nl,pt,sv,da,no,fi'/></switch>",
			PRICE_ELEMENT + 60 * PRICE_CHARACTER },
		{ "", "<switch><g requiredFeatures='http://www.w3.org/TR/SVG11/feature#Gradient x'/></switch>", PRICE_ELEMENT + 46 * PRICE_CHARACTER },
	};
	for (size_t i = 0; i < sizeof(costly) / sizeof(costly[0]); i++) {
		uint64_t work[2];
		for (int k = 0; k < 2; k++) {
			length = 0;
			add("<svg xmlns='http://www.w3.org/2000/svg' " EVERY ">%s", costly[i].before);
			for (int n = 0; n < k * MANY; n++)
				add("%s", costly[i].content);
			add("</svg>");
			Drawing g = draw_file(0, 0, DRAW_PIXELS);
			work[k] = g.pixels ? g.work : 0;
			close_drawing(&g);
		}
		if (!work[0] || work[1] < work[0] + MANY * costly[i].least || work[1] > MOST_WORK / 100)
			fail("%s costs %.0f instead of %.0f", costly[i].content, ((double) work[1] - (double) work[0]) / MANY, costly[i].least);
	}
}

/* Measuring a box does not need a canvas. */
static void
large_box(void)
{
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 80 40'><g/></svg>");
	Drawing g = draw_file(4096, 0, 0);
	if (g.status || g.pixels || g.width != 4096 || g.height != 2048 || g.original_width != 80 || g.original_height != 40)
		fail("size of large box: %d, %d %d", g.status, g.width, g.height);
	close_drawing(&g);
	g = draw_file(4096, 0, DRAW_PIXELS);
	if (g.status != 413 || g.pixels)
		fail("large canvas: %d", g.status);
	close_drawing(&g);
}

/* A filter needs pixels that are far outside of the picture. So the layer of
 * its element is wider than any picture. */
static void
wide_layers(void)
{
	for (int height = 4; height; height /= 4)
		for (int i = 0; i < 2; i++) {
			length = 0;
			add("<svg xmlns='http://www.w3.org/2000/svg' width='8192' height='%d'><linearGradient id='a'>" STOPS "</linearGradient>"
				"<rect x='-9000' width='30000' height='4' fill='%s' filter='blur(500px)'/></svg>", height, i ? "url(#a)" : "red");
			Drawing g = draw_file(0, 0, DRAW_PIXELS);
			if (g.width != 8192 || g.height != height || !g.pixels || !g.pixels[0] || !g.pixels[8191])
				fail("wide layer: %d, %d %d", g.status, g.width, g.height);
			close_drawing(&g);
		}
}

/* Every name in the lists has to be found. */
static void
names(void)
{
#define X(name, text, ...) text,
	static const char *const elements[] = { ELEMENTS(X) }, *const attributes[] = { ATTRIBUTES(X) };
#undef X
	for (size_t i = 0; i < sizeof(elements) / sizeof(elements[0]) + sizeof(attributes) / sizeof(attributes[0]); i++) {
		const size_t k = i - sizeof(elements) / sizeof(elements[0]);
		length = 0;
		if (i < sizeof(elements) / sizeof(elements[0]))
			add("<svg xmlns='http://www.w3.org/2000/svg'><g><%s>%s</%s></g></svg>", elements[i], strcmp(elements[i], "foreignObject") ? "" : "a", elements[i]);
		else
			add("<svg xmlns='http://www.w3.org/2000/svg'><g><g %s='%s'/></g></svg>", attributes[k], strcmp(attributes[k], "href") ? "x" : "#x");
		Document d;
		if (open_document(&d, memcpy(malloc(length), text, length), length) || d.count != 4 ||
			(k > i ? d.nodes[3].kind != E_WORDS + 1 + (int) i : !find_attribute(&d, &d.nodes[3], (int) k)))
			fail("%.*s isn't found", (int) length, text);
		close_document(&d);
	}
}

/* A cleaned file looks like its source, and stays as it is if it's cleaned
 * again. */
static void
check_vector(const Text *from, const Drawing *g, int edge)
{
	length = g->length;
	if (length > sizeof(text))
		return;
	memcpy(text, g->vector, length);
	Drawing again = draw_file(edge, edge, DRAW_PIXELS | DRAW_VECTOR);
	if (!again.vector || again.length != length || memcmp(again.vector, text, length))
		fail("%.*s: cleaned %.*s, and then %.*s", (int) from->length, from->data, (int) length, text, (int) again.length, again.vector);
	else if (!again.safe || again.width != g->width || again.height != g->height || again.status != g->status)
		fail("%.*s: %d, cleaned %.*s: %d", (int) from->length, from->data, g->status, (int) length, text, again.status);
	for (int i = 0; g->pixels && again.pixels && i < smaller(g->width * g->height, again.width * again.height); i++)
		if (looks_different(g->pixels[i], again.pixels[i])) {
			fail("%.*s with %d pixels: cleaned %.*s looks different", (int) from->length, from->data, edge, (int) length, text);
			break;
		}
	close_drawing(&again);
}

/* What is left of a file when it is cleaned */
static void
cleaned(void)
{
	static const char *const files[][2] = {
		/* The vector shows the same static picture as the pixels. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><rect width='9' height='5'><animate attributeName='x' from='0' to='20' dur='2s'/>"
			"<animateMotion dur='2s'><mpath href='#p'/></animateMotion><animateTransform attributeName='transform' type='translate' from='0 0' to='20 0' dur='2s'/>"
			"<set attributeName='x' to='20' begin='1s'/></rect><path id='p' d='M0 0L20 0'/></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><rect width=\"9\" height=\"5\"/><path id=\"p\" d=\"M0 0L20 0\"/></svg>" },
		/* Keep the neighboring rules, even in a group or with a quoted name. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@media screen{a{fill:red} @KEYFRAMES pulse{from{opacity:0}to{opacity:1}}b{fill:blue}}"
			"@-webkit-keyframes 'a,b'{to{opacity:0}}rect{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>@media screen{a{fill:red}b{fill:blue}}rect{fill:red}</style></svg>" },
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>rect[data-name='a,@keyframes pulse']{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>rect[data-name='a,@keyframes pulse']{fill:red}</style></svg>" },
		/* Escaped quotes in a keyframe name don't close the string. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>g{fill:red}@keyframes 'Bob\\'s pulse'{to{opacity:0}}"
			"@keyframes pulse{to{opacity:1}}rect{fill:blue}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>g{fill:red}rect{fill:blue}</style></svg>" },
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@keyframes pulse{to{font-family:'Bob\\'s Script'}}rect{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>rect{fill:red}</style></svg>" },
		/* The same punctuation can be part of an unquoted name. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@keyframes a\\\"b{to{opacity:0}}@keyframes a\\{b{to{opacity:1}}"
			"@keyframes a\\[b{to{font-family:a\\}b}}rect{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>rect{fill:red}</style></svg>" },
		/* A comment inside a block has already been removed. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@keyframes a\\\"b{/* don't } */to{opacity:0}}rect{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>rect{fill:red}</style></svg>" },
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@media print{/* don't } */g{fill:blue}}"
			"@keyframes a{/* it's { */to{opacity:0}}rect{fill:red}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>@media print{ g{fill:blue}}rect{fill:red}</style></svg>" },
		/* Nothing gets loaded, and everything else stays. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><style>@import 'a';@IMPORT url(#a);.a{fill:image(a);r:1!important;cx:src(a)}@media{b{r:calc(1)}}</style></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>.a{r:1!important;}@media{b{r:calc(1)}}</style></svg>" },
		/* The text of an entity stays as it is after its use in a style sheet. */
		{ "<!DOCTYPE svg [<!ENTITY e '/*a*/b'>]><svg xmlns='http://www.w3.org/2000/svg'><style>&e;</style><text>&e;</text></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><style>b</style><text>/*a*/b</text></svg>" },
		{ "<!DOCTYPE svg [<!ENTITY e \"<g fill='/*a*/red'/>\">]><svg xmlns='http://www.w3.org/2000/svg'>&e;&e;<g data-a='&e;'/></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><g fill=\"red\"/><g fill=\"red\"/><g data-a=\"&lt;g fill='/*a*/red'/>\"/></svg>" },
		{ "<svg xmlns='http://www.w3.org/2000/svg'><rect class=' a b '/></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><rect class=\" a b \"/></svg>" },
		/* Text on both sides of a comment or CDATA section becomes one. */
		{ "<svg xmlns='http://www.w3.org/2000/svg'><text>]]<!--x-->>x]]<![CDATA[>]]></text><title>A<!--x--> <!--x-->B</title></svg>",
			"<svg xmlns=\"http://www.w3.org/2000/svg\"><text>]]&gt;x]]&gt;</text><title>A B</title></svg>" },
	};
	for (size_t i = 0; i < sizeof(files) / sizeof(files[0]); i++) {
		length = 0;
		add("%s", files[i][0]);
		Drawing g = draw_file(EDGE, EDGE, DRAW_VECTOR);
		if (!g.vector || g.length != strlen(files[i][1]) || memcmp(g.vector, files[i][1], g.length))
			fail("%s: %d, cleaned %.*s instead of %s", files[i][0], g.status, (int) g.length, g.vector ? g.vector : "", files[i][1]);
		close_drawing(&g);
	}
	static const char *const ends[] = { "@keyframes a\\", "@keyframes 'a\\", "@keyframes a{to{font-family:a\\" };
	for (size_t i = 0; i < sizeof(ends) / sizeof(ends[0]); i++) {
		const Text t = { ends[i], 0, strlen(ends[i]) };
		if (after_keyframes(t) != t.length)
			fail("stopped in the wrong place in %s", ends[i]);
	}
}

/* A value of a file, or a text in it, with everything that is replaced when it
 * is read. The model takes one part after the other. */
static void
values_of_files(void)
{
	enum { NAMED, WORDS, DATA };
	static const struct {
		const char *text, *read[3];
	} parts[] = {
		{ "\r\n", { " ", "\n", "\n" } }, { "\r", { " ", "\n", "\n" } }, { "\n", { " ", "\n", "\n" } }, { "\t", { " ", "\t", "\t" } },
		{ "&amp;", { "&", "&", "&amp;" } }, { "&#x9;", { "\t", "\t", "&#x9;" } }, { "&quot;", { "\"", "\"", "&quot;" } },
		{ "\"", { "\"", "\"", "\"" } }, { "'", { "'", "'", "'" } }, { ">", { ">", ">", ">" } }, { " ", { " ", " ", " " } },
	};
	const int where = some(3), rare = some(3) ? 30 : 3;
	const char quote = *PICK("\"", "'");
	char expected[256] = "x";
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg'><text%s", where == NAMED ? " d=" : where == WORDS ? ">x" : "><![CDATA[x");
	if (where == NAMED)
		add("%cx", quote);
	for (int i = some(100), after = 0; i > 0; i--) {
		const int k = some(rare) ? -1 : some(sizeof(parts) / sizeof(parts[0]));
		/* This quote would end the value, and these two are one end of a line. */
		if (k < 0 || (where == NAMED && *parts[k].text == quote) || (after && *parts[k].text == '\n')) {
			const char other[2] = { 'a' + some(26) };
			add("%s", other);
			strcat(expected, other);
			after = 0;
			continue;
		}
		add("%s", parts[k].text);
		strcat(expected, parts[k].read[where]);
		after = !strcmp(parts[k].text, "\r");
	}
	add("x");
	strcat(expected, "x");
	if (where == NAMED)
		add("%c/></svg>", quote);
	else
		add("%s</text></svg>", where == DATA ? "]]>" : "");
	Document d;
	const Text from = copied();
	const int status = open_document(&d, memcpy(malloc(length), from.data, length), length);
	Text t = { NULL, 0, 0 };
	if (!status && where == NAMED && find_attribute(&d, &d.nodes[2], A_D))
		t = text_of(&d, find_attribute(&d, &d.nodes[2], A_D)->value);
	else if (!status && where != NAMED && d.count == 4)
		t = text_of(&d, (Range) { d.nodes[3].first, d.nodes[3].count });
	if (t.length - t.at != strlen(expected) || memcmp(t.data + t.at, expected, strlen(expected)))
		fail("%.*s: %d, read %.*s instead of %s", (int) length, text, status, (int) (t.length - t.at), t.data ? t.data + t.at : "", expected);
	close_document(&d);
	free((char *) from.data);
}

/* A text with characters of all lengths. Only files with a mistake are refused:
 * a control character, or something that isn't UTF-8 (RFC 3629). */
static void
characters(void)
{
	static const char *const mistakes[] = {
		"\x01", "\x08", "\x0b", "\x0c", "\x0e", "\x1f", "\x80", "\xbf", "\xc3", "\xc0\x80", "\xc1\xbf", "\xe3\x81", "\xe0\x9f\xbf", "\xed\xa0\x80",
		"\xed\xbf\xbf", "\xf0\x9f\x98", "\xf0\x8f\xbf\xbf", "\xf4\x90\x80\x80", "\xf5\x80\x80\x80", "\xff",
	};
	static const uint32_t ends[] = { 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff };
	const int count = 1 + some(80), mistake = some(2) ? some(count) : -1, rare = some(3) ? 20 : 2;
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg'><text>x");
	const size_t start = length - 1;
	for (int i = 0; i < count; i++) {
		if (i == mistake)
			add("%s", mistakes[some(sizeof(mistakes) / sizeof(mistakes[0]))]);
		if (some(rare)) {
			add("%s", PICK("a", "b", " ", "\t", "\n", "=", "!", "~"));
			continue;
		}
		uint32_t c = some(2) ? ends[some(sizeof(ends) / sizeof(ends[0]))] : 0x80 + some(some(2) ? 0xd780 : 0x780);
		char bytes[5] = { 0 };
		const int more = c < 0x80 ? 0 : c < 0x800 ? 1 : c < 0x10000 ? 2 : 3;
		for (int k = more; k > 0; k--, c >>= 6)
			bytes[k] = (char) (0x80 | (c & 63));
		bytes[0] = (char) (c | (more ? 0xff00 >> (more + 1) & 0xff : 0));
		add("%s", bytes);
	}
	add("x");
	const size_t end = length;
	add("</text></svg>");
	Document d;
	const int status = open_document(&d, memcpy(malloc(length), text, length), length);
	const Text t = !status && d.count == 4 ? text_of(&d, (Range) { d.nodes[3].first, d.nodes[3].count }) : (Text) { "", 0, 0 };
	if (status != (mistake < 0 ? 0 : 422) || (!status && (t.length - t.at != end - start || memcmp(t.data + t.at, text + start, end - start))))
		fail("%d characters with mistake %d: %d, %.*s", count, mistake, status, (int) length, text);
	close_document(&d);
}

/* An entity that is used so often that its texts are much longer than the file */
static void
long_entities(void)
{
	enum { SIZE = 200, TIMES = 100 };
	length = 0;
	add("<!DOCTYPE svg [<!ENTITY e '%0*d'>]><svg xmlns='http://www.w3.org/2000/svg'><text>", SIZE, 0);
	for (int i = 0; i < TIMES; i++)
		add("&e;");
	add("</text></svg>");
	Document d;
	const int status = open_document(&d, memcpy(malloc(length), text, length), length);
	/* Each use has a node of its own. */
	uint32_t found = 0;
	for (uint32_t i = 3; !status && i < d.count; i++)
		found += d.nodes[i].count;
	if (found != SIZE * TIMES)
		fail("an entity with %d characters is used %d times: %d, %d characters", SIZE, TIMES, status, (int) found);
	close_document(&d);
}

/* A style with one part that isn't harmless, or with a comment, anywhere */
static void
styles_of_files(void)
{
	static const char *const parts[][2] = {
		{ "", "" }, { "/*a*/", " " }, { "b:src(a);", "" }, { "b:\\73;", "" }, { "@import 'a';", "" }, { "b:url(a);", "b:url(#);" },
		{ "b:url(#a);", "b:url(#a);" },
	};
	const int k = some(sizeof(parts) / sizeof(parts[0])), before = 1 + some(40), behind = 1 + some(40);
	char expected[128];
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg'><g style=\"");
	add("a:%0*d;%sc:%0*d", before, 0, parts[k][0], behind, 0);
	add("\"/></svg>");
	sprintf(expected, "a:%0*d;%sc:%0*d", before, 0, parts[k][1], behind, 0);
	Document d;
	const int status = open_document(&d, memcpy(malloc(length), text, length), length);
	const Attribute *const a = status ? NULL : find_attribute(&d, &d.nodes[2], A_STYLE);
	const Text t = a ? text_of(&d, a->value) : (Text) { "", 0, 0 };
	if (t.length - t.at != strlen(expected) || memcmp(t.data + t.at, expected, strlen(expected)))
		fail("%.*s: %d, read %.*s instead of %s", (int) length, text, status, (int) (t.length - t.at), t.data + t.at, expected);
	close_document(&d);
}

/* The same outline at the start and near the end of a file needs the same
 * amount of memory. A long list of large arcs needs several passes to grow. */
static void
outline_room(void)
{
	const size_t at = sizeof(text) / 2;
	for (int kind = 0; kind < 3; kind++) {
		length = at;
		add("%s", kind == 0 ? "1,2 3,4 5,6" : kind == 1 ? "M1 2H3V4Z" : "M0 0a");
		if (kind == 2)
			for (int i = 0; i < 1024; i++)
				add("1 1 0 110 1 ");
		const Text value = { text + at, 0, length - at }, later = { text, at, length };
		Outline a = { 0 }, b = { 0 };
		if (kind) {
			outline_path(&a, value);
			outline_path(&b, later);
		} else {
			outline_points(&a, value, 1);
			outline_points(&b, later, 1);
		}
		if (a.failed || b.failed || !a.used || (kind == 2 && a.used != 1 + 24 * 1024) || a.used != b.used || a.most != b.most)
			fail("outline %d: %d and %d points in room for %d and %d", kind, a.used, b.used, a.most, b.most);
		close_outline(&a);
		close_outline(&b);
	}
}

/* The box around a random outline that is moved, from many places on it. They
 * are at most this much away from the farthest ones. */
static void
boxes(void)
{
	enum { PLACES = 2000, STEPS = 6 };
	Outline o = { 0 };
	if (!open_outline(&o, 3 * STEPS))
		return;
	const Transform m = { real(-2, 2), real(-2, 2), real(-2, 2), real(-2, 2), real(-50, 50), real(-50, 50) };
#define MOVED(p) ((Point) { m.a * (p).x + m.c * (p).y + m.e, m.b * (p).x + m.d * (p).y + m.f })
	Box all = nowhere;
	Point start = { 0, 0 }, now = start;
	int drawn = 0;
	for (int i = 0; i < STEPS; i++) {
		static const int kinds[] = { PATH_MOVE, PATH_LINE, PATH_QUAD, PATH_CUBIC, PATH_CLOSE };
		const int kind = i ? kinds[some(5)] : PATH_MOVE, n = points_of(kind);
		Point p[3], to[3];
		for (int k = 0; k < n; k++) {
			p[k] = (Point) { real(-100, 100), real(-100, 100) };
			to[k] = MOVED(p[k]);
		}
		outline_step(&o, kind, p);
		if (kind == PATH_MOVE) {
			start = now = to[0];
			drawn = 0;
			continue;
		}
		if (!drawn++)
			add_point(&all, now);
		for (int k = 0; n && k <= PLACES; k++) {
			const double t = (double) k / PLACES, u = 1 - t;
			const double weights[3][4] = { { u, t }, { u * u, 2 * u * t, t * t }, { u * u * u, 3 * u * u * t, 3 * u * t * t, t * t * t } };
			Point at = { weights[n - 1][0] * now.x, weights[n - 1][0] * now.y };
			for (int j = 0; j < n; j++) {
				at.x += weights[n - 1][j + 1] * to[j].x;
				at.y += weights[n - 1][j + 1] * to[j].y;
			}
			add_point(&all, at);
		}
		now = n ? to[n - 1] : start;
	}
#undef MOVED
	const Box box = outline_bounds(&o, &m);
	/* A curve bends by less than this between two places. */
	const double more = 6 * 800. / PLACES / PLACES, less = 1e-9;
	if (is_empty(&all) != is_empty(&box) || (!is_empty(&all) && (box.left > all.left + less || box.left < all.left - more ||
		box.top > all.top + less || box.top < all.top - more || box.right < all.right - less || box.right > all.right + more ||
		box.bottom < all.bottom - less || box.bottom > all.bottom + more)))
		fail("the box is %g %g %g %g instead of %g %g %g %g", box.left, box.top, box.right, box.bottom, all.left, all.top, all.right, all.bottom);
	close_outline(&o);
}

/* Ids that were made to have the same place in the table of names. All of them
 * are found, or the file is refused: Each one is compared with those in front
 * of it, which would take too long for thousands. */
static void
same_places(void)
{
	enum { MOST = 256 };
	for (int count = MOST; count <= MOST + 1; count++) {
		length = 0;
		add("<svg xmlns='http://www.w3.org/2000/svg'>");
		for (int i = 0, found = 0; found < count; i++) {
			char id[12];
			sprintf(id, "%x", i);
			/* The same as in slot_of(), for at most 1024 places */
			uint32_t hash = 0;
			for (const char *c = id; *c; c++)
				hash = (hash ^ (uint8_t) *c) * 0x01000193;
			if ((hash ^ hash >> 15) & 1023)
				continue;
			add("<g id='%s'/>", id);
			found++;
		}
		add("</svg>");
		Document d;
		const int status = open_document(&d, (char *) copied().data, length);
		if (status != (count > MOST ? 413 : 0))
			fail("%d ids with the same place: %d", count, status);
		for (uint32_t i = 2; !status && i < d.count; i++)
			if (node_named(&d, find_attribute(&d, node_at(&d, i), A_ID)->value) != i)
				fail("the id of node %d of %d isn't found", (int) i, count);
		close_document(&d);
	}
}

/* Large files in which something is repeated. They take a moment, don't use up
 * the stack, and what is cleaned is a file again. */
static void
long_files(void)
{
	enum { PARTS = 5 };
	static const struct {
		const char *text;
		int times;
	} files[][PARTS] = {
		{ { "<rect " EVERY " fill='", 1 }, { "url(#a) ", 130000 }, { "'/>", 1 } },
		{ { "<rect " EVERY " style='stroke-dasharray:", 1 }, { "1 ", 60000 }, { "!important", 1 }, { ";stroke-dasharray:1", 10000 }, { "'/>", 1 } },
		{ { "<g data-", 1 }, { "a", (1 << 16) - 5 }, { "='b'/>", 1 } },
		{ { "<style>g + g, g:first-child { fill: red }</style><g>", 1 }, { "<g/>", 60000 }, { "</g>", 1 } },
	};
	for (size_t i = 0; i < sizeof(files) / sizeof(files[0]); i++) {
		char *file = malloc(1 << 20);
		char *to = file + sprintf(file, "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 40 40'>");
		for (int k = 0; k < PARTS && files[i][k].text; k++)
			for (int times = files[i][k].times; times > 0; times--)
				to = stpcpy(to, files[i][k].text);
		to = stpcpy(to, "</svg>");
		const clock_t start = clock();
		Drawing g, again = { 0 };
		int status = open_drawing(&g, file, to - file, EDGE, EDGE, DRAW_PIXELS | DRAW_VECTOR);
		const double seconds = (double) (clock() - start) / CLOCKS_PER_SEC;
		if (g.vector)
			status = open_drawing(&again, memcpy(malloc(g.length), g.vector, g.length), g.length, EDGE, EDGE, DRAW_VECTOR);
		if (status || !again.safe || g.status || seconds > 10)
			fail("%s%s…: %d %d, %g s, or something else when it is cleaned again", files[i][0].text, files[i][1].text, status, g.status, seconds);
		close_drawing(&g);
		close_drawing(&again);
	}
}

/* An element of a random file. They are in the order of the text. */
typedef struct {
	int parent;
	const char *kind, *class, *id, *data;
} Element;

/* One condition of a selector: a sign for what it asks for, and what is between
 * it and the one in front of it. They are about the same element if this is
 * nothing. */
typedef struct {
	char joint, sign;
	const char *name, *value;
} Condition;

/* The next element with the same parent, forward or back, or -1 */
static int
beside(const Element *e, int count, int number, int way)
{
	int i = number + way;
	while (i >= 0 && i < count && e[i].parent != e[number].parent)
		i += way;
	return i < count ? i : -1;
}

static int
compares(const char *value, char sign, const char *asked)
{
	const size_t n = strlen(asked), all = strlen(value);
	switch (sign) {
	case '=':
		return !strcmp(value, asked);
	case '^':
		return !strncmp(value, asked, n);
	case '$':
		return all >= n && !strcmp(value + all - n, asked);
	case '*':
		return strstr(value, asked) != NULL;
	case '|':
		return !strncmp(value, asked, n) && (!value[n] || value[n] == '-');
	default:
		for (const char *at = value; (at = strstr(at, asked)); at++)
			if ((at == value || at[-1] == ' ') && (!at[n] || at[n] == ' '))
				return 1;
		return 0;
	}
}

static int
holds(const Element *e, int count, int number, const Condition *c)
{
	const char *value = !strcmp(c->name, "class") ? e[number].class : !strcmp(c->name, "id") ? e[number].id : e[number].data;
	switch (c->sign) {
	case '<':
		return !strcmp(c->name, "*") || !strcmp(c->name, e[number].kind);
	case ':':
		if (!strcmp(c->name, "root"))
			return e[number].parent < 0;
		return beside(e, count, number, c->name[0] == 'f' ? -1 : 1) < 0;
	case '?':
		return value != NULL;
	default:
		return value && compares(value, c->sign == '#' ? '=' : c->sign, c->value);
	}
}

/* Whether these conditions are met, the last of them by this element */
static int
matches(const Element *e, int count, int number, const Condition *c, int n)
{
	if (number < 0 || !holds(e, count, number, &c[n - 1]))
		return 0;
	if (n == 1)
		return 1;
	switch (c[n - 1].joint) {
	case '>':
		return matches(e, count, e[number].parent, c, n - 1);
	case '+':
		return matches(e, count, beside(e, count, number, -1), c, n - 1);
	case ' ':
		for (int i = e[number].parent; i >= 0; i = e[i].parent)
			if (matches(e, count, i, c, n - 1))
				return 1;
		return 0;
	default:
		return matches(e, count, number, c, n - 1);
	}
}

/* Add a random condition to the text. Returns how much it weighs. */
static int
add_condition(Condition *c, int first)
{
	const char joint = first ? ' ' : PICK("", " ", " ", ">", "+")[0];
	/* The kind of an element comes in front of its other conditions. */
	const char sign = joint && some(3) ? '<' : PICK(".", ".", "#", ":", "?", "=", "~", "|", "^", "$", "*")[0];
	*c = (Condition) { joint, sign, "class", PICK("a", "b", "ab") };
	if (!first && joint)
		add("%s%c%s", joint == ' ' ? "" : PICK("", " "), joint, joint == ' ' ? "" : PICK("", " "));
	switch (sign) {
	case '<':
		c->name = PICK("g", "rect", "svg", "*");
		add("%s", c->name);
		return strcmp(c->name, "*") ? 1 : 0;
	case '#':
		c->name = "id";
		c->value = PICK("a", "b", "c");
		add("#%s", c->value);
		return 10000;
	case '.':
		add(".%s", c->value);
		return 100;
	case ':':
		c->name = PICK("first-child", "last-child", "root");
		add(":%s", c->name);
		return 100;
	case '?':
		c->name = PICK("class", "id", "data-a");
		add("[%s]", c->name);
		return 100;
	default:
		c->name = PICK("class", "id", "data-a");
		if (sign == '=' && !some(3))
			c->value = "";
		else if (sign != '~')
			c->value = PICK("a", "b", "a b", "a-b");
		add("[%s%.*s='%s']", c->name, sign != '=', &sign, c->value);
		return 100;
	}
}

/* Random style sheets: which rule sets the color of each element */
static void
selectors(void)
{
	enum { MOST = EDGE, RULES = 6, LONGEST = 6 };
	Element e[MOST] = { { -1, "svg", NULL, NULL, NULL }, { 0, "style", NULL, NULL, NULL } };
	Condition c[RULES][LONGEST];
	int sizes[RULES], weights[RULES] = { 0 }, colors[MOST];
	const int count = 3 + some(MOST - 2), rules = 1 + some(RULES);
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 40 40'><style>");
	for (int k = 0; k < rules; k++) {
		sizes[k] = 1 + some(LONGEST);
		for (int i = 0; i < sizes[k]; i++)
			weights[k] += add_condition(&c[k][i], !i);
		add(some(2) ? "{fill:#%02x00ff" : "{fill:rgb(%d,0,255)", k + 1);
		if (!some(4)) {
			add("%s", PICK("!important", " ! Important", "!important ;"));
			weights[k] += 1 << 20;
		}
		add("}");
	}
	add("</style>");
	int open = 0;
	for (int i = 2; i < count; i++) {
		for (; open && !some(3); open = e[open].parent)
			add("</g>");
		e[i] = (Element) { open, some(2) && i < count - 1 ? "g" : "rect", some(3) ? PICK("", "a", "b", "a b", "ab a", " a", "b ") : NULL,
			some(3) ? PICK("a", "b", "c") : NULL, some(3) ? PICK("a", "a b", "a-b") : NULL };
		add("%s<%s", PICK("", " ", "x", "<!-- -->"), e[i].kind);
		if (e[i].class)
			add(" class='%s'", e[i].class);
		if (e[i].id)
			add(" id='%s'", e[i].id);
		if (e[i].data)
			add(" data-a='%s'", e[i].data);
		if (e[i].kind[0] == 'g') {
			add(">");
			open = i;
		} else {
			add(" x='%d' width='1' height='1'/>", i);
		}
	}
	for (; open; open = e[open].parent)
		add("</g>");
	add("</svg>");
	Drawing g = draw_file(EDGE, EDGE, DRAW_PIXELS);
	for (int i = 0; i < count; i++) {
		int best = -1;
		for (int k = 0; k < rules; k++)
			if (matches(e, count, i, c[k], sizes[k]) && (best < 0 || weights[k] >= weights[best]))
				best = k;
		colors[i] = best >= 0 ? best + 1 : i ? colors[e[i].parent] : 0;
		const uint32_t expected = colors[i] ? 0xff0000ff | (uint32_t) colors[i] << 16 : 0xff000000;
		if (e[i].kind[0] == 'r' && (!g.pixels || g.pixels[i] != expected)) {
			fail("element %d of %.*s has the color %08x instead of %08x", i, (int) length, text, g.pixels ? g.pixels[i] : 0, expected);
			break;
		}
	}
	close_drawing(&g);
}

/* Put several contents together, and damage them. */
static void
damages(void)
{
	static char before[sizeof(text)];
	static const char *const pieces[] = { "url(#a)", "<", ">", "/>", "</g>", "'", "\"", "&", "&lt;", "&#99999999;", "-", "1e9", "1e-9", ".", "%", "/*", "*/", "{", "}", ";",
		"<g>", "<use href='#a'/>", " id='a'", " transform='scale(-1 2)'", "<!--", "-->", "<![CDATA[", "]]>", "0", "99999", "\xc3\xa9", "\xff", "inherit", "none", "@media",
		"<text>", "<tspan>", "<svg>", "</svg>", " filter='url(#a)'", " mask='url(#a)'", " opacity='.5'", " style='fill:red'", " style='--a:var(--b, red);fill:var(--a)'", "var(--a", "--a:1;", "<foreignObject>", "</foreignObject>", "a", "em", "rotate(", "z", "a1 1 0 0 1 2 3" };
	const int all = sizeof(known) / sizeof(known[0]), pairs = sizeof(same) / sizeof(same[0]), others = sizeof(strange) / sizeof(strange[0]);
	length = 0;
	add("<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 40 40'>");
	for (int i = 1 + some(3); i; i--) {
		const int which = some(all + 2 * pairs + others);
		const char *content = which < all ? known[which].content : which < all + 2 * pairs ? same[(which - all) / 2][(which - all) % 2] : strange[which - all - 2 * pairs];
		add(some(4) ? "%s" : "<g opacity='.5'>%s</g>", content);
	}
	add("</svg>");
	for (int i = some(6); i; i--) {
		const size_t at = some(length), more = some(3) ? 0 : some(9);
		const char *piece = pieces[some(sizeof(pieces) / sizeof(pieces[0]))];
		const size_t n = some(6) ? strlen(piece) : 0, end = at + more < length ? at + more : length;
		memcpy(before, text, length);
		memcpy(text + at, piece, n);
		memcpy(text + at + n, before + end, length - end);
		length += n - (end - at);
	}
	const int edge = 1 + some(64);
	const Text from = copied();
	Drawing g = draw_file(edge, edge, DRAW_PIXELS | DRAW_VECTOR);
	if (!g.vector != (g.status == 422 || g.html) || (g.status && g.status != 415 && g.status != 413 && g.status != 422))
		fail("damaged: %d %.*s", g.status, (int) length, text);
	if (g.vector)
		check_vector(&from, &g, edge);
	free((char *) from.data);
	close_drawing(&g);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 1000);
	names();
	files();
	outline_room();
	prices();
	too_many_lines();
	large_box();
	wide_layers();
	cleaned();
	long_entities();
	same_places();
	long_files();
	for (int i = 0; i < count && failures < 10; i++) {
		for (int k = 0; k < 4; k++) {
			numbers();
			colors_of_css();
			transforms();
			paths();
			boxes();
			characters();
			values_of_files();
			styles_of_files();
			polygons();
			opposites();
			bands();
			curves();
			damages();
			selectors();
		}
		icons();
		badges();
	}
	return finish();
}

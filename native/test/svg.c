/* The parts that draw SVG files: numbers, colors, transforms, paths, areas and
 * whole icons. The references here follow the specifications, are slow, and
 * share no code with them. */
#include "../svg/cover.h"
#include "../svg/path.h"
#include "../svg/stamp.h"
#include "check.h"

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
	add("%s", PICK("", " ", ",", "-1", "+", "em", "ex", "q", "%"));
	Text t = copied();
	double v = 0;
	const int found = read_number(&t, &v);
	/* All digits are written, so a second point doesn't belong to it. */
	if (found != isfinite(expected) || (found && (t.at != end || !close_to(v, expected, 1e-15))))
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
			off = 0.5;
			add("%s(%.9f%s%s%.9f%%%s%.9f%%", PICK("hsl", "hsla", "Hsl"), h, PICK("", "deg"), comma, s * 100, comma, l * 100);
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
			if (fabs(found[i] - fmin(fmax(c[i], 0), 255)) > (i < 3 ? off : 0) + 1e-5)
				fail("color %.*s: %d is %d instead of %.2f", (int) length, text, i, found[i], c[i]);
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
			add("%s", k + 1 < count ? PICK(",", " ", " , ") : PICK("", " "));
		}
		add(")%s", PICK("", " ", ",", " , "));
	}
	Text t = copied();
	Transform m;
	if (!read_transform(&t, &m) || t.at != length) {
		fail("transform %.*s: not read, %zu", (int) length, text, t.at);
	} else {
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
		if (read_transform(&w, &m))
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
			if (cell && !(x >= c->left && x < c->right && y >= c->top && y < c->bottom))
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
add_point(Shape *s, const Transform *m, double x, double y)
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
			add_point(s, &m, k[0].x, k[0].y);
			for (int step = 1 + some(4); step; step--) {
				for (int j = 1; j < 4; j++)
					k[j] = (Point) { real(-6, 42), real(-6, 42) };
				if (some(2)) {
					k[1] = k[3];
					d += sprintf(d, "L%.17g %.17g", k[3].x, k[3].y);
					add_point(s, &m, k[3].x, k[3].y);
				} else {
					d += sprintf(d, "C%.17g %.17g %.17g %.17g %.17g %.17g", k[1].x, k[1].y, k[2].x, k[2].y, k[3].x, k[3].y);
					for (int j = 1; j <= 200; j++) {
						const Point p = on_cubic(k, j / 200.);
						add_point(s, &m, p.x, p.y);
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
					add_point(s, &m, start.x, start.y);
					add_point(s, &m, p.x, p.y);
					add_point(s, &m, q.x, q.y);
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
				add_point(s, &m, cx + rx * cos((i + j / 50.) * M_PI / 2), cy + ry * sin((i + j / 50.) * M_PI / 2));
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

/* Icons with random shapes: first each shape on its own, and then all of them
 * on top of each other */
static void
icons(void)
{
	static Shape shapes[4];
	static uint32_t alone[4][MOST_STAMP * MOST_STAMP], pixels[MOST_STAMP * MOST_STAMP];
	const int edge = 1 + some(some(8) ? 20 : 60), n = 1 + some(4), group = some(2), rule = group && some(2);
	const Transform outer = group ? (Transform) { real(0.5, 1), real(-0.5, 0.5), real(-0.5, 0.5), real(0.5, 1), real(-5, 5), real(-5, 5) } : unchanged;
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
		const Text t = copied();
		uint32_t *const to = i < n ? alone[i] : pixels;
		const int status = draw_stamp((const uint8_t *) t.data, t.length, to, edge);
		if (status)
			fail("icon %.*s: %d", (int) length, text, status);
		free((char *) t.data);
		if (i == n || status)
			continue;
		const Shape *s = &shapes[i];
		for (int at = 0; at < edge * edge; at++) {
			double exact = 0;
			for (int k = 0, from = 0; k < s->count; from = s->ends[k++])
				exact += area(s->p + from, s->ends[k] - from, at % edge, at / edge);
			exact = fabs(exact);
			exact = s->even_odd ? fabs(exact - 2 * floor(exact / 2 + 0.5)) : fmin(exact, 1);
			const uint8_t *found = (const uint8_t *) &to[at];
			/* Eight levels, and a tolerance for the curves */
			if (fabs(found[3] - 255 * exact * s->opacity) > 255 * s->opacity * (0.5 / 8 + 0.06) + 1)
				fail("icon %.*s of %d: %d %d has the opacity %d instead of %.2f", (int) length, text, edge, at % edge, at / edge,
					found[3], 255 * exact * s->opacity);
			for (int k = 0; k < 3; k++)
				if (found[3] && abs(found[2 - k] - s->color[k]) > 128 / found[3] + 1)
					fail("icon %.*s: %d has the color %d instead of %d", (int) length, text, at, found[2 - k], s->color[k]);
		}
	}
	for (int at = 0; at < edge * edge && !failures; at++) {
		double c[4] = { 0, 0, 0, 0 };
		for (int i = 0; i < n; i++) {
			const uint8_t *top = (const uint8_t *) &alone[i][at];
			const double a = top[3] / 255.;
			for (int k = 0; k < 3; k++)
				c[k] = c[k] * (1 - a) + shapes[i].color[2 - k] * a;
			c[3] = c[3] * (1 - a) + a;
		}
		const uint8_t *found = (const uint8_t *) &pixels[at];
		if (fabs(found[3] - 255 * c[3]) > 0.5 * n + 1e-6)
			fail("icon %.*s: %d has the opacity %d instead of %g", (int) length, text, at, found[3], 255 * c[3]);
		for (int k = 0; k < 3; k++)
			if (found[3] && fabs(found[k] - c[k] / c[3]) > (n + 1) / c[3] + 1)
				fail("icon %.*s: %d has the color %d instead of %g, opacity %d", (int) length, text, at, found[k], c[k] / c[3], found[3]);
	}
	/* Damage it. Nothing may be read or written elsewhere. */
	for (int i = 0; i < 20; i++) {
		const size_t was = length;
		length = some(4) ? length : some(length);
		Text t = copied();
		length = was;
		for (int k = some(4); k && t.length; k--)
			((char *) t.data)[some(t.length)] = (char) (some(4) ? (uint8_t) text[some(length)] : some(256));
		const int status = draw_stamp((const uint8_t *) t.data, t.length, pixels, edge);
		if (status && status != 415)
			fail("damaged: %d", status);
		free((char *) t.data);
	}
}

static int
draw_text(const char *body)
{
	static uint32_t pixels[64 * 64];
	length = 0;
	add("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 36 36\">%s</svg>", body);
	return draw_stamp((const uint8_t *) text, length, pixels, 64);
}

static void
refusals(void)
{
	static const char *const others[] = {
		"<path d='M 0,0!'/>", "<path d='L1 2'/>", "<path/>", "<circle r='-1'/>", "<circle/>", "<circle r='1' cx='1px'/>",
		"<path d='M0 0H10V10Z' fill='url(#a)'/>", "<text>abc</text>", "abc", "<image href='foo'/>", "<path style='stroke: red' d='M2,2H8'/>",
		"<path d='M0 0L18 18Z' stroke='red'/>", "<path d='M0 0H10V10Z' fill='currentColor'/>", "<path d='M0 0H10V10Z' fill='#00ff0080'/>",
		"<path d='M0 0H10V10Z' opacity='NaN'/>", "<path d='M0 0H10V10Z' opacity='50%'/>", "<path d='M0 0H10V10Z' transform='rotate(4'/>",
		"<path d='M0 0H10V10Z' clip-path='url(#a)'/>", "<path d='M5 5L9 9'></g>", "<g opacity='0.2'><path d='M0 0H12V12Z'/></g>",
		"<g", "<g><path d='M5 5L9 9'/>", "</svg>", "<path d='M1 1'><g/></path>", "<g fill='red' fill='red'/>", "<g fill='&#114;ed'/>",
		"<g id='\x01'/>", "<g id='\xc3\xa9'/>", "<g id='<'/>", "<g id='a'fill='red'/>", "<g/ >", "<gg/>", "<g id=a/>", "<g><!-- --></g>",
		"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'/>", "<rect width='-1' height='1'/>", "<circle cx='1' cy='1' r='1' x='1'/>",
		"<g fill-rule='odd'/>", "<g clip-rule='odd'/>", "<g xml:space='default'/>",
		"<g><g><g><g><g><g><g><g></g></g></g></g></g></g></g></g>",
	};
	for (size_t i = 0; i < sizeof(others) / sizeof(others[0]); i++)
		if (draw_text(others[i]) != 415)
			fail("accepted %s", others[i]);
	static const char *const usual[] = {
		"", "<g/>", "<path d=''/>", "<rect/>", "<circle r='0'/>", "<g><g><g><g><g><g><g></g></g></g></g></g></g></g>", "<path fill='none' d='M1 1L2 2 3 0'/>",
	};
	for (size_t i = 0; i < sizeof(usual) / sizeof(usual[0]); i++)
		if (draw_text(usual[i]))
			fail("refused %s", usual[i]);
	uint32_t pixel;
	static const char *const roots[] = {
		"<svg viewBox='0 0 36 36'></svg>", "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 72'></svg>", "<svg ", "",
		"<g xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'/>", "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36' width='9'/>",
		"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'/><svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'/>",
	};
	for (size_t i = 0; i < sizeof(roots) / sizeof(roots[0]); i++)
		if (draw_stamp((const uint8_t *) roots[i], strlen(roots[i]), &pixel, 1) != 415)
			fail("accepted %s", roots[i]);
	static const char root[] = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'/>";
	if (draw_stamp((const uint8_t *) root, sizeof(root) - 1, &pixel, 1))
		fail("sizes of icons");
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 1000);
	refusals();
	for (int i = 0; i < count && failures < 10; i++) {
		for (int k = 0; k < 4; k++) {
			numbers();
			colors_of_css();
			transforms();
			paths();
			polygons();
			opposites();
			curves();
		}
		icons();
	}
	return finish();
}

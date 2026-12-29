/* The colors of gradients, pictures and filters of SVG against their
 * definitions in floating point. The code uses vectors with four floats. Its
 * steps in whole numbers have proofs, see formulas.mjs, but only for short rows.
 * So longer ones are compared with one pixel after the other here. */
#include "../svg/paint.c"
#include "../svg/effects.h"
#include "check.h"

/* From blue on, and from 0 to 255 */
typedef struct {
	double part[4];
} Exact;

static double
real(double low, double high)
{
	return low + (high - low) * some(1u << 20) / ((1u << 20) - 1.);
}

static double
inside(double low, double v, double high)
{
	return v > low ? v < high ? v : high : low;
}

/* Some alphas are as frequent as in pictures. No color is larger than alpha. */
static uint32_t
some_pixel(void)
{
	const uint32_t alpha = some(3) ? some(256) : some(2) ? 255 : 0;
	uint32_t pixel = alpha << 24;
	for (int c = 0; c < 3; c++)
		pixel |= (some(4) ? some(alpha + 1) : some(2) ? alpha : 0) << 8 * c;
	return pixel;
}

static Canvas
some_canvas(Area all)
{
	Canvas c;
	if (!open_canvas(&c, all))
		abort();
	for (int i = 0; i < c.count; i++)
		c.pixels[i] = i && !some(5) ? c.pixels[i - 1] : some_pixel();
	return c;
}

static Area
some_area(int most)
{
	const int left = (int) some(40) - 20, top = (int) some(40) - 20;
	return (Area) { left, top, left + 1 + (int) some(most), top + 1 + (int) some(most) };
}

/* A pixel of a canvas, or a transparent one outside of it */
static Exact
exact_at(const Canvas *c, int x, int y)
{
	Exact e = { { 0 } };
	if (x >= c->all.left && x < c->all.right && y >= c->all.top && y < c->all.bottom)
		for (int i = 0; i < 4; i++)
			e.part[i] = *row_at(c, x, y, 1) >> 8 * i & 255;
	return e;
}

/* The pixel for straight parts from 0 to 1 */
static Exact
covered(Exact e)
{
	const double alpha = inside(0, e.part[3], 1);
	for (int i = 0; i < 3; i++)
		e.part[i] = 255 * alpha * inside(0, e.part[i], 1);
	e.part[3] = 255 * alpha;
	return e;
}

static Exact
straight(Exact e)
{
	const double alpha = e.part[3];
	for (int i = 0; i < 3; i++)
		e.part[i] = alpha ? e.part[i] / alpha : 0;
	e.part[3] = alpha / 255;
	return e;
}

/* Results are at most `bound` levels away from exact ones. No color is larger
 * than alpha. */
static void
compare(uint32_t pixel, Exact exact, double bound, Error *error, const char *what, int x, int y)
{
	for (int i = 0; i < 4; i++) {
		const int part = pixel >> 8 * i & 255;
		const double d = add_error(error, part - exact.part[i]);
		if (!(d <= bound) || part > (int) (pixel >> 24))
			fail("%s: part %d at (%d, %d) is %d of alpha %d, not %.4f", what, i, x, y, part, pixel >> 24, exact.part[i]);
	}
}

/* ---- Filters ---- */

#define EACH_PIXEL(c) for (int y = (c).all.top; y < (c).all.bottom; y++) for (int x = (c).all.left; x < (c).all.right; x++)
/* A level is rounded once, and floats aren't exact. */
static const double CLOSE = 0.501;

static void
report(const char *name, const Error *e)
{
	printf("  %-10s largest error %.4f of %ld values\n", name, e->most, e->count);
}

/* feColorMatrix: sums of the straight parts */
static void
matrices(int n)
{
	Error error = { 0 };
	for (; n > 0; n--) {
		Canvas from = some_canvas(some_area(30)), to = some_canvas(from.all);
		float m[20];
		for (int i = 0; i < 20; i++)
			m[i] = some(3) ? (float) real(-2, 2) : (float) some(2);
		if (!some(4))
			for (int i = 0; i < 20; i++)
				m[i] = i % 5 > 2 ? m[i] : 0;
		mix_pixels(&to, &from, m);
		EACH_PIXEL(to) {
			const Exact p = straight(exact_at(&from, x, y));
			Exact sum;
			for (int i = 0; i < 4; i++) {
				const float *row = m + 5 * (i < 3 ? 2 - i : 3);
				sum.part[i] = row[0] * p.part[2] + row[1] * p.part[1] + row[2] * p.part[0] + row[3] * p.part[3] + row[4];
			}
			compare(*row_at(&to, x, y, 1), covered(sum), CLOSE, &error, "feColorMatrix", x, y);
		}
		close_canvas(&from);
		close_canvas(&to);
	}
	report("matrices", &error);
}

/* feComponentTransfer: a table for each part, at the level next to it */
static void
tables(int n)
{
	static float table[4][256];
	Error error = { 0 };
	for (; n > 0; n--) {
		Canvas from = some_canvas(some_area(30)), to = some_canvas(from.all);
		for (int i = 0; i < 4 * 256; i++)
			table[i / 256][i % 256] = (float) real(-0.1, 1.1);
		map_pixels(&to, &from, table);
		EACH_PIXEL(to) {
			Exact p = straight(exact_at(&from, x, y));
			for (int i = 0; i < 4; i++)
				p.part[i] = table[i < 3 ? 2 - i : 3][(int) floor(255 * p.part[i] + 0.5 + 1e-9)];
			compare(*row_at(&to, x, y, 1), covered(p), CLOSE, &error, "feComponentTransfer", x, y);
		}
		close_canvas(&from);
		close_canvas(&to);
	}
	report("tables", &error);
}

/* feComposite with the operator arithmetic: k1 a b + k2 a + k3 b + k4, for
 * parts from 0 to 1 which are multiplied with alpha */
static void
sums(int n)
{
	Error error = { 0 };
	for (; n > 0; n--) {
		const Area all = some_area(30);
		Canvas top = some_canvas(some(2) ? all : some_area(30)), under = some_canvas(some(2) ? all : some_area(30)), to = some_canvas(all);
		float k[4];
		for (int i = 0; i < 4; i++)
			k[i] = some(4) ? (float) real(-2, 2) : 0;
		if (!join_pixels(&to, &top, &under, JOIN_SUM, k))
			abort();
		EACH_PIXEL(to) {
			const Exact a = exact_at(&top, x, y), b = exact_at(&under, x, y);
			Exact sum;
			for (int i = 3; i >= 0; i--) {
				const double v = k[0] * a.part[i] * b.part[i] / 255 + k[1] * a.part[i] + k[2] * b.part[i] + 255. * k[3];
				sum.part[i] = inside(0, v, i < 3 ? sum.part[3] : 255);
			}
			compare(*row_at(&to, x, y, 1), sum, CLOSE, &error, "feComposite", x, y);
		}
		close_canvas(&top);
		close_canvas(&under);
		close_canvas(&to);
	}
	report("sums", &error);
}

/* Which column or row stands for one that can be beyond the edge, or `to` */
static int
place_of(int at, int from, int to, int edge)
{
	if (edge == EDGE_NONE)
		return at < from || at >= to ? to : at;
	while (at < from || at >= to) {
		if (edge == EDGE_COPY)
			at = at < from ? from : to - 1;
		else if (edge == EDGE_WRAP)
			at += at < from ? to - from : from - to;
		else
			at = at < from ? 2 * from - 1 - at : 2 * to - 1 - at;
	}
	return at;
}

/* feConvolveMatrix. With keep_alpha, the code first rounds the straight colors
 * to levels. */
static void
weights(int n)
{
	Error errors[2] = { 0 };
	for (; n > 0; n--) {
		Canvas from = some_canvas(some_area(12)), to = some_canvas(some(2) ? from.all : some_area(12));
		static Weights w;
		w = (Weights) { .width = 1 + some(5), .height = 1 + some(5), .bias = some(2) ? (float) real(-0.5, 0.5) : 0,
			.edge = some(4), .keep_alpha = some(2), .limits = from.all };
		w.x = some(w.width);
		w.y = some(w.height);
		double all = 0;
		for (int i = 0; i < w.width * w.height; i++)
			all += fabsf(w.weights[i] = (float) real(-1, 1));
		if (!sum_pixels(&to, &from, &w))
			abort();
		const Area a = w.limits;
		EACH_PIXEL(to) {
			Exact sum = { { 0 } };
			for (int i = 0; i < w.width * w.height; i++) {
				const int column = place_of(x + i % w.width - w.x, a.left, a.right, w.edge), row = place_of(y + i / w.width - w.y, a.top, a.bottom, w.edge);
				Exact p = column < a.right && row < a.bottom ? exact_at(&from, column, row) : (Exact) { { 0 } };
				if (w.keep_alpha)
					p = straight(p);
				for (int c = 0; c < 4; c++)
					sum.part[c] += w.weights[i] * p.part[c];
			}
			if (w.keep_alpha) {
				const int column = place_of(x, a.left, a.right, w.edge), row = place_of(y, a.top, a.bottom, w.edge);
				for (int c = 0; c < 3; c++)
					sum.part[c] += w.bias;
				sum.part[3] = column < a.right && row < a.bottom ? exact_at(&from, column, row).part[3] / 255 : 0;
				sum = covered(sum);
			} else {
				const double alpha = inside(0, sum.part[3] + 255 * w.bias, 255);
				for (int c = 0; c < 3; c++)
					sum.part[c] = inside(0, sum.part[c] + w.bias * alpha, alpha);
				sum.part[3] = alpha;
			}
			compare(*row_at(&to, x, y, 1), sum, CLOSE + (w.keep_alpha ? all / 2 : 0), &errors[w.keep_alpha], "feConvolveMatrix", x, y);
		}
		close_canvas(&from);
		close_canvas(&to);
	}
	report("weights", &errors[0]);
	report("  straight", &errors[1]);
}

/* ---- Noise: the program in the specification of feTurbulence ---- */

enum { SIZE = 0x100, START = 0x1000 };
static int lattice[2 * SIZE + 2];
static double gradient[4][2 * SIZE + 2][2];

static long
random_after(long at)
{
	long result = 16807 * (at % 127773) - 2836 * (at / 127773);
	return result <= 0 ? result + 2147483647 : result;
}

static void
prepare_noise(long at)
{
	int i, j;
	if (at <= 0)
		at = -(at % (2147483647 - 1)) + 1;
	if (at > 2147483647 - 1)
		at = 2147483647 - 1;
	for (int k = 0; k < 4; k++) {
		for (i = 0; i < SIZE; i++) {
			lattice[i] = i;
			for (j = 0; j < 2; j++)
				gradient[k][i][j] = (double) (((at = random_after(at)) % (SIZE + SIZE)) - SIZE) / SIZE;
			const double s = sqrt(gradient[k][i][0] * gradient[k][i][0] + gradient[k][i][1] * gradient[k][i][1]);
			/* The specification divides by zero here. */
			for (j = 0; j < 2; j++)
				gradient[k][i][j] = s ? gradient[k][i][j] / s : 0;
		}
	}
	while (--i) {
		const int k = lattice[i];
		lattice[i] = lattice[j = (at = random_after(at)) % SIZE];
		lattice[j] = k;
	}
	for (i = 0; i < SIZE + 2; i++) {
		lattice[SIZE + i] = lattice[i];
		for (int k = 0; k < 4; k++)
			for (j = 0; j < 2; j++)
				gradient[k][SIZE + i][j] = gradient[k][i][j];
	}
}

typedef struct {
	int width, height, wrap_x, wrap_y;
} StitchInfo;

static double
noise2(int channel, const double at[2], const StitchInfo *stitch)
{
	double t = at[0] + START;
	int bx0 = (int) t, bx1 = bx0 + 1;
	const double rx0 = t - (int) t, rx1 = rx0 - 1;
	t = at[1] + START;
	int by0 = (int) t, by1 = by0 + 1;
	const double ry0 = t - (int) t, ry1 = ry0 - 1;
	if (stitch) {
		bx0 -= bx0 >= stitch->wrap_x ? stitch->width : 0;
		bx1 -= bx1 >= stitch->wrap_x ? stitch->width : 0;
		by0 -= by0 >= stitch->wrap_y ? stitch->height : 0;
		by1 -= by1 >= stitch->wrap_y ? stitch->height : 0;
	}
	const int i = lattice[bx0 & 255], j = lattice[bx1 & 255];
	by0 &= 255;
	by1 &= 255;
	const double sx = rx0 * rx0 * (3 - 2 * rx0), sy = ry0 * ry0 * (3 - 2 * ry0);
	const double *q = gradient[channel][lattice[i + by0]];
	double u = rx0 * q[0] + ry0 * q[1];
	q = gradient[channel][lattice[j + by0]];
	double v = rx1 * q[0] + ry0 * q[1];
	const double a = u + sx * (v - u);
	q = gradient[channel][lattice[i + by1]];
	u = rx0 * q[0] + ry1 * q[1];
	q = gradient[channel][lattice[j + by1]];
	v = rx1 * q[0] + ry1 * q[1];
	return a + sy * (u + sx * (v - u) - a);
}

/* `tile` has the left and top edge and the size, in the same units as `point`. */
static double
turbulence(int channel, const double point[2], const double base[2], int octaves, int fractal, const double *tile)
{
	StitchInfo stitch = { 0 };
	double frequency[2] = { base[0], base[1] };
	if (tile) {
		for (int i = 0; i < 2; i++) {
			const double low = floor(tile[2 + i] * frequency[i]) / tile[2 + i], high = ceil(tile[2 + i] * frequency[i]) / tile[2 + i];
			if (frequency[i])
				frequency[i] = frequency[i] / low < high / frequency[i] ? low : high;
		}
		stitch.width = (int) (tile[2] * frequency[0] + 0.5);
		stitch.wrap_x = (int) (tile[0] * frequency[0] + START + stitch.width);
		stitch.height = (int) (tile[3] * frequency[1] + 0.5);
		stitch.wrap_y = (int) (tile[1] * frequency[1] + START + stitch.height);
	}
	double sum = 0, at[2] = { point[0] * frequency[0], point[1] * frequency[1] }, ratio = 1;
	for (int octave = 0; octave < octaves; octave++) {
		const double v = noise2(channel, at, tile ? &stitch : NULL);
		sum += (fractal ? v : fabs(v)) / ratio;
		at[0] *= 2;
		at[1] *= 2;
		ratio *= 2;
		if (tile) {
			stitch.width *= 2;
			stitch.wrap_x = 2 * stitch.wrap_x - START;
			stitch.height *= 2;
			stitch.wrap_y = 2 * stitch.wrap_y - START;
		}
	}
	return sum;
}

static void
noises(int n)
{
	Error error = { 0 };
	for (; n > 0; n--) {
		Canvas to = some_canvas(some_area(12));
		const Area a = to.all;
		const Noise noise = { .left = some(2) ? a.left - real(0, 9) : 0, .top = some(2) ? a.top - real(0, 9) : 0, .across = real(0, 0.7), .down = real(0, 0.7),
			.octaves = 1 + some(6), .seed = (int64_t) some(2000) - 1000, .fractal = some(2), .stitched = some(2),
			.tile = { a.left - some(9), a.top - some(9), a.right + some(20), a.bottom + some(20) } };
		make_noise(&to, &noise);
		prepare_noise((long) noise.seed);
		const double tile[4] = { noise.tile.left - noise.left, noise.tile.top - noise.top, noise.tile.right - noise.tile.left, noise.tile.bottom - noise.tile.top };
		const double base[2] = { noise.across, noise.down };
		EACH_PIXEL(to) {
			const double point[2] = { x - noise.left, y - noise.top };
			Exact e;
			for (int i = 0; i < 4; i++) {
				const double v = turbulence(i < 3 ? 2 - i : 3, point, base, noise.octaves, noise.fractal, noise.stitched ? tile : NULL);
				e.part[i] = noise.fractal ? (v + 1) / 2 : v;
			}
			compare(*row_at(&to, x, y, 1), covered(e), CLOSE, &error, "feTurbulence", x, y);
		}
		close_canvas(&to);
	}
	report("noise", &error);
}

/* ---- Light ---- */

/* The table of the specification for the normals of a surface: how much it
 * rises along x, for a pixel in the first column, in the last one, or in
 * another one. `at` has the heights around it, whose rows are turned into
 * columns for y. The rows are missing in front of `from` and behind `to`. */
static double
slope(const double at[3][3], int first, int last, int from, int to)
{
	static const double weights[3] = { 1, 2, 1 };
	const int before = first ? 1 : 0, after = last ? 1 : 2;
	double sum = 0, all = 0;
	for (int i = from; i <= to; i++) {
		sum += weights[i] * (at[i][after] - at[i][before]);
		all += weights[i];
	}
	/* The factors are 1/4, 1/3, 1/2 and 2/3 there. */
	return sum / all * (first || last ? 2 : 1);
}

static double
length_of(const double v[3])
{
	return sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
}

static double
product_of(const double a[3], const double b[3])
{
	return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static void
lights(int n)
{
	Error error = { 0 };
	for (; n > 0; n--) {
		Area a = some_area(12);
		/* The table doesn't have surfaces with a single row or column. */
		a.right += a.right - a.left < 2;
		a.bottom += a.bottom - a.top < 2;
		Canvas from = some_canvas(a), to = some_canvas(a);
		Light l = { .kind = some(3), .focus = some(2) ? 1 : (float) real(0.1, 20), .cone = some(2) ? -2 : (float) real(0.5, 0.95),
			.height = (float) real(-5, 5), .strength = (float) real(0, 2), .shiny = some(2), .exponent = (float) real(1, 40),
			.origin = { real(-9, 9), real(-9, 9) }, .limits = a };
		l.scale[0] = some(2) ? 1 : real(0.3, 3);
		l.scale[1] = some(2) ? 1 : real(0.3, 3);
		double direction[3], place[3];
		for (int i = 0; i < 3; i++) {
			l.color[i] = (float) real(0, 1);
			direction[i] = i < 2 ? real(-1, 1) : real(-1, -0.2);
			place[i] = i < 2 ? real(-20, 20) : l.kind == LIGHT_DISTANT ? real(0, 20) : real(6, 40);
		}
		const double size = length_of(direction), far = l.kind == LIGHT_DISTANT ? length_of(place) : 1;
		for (int i = 0; i < 3; i++) {
			l.direction[i] = (float) (direction[i] / size);
			l.place[i] = (float) (place[i] / far);
		}
		if (!light_pixels(&to, &from, &l))
			abort();
		EACH_PIXEL(to) {
			double across[3][3], down[3][3];
			for (int i = 0; i < 9; i++)
				across[i / 3][i % 3] = down[i % 3][i / 3] = exact_at(&from, x - 1 + i % 3, y - 1 + i / 3).part[3] / 255;
			const int left = x == a.left, right = x == a.right - 1, top = y == a.top, bottom = y == a.bottom - 1;
			double normal[3] = {
				-l.height * l.scale[0] * slope(across, left, right, top, 2 - bottom),
				-l.height * l.scale[1] * slope(down, top, bottom, left, 2 - right), 1,
			};
			const double here[3] = { (x - l.origin[0]) / l.scale[0], (y - l.origin[1]) / l.scale[1], l.height * across[1][1] };
			double light[3], share = 1;
			for (int i = 0; i < 3; i++)
				light[i] = l.kind == LIGHT_DISTANT ? l.place[i] : l.place[i] - here[i];
			const double distance = length_of(light);
			for (int i = 0; i < 3; i++)
				light[i] /= distance;
			if (l.kind == LIGHT_SPOT) {
				const double aim[3] = { l.direction[0], l.direction[1], l.direction[2] }, cosine = -product_of(light, aim);
				share = cosine > 0 ? pow(cosine, l.focus) : 0;
				/* The edge of the cone isn't sharp here. In a pixel, the direction changes
				 * by less than this. */
				const double change = 1 / distance / fmin(l.scale[0], l.scale[1]);
				if (l.cone > -2 && fabs(cosine - l.cone) < 2 * change)
					continue;
				share = l.cone > -2 && cosine < l.cone ? 0 : share;
			}
			double strength;
			if (l.shiny)
				light[2] += 1;
			strength = product_of(normal, light) / length_of(normal) / (l.shiny ? length_of(light) : 1);
			strength = (l.shiny ? pow(fmax(strength, 0), l.exponent) : strength) * share * l.strength;
			Exact e = { { 0 } };
			for (int i = 0; i < 3; i++)
				e.part[i] = inside(0, 255 * strength * l.color[i], 255);
			e.part[3] = l.shiny ? fmax(e.part[0], fmax(e.part[1], e.part[2])) : 255;
			compare(*row_at(&to, x, y, 1), e, CLOSE, &error, "a light", x, y);
		}
		close_canvas(&from);
		close_canvas(&to);
	}
	report("lights", &error);
}

/* ---- Gradients and pictures ---- */

/* The color between two stops. It is as visible as they are, and not multiplied
 * with alpha before. */
static Exact
color_between(const Stop *stops, int count, double t)
{
	int i = 0;
	while (i < count && t >= stops[i].offset)
		i++;
	const Stop *a = &stops[i ? i - 1 : 0], *b = &stops[i < count ? i : count - 1];
	const double way = b->offset > a->offset ? (t - a->offset) / (b->offset - a->offset) : 0;
	Exact e;
	for (int c = 0; c < 4; c++) {
		const double first = (a->color >> 8 * c & 255) / 255. * (c < 3 ? 1 : a->opacity), last = (b->color >> 8 * c & 255) / 255. * (c < 3 ? 1 : b->opacity);
		e.part[c] = first + (last - first) * way;
	}
	return covered(e);
}

static double
turned(double t, int spread)
{
	if (spread == SPREAD_PAD)
		return t;
	const double turns = floor(t);
	return spread == SPREAD_REFLECT && fmod(turns, 2) != 0 ? 1 - (t - turns) : t - turns;
}

/* How far a color may be from the exact one at a place. The code has the slope and the start of a line as
 * floats, and both are up to 255 / length. So the colors of a short part are less exact than others. */
static double
close_at(const Stop *stops, int count, double t)
{
	int i = 0;
	while (i < count && t >= stops[i].offset)
		i++;
	if (!i || i == count)
		return CLOSE;
	return CLOSE + 3 * 255 / (stops[i].offset - stops[i - 1].offset) / (1 << 24);
}

/* The first stop, the last one, and places between them, for parts of all lengths. The start of a part
 * is a float, so a very short part may be a sharp edge instead of a slope. But its colors are
 * always some mix of both stops, with all four channels. */
static void
short_parts(Error *error)
{
	const double starts[] = { 0, 0.3, 0.5, 1 - 1.0 / (1 << 20) };
	const Stop unit[] = { { 0, 0xff2000ff, 0.25 }, { 1, 0xffff6000, 1 } };
	for (int k = 0; k < 4; k++)
		for (double length = 0.01; length > 1e-320; length /= 3) {
			Stop s[] = { unit[0], unit[1] };
			s[0].offset = starts[k];
			s[1].offset = starts[k] + length;
			if (!(s[1].offset > s[0].offset))
				break;
			Shade shades[2 * MOST_SHADES];
			Ink ink = { .shades = shades, .opacity = 1, .count = make_shades(shades, s, 2, 0, 1) };
			for (int i = -1; i <= 5; i++) {
				const double t = i < 0 ? s[0].offset - 0.01 : i > 4 ? s[1].offset + 0.01 : s[0].offset + (s[1].offset - s[0].offset) * i / 4;
				ink.place = (Transform) { .e = t };
				for (ink.kind = INK_LINEAR; ink.kind <= INK_RADIAL && (t >= 0 || ink.kind == INK_LINEAR); ink.kind++) {
					uint32_t pixel;
					ink_colors(&ink, &pixel, 1, 0, 0);
					const int is_known = i < 0 || i > 4 || (i == 0 && !k && (float) length > 0), is_long = length > 1e-4;
					const double way = is_known || is_long ? inside(0, i / 4.0, 1) : inside(0, ((pixel >> 24) / 255.0 - 0.25) / 0.75, 1);
					compare(pixel, color_between(unit, 2, way), is_known ? CLOSE : 2, error, "a short part", i, k);
				}
			}
		}
}

static void
gradients(int n)
{
	Error error = { 0 };
	short_parts(&error);
	for (; n > 0; n--) {
		enum { STOPS = 6, WIDTH = 60 };
		Stop stops[STOPS];
		static Shade shades[STOPS * MOST_SHADES];
		const int count = 1 + some(STOPS);
		double offset = 0;
		for (int i = 0; i < count; i++) {
			offset = some(4) ? offset + (1 - offset) * real(0, 0.6) : offset;
			stops[i] = (Stop) { offset, some_pixel() | (some(2) ? 0 : 255u << 24), some(2) ? 1 : real(0, 1) };
		}
		Ink ink = { .kind = some(4) ? INK_LINEAR : INK_RADIAL, .opacity = 1, .shades = shades, .spread = some(3) };
		ink.count = make_shades(shades, stops, count, 0, 1);
		ink.place = (Transform) { some(8) ? real(-0.1, 0.1) : 0, real(-0.1, 0.1), real(-0.1, 0.1), real(-0.1, 0.1), real(-1, 1), real(-1, 1) };
		uint32_t row[WIDTH];
		const int left = some(20), y = some(20);
		ink_colors(&ink, row, WIDTH, left, y);
		for (int i = 0; i < WIDTH; i++) {
			const Point p = apply(&ink.place, (Point) { left + i + 0.5, y + 0.5 });
			const double t = turned(ink.kind == INK_LINEAR ? p.x : sqrt(p.x * p.x + p.y * p.y), ink.spread);
			/* Both colors are right where one of them ends. */
			int is_edge = ink.spread != SPREAD_PAD && (t < 1e-5 || t > 1 - 1e-5);
			for (int k = 0; k < count; k++)
				is_edge |= fabs(t - stops[k].offset) < 1e-5;
			if (!is_edge)
				compare(row[i], color_between(stops, count, t), close_at(stops, count, t), &error, "a gradient", i, y);
		}
	}
	report("gradients", &error);
}

/* The kernel of Mitchell and Netravali with 1/3 for both parameters */
static double
cubic(double x)
{
	x = fabs(x);
	return x < 1 ? (7 * x * x * x - 12 * x * x + 16 / 3.) / 6 : x < 2 ? (-7 / 3. * x * x * x + 12 * x * x - 20 * x + 32 / 3.) / 6 : 0;
}

static double
tent(double x)
{
	return fmax(1 - fabs(x), 0);
}

static void
pictures(int n)
{
	Error error = { 0 };
	for (; n > 0; n--) {
		enum { WIDTH = 30 };
		const int w = 1 + some(12), h = 1 + some(12);
		Canvas from = some_canvas((Area) { 0, 0, w, h });
		const Ink ink = { .kind = INK_PICTURE, .opacity = 1, .pixels = from.pixels, .width = w, .height = h, .area = w * h, .smooth = 1 + some(2), .repeats = some(2),
			.place = { real(-0.9, 0.9), some(2) ? real(-0.9, 0.9) : 0, real(-0.9, 0.9), real(-0.9, 0.9), real(-9, 9), real(-9, 9) } };
		double (*const kernel)(double) = ink.smooth == SMOOTH_CUBIC ? cubic : tent;
		uint32_t row[WIDTH];
		const int y = some(20);
		ink_colors(&ink, row, WIDTH, 0, y);
		for (int i = 0; i < WIDTH; i++) {
			const Point p = apply(&ink.place, (Point) { i + 0.5, y + 0.5 });
			const int column = (int) floor(p.x - 0.5), line = (int) floor(p.y - 0.5);
			Exact sum = { { 0 } };
			for (int k = 0; k < 16; k++) {
				const int x = column - 1 + k % 4, y = line - 1 + k / 4, edge = ink.repeats ? EDGE_WRAP : EDGE_COPY;
				const Exact e = exact_at(&from, place_of(x, 0, w, edge), place_of(y, 0, h, edge));
				for (int c = 0; c < 4; c++)
					sum.part[c] += e.part[c] * kernel(p.x - 0.5 - x) * kernel(p.y - 0.5 - y);
			}
			for (int c = 3; c >= 0; c--)
				sum.part[c] = inside(0, sum.part[c], c < 3 ? sum.part[3] : 255);
			compare(row[i], sum, CLOSE, &error, "a picture", i, y);
		}
		close_canvas(&from);
	}
	report("pictures", &error);
}

/* How much of a pixel is covered, as one of 255, for the sum of its cells: in eighths, which look good enough */
static uint32_t
coverage_of(uint32_t sum, int even_odd)
{
	double area = fabs((int32_t) sum / (double) FULL);
	if (even_odd) {
		area = fmod(area, 2);
		area = area > 1 ? 2 - area : area;
	}
	return (uint32_t) floor(floor((area < 1 ? area : 1) * 8 + 0.5) * 255 / 8 + 0.5);
}

/* Rows of shapes, one pixel after the other. Most of their pixels are like the one on the left. */
static void
rows(int n)
{
	enum { LONGEST = 100, BEHIND = 4 };
	uint32_t to[LONGEST + BEHIND], from[LONGEST], cells[LONGEST + BEHIND], exact[LONGEST + BEHIND];
	for (int i = 0; i < 100 * n; i++) {
		const int count = (int) some(LONGEST + 1), even_odd = (int) some(2), picture = !some(3), often = (int[]) { 1, 3, 20, 60 }[some(4)];
		const uint32_t color = some(2) ? some_pixel() | 255u << 24 : some_pixel();
		uint32_t sum = 0;
		for (int x = 0; x < count; x++) {
			/* An outline goes around something once, or more often, or only touches a pixel. */
			const uint32_t next = some(often) ? sum : some(2) ? FULL * (some(5) - 2) : some(4 * FULL) - 2 * FULL;
			cells[x] = next - sum;
			sum = next;
			from[x] = some_pixel();
			const uint32_t under = some_pixel();
			to[x] = under;
			exact[x] = over(under, fade(picture ? from[x] : color, coverage_of(sum, even_odd)));
		}
		for (int x = count; x < count + BEHIND; x++)
			to[x] = exact[x] = cells[x] = 12345;
		paint_row(to, picture ? from : NULL, color, cells, count, even_odd);
		for (int x = 0; x < count + BEHIND; x++) {
			if (to[x] != exact[x])
				fail("pixel %d of %d: %08x, not %08x", x, count, to[x], exact[x]);
			if (cells[x] != (x < count ? 0 : 12345))
				fail("cell %d of %d isn't cleared", x, count);
		}
	}
}

/* Straight colors, one pixel after the other */
static void
straight_rows(int n)
{
	enum { LONGEST = 80, BEHIND = 4 };
	uint32_t pixels[LONGEST + BEHIND], old[LONGEST + BEHIND];
	for (int i = 0; i < 100 * n; i++) {
		const int count = (int) some(LONGEST + 1), often = (int[]) { 1, 5, 40 }[some(3)];
		for (int x = 0; x < LONGEST + BEHIND; x++) {
			old[x] = some(often) ? (some(2) ? 0 : 255u << 24 | some(1 << 24)) : some_pixel();
			pixels[x] = old[x];
		}
		make_straight(pixels, (size_t) count);
		for (int x = 0; x < LONGEST + BEHIND; x++) {
			const uint32_t alpha = old[x] >> 24;
			uint32_t exact = old[x];
			if (x < count && alpha && alpha < 255) {
				exact = alpha << 24;
				for (int c = 0; c < 24; c += 8)
					exact |= (uint32_t) ((old[x] >> c & 255) * (255.f / (float) alpha) + 0.5f) << c;
			}
			if (pixels[x] != exact)
				fail("pixel %d of %d: %08x is %08x, not %08x", x, count, old[x], pixels[x], exact);
		}
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 400);
	matrices(n);
	tables(n);
	sums(n);
	weights(n);
	noises(n);
	lights(n);
	gradients(4 * n);
	pictures(n);
	rows(n);
	straight_rows(n);
	return finish();
}

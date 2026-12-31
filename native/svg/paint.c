#include "paint.h"
#include <math.h>
#include <stdlib.h>
#include <wasm_simd128.h>

/* ---- Canvases ---- */

static int
whole_pixel(double v)
PROMISE(writes() gives(returned >= -FAR && returned <= FAR))
{
	return limited_between(-FAR, floor(v), FAR);
}

Area
area_of(const Box *b)
{
	if (is_empty(b))
		return (Area) { 0, 0, 0, 0 };
	return (Area) { whole_pixel(b->left), whole_pixel(b->top), whole_pixel(b->right) + 1, whole_pixel(b->bottom) + 1 };
}

int
open_canvas(Canvas *c, Area all)
{
	*c = (Canvas) { 0 };
	if (no_area(all)) {
		c->pixels = calloc(1, sizeof(uint32_t));
		return c->pixels != NULL;
	}
	const int size = size_of_area(all);
	if (size < 0)
		return 0;
	c->pixels = calloc((size_t) size, sizeof(uint32_t));
	if (!c->pixels)
		return 0;
	c->count = size;
	c->all = c->open = all;
	return 1;
}

void
close_canvas(Canvas *c)
{
	free(c->pixels);
	*c = (Canvas) { 0 };
}

int
open_brush(Brush *b, int width, int height)
{
	b->count = limited((width + 2.) * height, MOST_CELLS);
	if (b->count < MOST_SIDE + 2)
		b->count = MOST_SIDE + 2;
	b->cells = calloc((size_t) b->count, sizeof(uint32_t));
	b->row = malloc(MOST_SIDE * sizeof(uint32_t));
	return b->cells && b->row;
}

void
close_brush(Brush *b)
{
	free(b->cells);
	free(b->row);
	free_edges(&b->kept);
	*b = (Brush) { 0 };
}

/* ---- Pixels on top of others ---- */

/* fade() for four pixels, with one alpha per byte */
static inline v128_t
fade_four(v128_t pixels, v128_t alpha)
{
	const v128_t half = wasm_i16x8_const_splat(128);
	v128_t low = wasm_i16x8_add(wasm_u16x8_extmul_low_u8x16(pixels, alpha), half);
	v128_t high = wasm_i16x8_add(wasm_u16x8_extmul_high_u8x16(pixels, alpha), half);
	low = wasm_u16x8_shr(wasm_i16x8_add(low, wasm_u16x8_shr(low, 8)), 8);
	high = wasm_u16x8_shr(wasm_i16x8_add(high, wasm_u16x8_shr(high, 8)), 8);
	return wasm_u8x16_narrow_i16x8(low, high);
}

static inline v128_t
over_four(v128_t under, v128_t pixels)
{
	const v128_t alpha = wasm_i8x16_shuffle(pixels, pixels, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
	return wasm_i8x16_add(pixels, fade_four(under, wasm_v128_not(alpha)));
}

/* Pixels on top of others, all with the same alpha */
static inline void
add_over(uint32_t *to, const uint32_t *from, int count, uint32_t alpha)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(to, count) && PIXELS(from, count))
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const v128_t same = wasm_i8x16_splat((int8_t) alpha);
	int x = 0;
	for (; x + 4 <= count; x += 4)
	LOOP(writes(x, whole(to)) keeps(x >= 0 && x <= count) lessens(count - x))
	{
		v128_t pixels = wasm_v128_load(from + x);
		if (alpha != 255)
			pixels = fade_four(pixels, same);
		wasm_v128_store(to + x, over_four(wasm_v128_load(to + x), pixels));
	}
	for (; x < count; x++)
	COUNTS(x, count, whole(to))
		to[x] = over(to[x], fade(from[x], alpha));
}

/* More steps for smooth edges wouldn't look better, and fewer colors make
 * smaller files. */
enum { LEVELS = 8 };

/* The values of four pixels as alphas, in all of their bytes. A multiple of
 * FULL is a complete turn of the outline. */
static inline v128_t
levels(v128_t values, int even_odd)
{
	v128_t covered = wasm_i32x4_abs(values);
	if (even_odd) {
		covered = wasm_v128_and(covered, wasm_i32x4_const_splat(2 * FULL - 1));
		covered = wasm_u32x4_min(covered, wasm_i32x4_sub(wasm_i32x4_const_splat(2 * FULL), covered));
	}
	covered = wasm_u32x4_min(covered, wasm_i32x4_const_splat(FULL));
	_Static_assert(FULL / LEVELS == 1 << 14 && LEVELS == 1 << 3, "both are shifts");
	const v128_t steps = wasm_u32x4_shr(wasm_i32x4_add(covered, wasm_i32x4_const_splat(1 << 13)), 14);
	const v128_t alpha = wasm_u32x4_shr(wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(steps, 8), steps), wasm_i32x4_const_splat(1 << 2)), 3);
	return wasm_i8x16_shuffle(alpha, alpha, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12);
}

/* A row that is painted from the left to the right */
typedef struct {
	v128_t sum;                 /* of all cells so far, in all lanes */
	v128_t last;                /* the alpha of the last pixel, in all bytes. For a single color, the pixel */
	uint32_t alpha;             /* of `last` */
} Run;

/* Paint the next four pixels where the outline covers them, and clear their
 * cells. The pixels are those of `from`, or have a single color. */
static inline void
paint_four(Run *r, uint32_t *to, const uint32_t *from, v128_t color, uint32_t *cells, int even_odd)
PROMISE(
	needs(object(r, sizeof(Run)) && PIXELS(to, 4) && PIXELS(cells, 4) && (from == NULL || PIXELS(from, 4)))
	writes(*r, bytes(to, 4 * sizeof(uint32_t)), bytes(cells, 4 * sizeof(uint32_t)))
)
{
	const v128_t none = wasm_i32x4_const_splat(0);
	v128_t sums = wasm_v128_load(cells), pixels = r->last;
	if (wasm_v128_any_true(sums)) {
		wasm_v128_store(cells, none);
		sums = wasm_i32x4_add(sums, wasm_i32x4_shuffle(none, sums, 0, 4, 5, 6));
		sums = wasm_i32x4_add(sums, wasm_i32x4_shuffle(none, sums, 0, 1, 4, 5));
		sums = wasm_i32x4_add(sums, r->sum);
		r->sum = wasm_i32x4_shuffle(sums, sums, 3, 3, 3, 3);
		pixels = levels(sums, even_odd);
		if (!from)
			pixels = fade_four(color, pixels);
		r->last = wasm_i32x4_shuffle(pixels, pixels, 3, 3, 3, 3);
		r->alpha = wasm_u8x16_extract_lane(pixels, 15);
	} else if (!r->alpha) {
		/* Most pixels are covered as much as the one on their left. */
		return;
	} else if (!from && r->alpha == 255) {
		wasm_v128_store(to, pixels);
		return;
	}
	if (from)
		pixels = fade_four(wasm_v128_load(from), pixels);
	wasm_v128_store(to, over_four(wasm_v128_load(to), pixels));
}

/* The same for the last pixels of a row, which are less than four */
static inline void
paint_rest(Run *r, uint32_t *to, const uint32_t *from, v128_t color, uint32_t *cells, int count, int even_odd)
PROMISE(
	needs(object(r, sizeof(Run)) && count >= 1 && count <= 3 && PIXELS(to, count) && PIXELS(cells, count))
	needs(from == NULL || PIXELS(from, count))
	writes(*r, bytes(to, sizeof(uint32_t) * count), bytes(cells, sizeof(uint32_t) * count))
)
{
	uint32_t under[4] = { 0 }, sums[4] = { 0 }, top[4] = { 0 };
	const size_t size = sizeof(uint32_t) * (size_t) count;
	memcpy(under, to, size);
	memcpy(sums, cells, size);
	if (from)
		memcpy(top, from, size);
	paint_four(r, under, from ? top : NULL, color, sums, even_odd);
	memcpy(to, under, size);
	memset(cells, 0, size);
}

/* Go on to the next 16 pixels where the outline crosses the row. All before them are like the last one, which is empty or
 * has a single opaque color. Returns where that is, or less than 16 pixels before the end. */
static inline int
paint_same(const Run *r, uint32_t *to, const uint32_t *cells, int x, int count)
PROMISE(
	needs(object(r, sizeof(Run)) && x >= 0 && x <= count && count <= MOST_SIDE && PIXELS(to, count) && PIXELS(cells, count))
	writes(bytes(to, sizeof(uint32_t) * count))
	gives(returned >= x && returned <= count)
)
{
	for (; x + 16 <= count; x += 16)
	LOOP(writes(x, whole(to)) keeps(x >= entered(x) && x <= count) lessens(count - x))
	{
		const v128_t first = wasm_v128_or(wasm_v128_load(cells + x), wasm_v128_load(cells + x + 4));
		const v128_t second = wasm_v128_or(wasm_v128_load(cells + x + 8), wasm_v128_load(cells + x + 12));
		if (wasm_v128_any_true(wasm_v128_or(first, second)))
			break;
		if (!r->alpha)
			continue;
		wasm_v128_store(to + x, r->last);
		wasm_v128_store(to + x + 4, r->last);
		wasm_v128_store(to + x + 8, r->last);
		wasm_v128_store(to + x + 12, r->last);
	}
	return x;
}

enum { WIDE = 16 };              /* pixels: from here on, a row can have a long part without a change */

/* A solid color on a narrow row, one pixel after the other. Most rows of
 * letters and small shapes are short, and four at a time costs more there. */
static inline void
paint_row_solid(uint32_t *to, uint32_t color, uint32_t *cells, int count, int even_odd)
PROMISE(
	needs(count >= 0 && count <= MOST_SIDE && PIXELS(to, count) && PIXELS(cells, count))
	writes(bytes(to, sizeof(uint32_t) * count), bytes(cells, sizeof(uint32_t) * count))
)
{
	/* This can go around with thousands of outlines on top of each other. */
	uint32_t sum = 0, pixel = 0, alpha = 0;
	for (int x = 0; x < count; x++)
	LOOP(
		writes(x, sum, pixel, alpha, whole(to), whole(cells))
		keeps(x >= 0 && x <= count)
		lessens(count - x)
	)
	{
		const uint32_t cell = cells[x];
		if (cell) {
			cells[x] = 0;
			sum += cell;
			uint32_t covered = (int32_t) sum < 0 ? -sum : sum;
			if (even_odd) {
				covered &= 2 * FULL - 1;
				covered = covered < 2 * FULL - covered ? covered : 2 * FULL - covered;
			}
			covered = covered < FULL ? covered : FULL;
			const uint32_t steps = (covered + (1 << 13)) >> 14;
			const uint32_t part = (((steps << 8) - steps) + (1 << 2)) >> 3;
			pixel = fade(color, part);
			alpha = pixel >> 24;
		}
		if (!alpha)
			continue;
		if (alpha == 255)
			to[x] = pixel;
		else
			to[x] = over(to[x], pixel);
	}
}

/* Paint a row of pixels, and clear its cells. */
static inline __attribute__((always_inline)) void
paint_row(uint32_t *to, const uint32_t *from, uint32_t color, uint32_t *cells, int count, int even_odd)
PROMISE(
	needs(count >= 0 && count <= MOST_SIDE && PIXELS(to, count) && PIXELS(cells, count) && (from == NULL || PIXELS(from, count)))
	writes(bytes(to, sizeof(uint32_t) * count), bytes(cells, sizeof(uint32_t) * count))
)
{
	if (!from && count < WIDE) {
		paint_row_solid(to, color, cells, count, even_odd);
		return;
	}
	const v128_t four = wasm_i32x4_splat((int) color);
	Run r = { wasm_i32x4_const_splat(0), wasm_i32x4_const_splat(0), 0 };
	int x = 0;
	/* Letters are narrow, and have nothing to skip. */
	while (count >= WIDE && x + 16 <= count)
	LOOP(writes(x, r, whole(to), whole(cells)) keeps(x >= 0 && x <= count) lessens(count - x))
	{
		if (!r.alpha || (!from && r.alpha == 255))
			x = paint_same(&r, to, cells, x, count);
		for (const int end = x + 16; end <= count && x < end; x += 4)
		LOOP(writes(x, r, whole(to), whole(cells)) keeps(x >= entered(x) && x <= end && (end - x) % 4 == 0) lessens(end - x))
			paint_four(&r, to + x, from ? from + x : NULL, four, cells + x, even_odd);
	}
	for (; x + 4 <= count; x += 4)
	LOOP(writes(x, r, whole(to), whole(cells)) keeps(x >= 0 && x <= count) lessens(count - x))
		paint_four(&r, to + x, from ? from + x : NULL, four, cells + x, even_odd);
	if (x < count)
		paint_rest(&r, to + x, from ? from + x : NULL, four, cells + x, count - x, even_odd);
}

/* ---- Gradients ---- */

static inline double
linear_part(double v)
{
	return v <= 0.04045 ? v / 12.92 : pow((v + 0.055) / 1.055, 2.4);
}

static inline double
srgb_part(double v)
{
	return v <= 0.0031308 ? v * 12.92 : 1.055 * pow(v, 1 / 2.4) - 0.055;
}

/* A part that is shorter than SHORT_PART starts from its own origin: the numbers for a line from 0
 * would be too large for a float. Below NO_PART, that is even so for the slope. Then the first
 * color goes on up to the next part, and there is a sharp edge. */
#define SHORT_PART (1.0 / (1 << 14))
#define NO_PART 1e-36

static void
add_shade(Shade *s, double from, double to, const double a[4], const double b[4])
{
	s->start = (float) from;
	/* Only the rounded places count, so a color never goes beyond that of the next stop. */
	const double exact = to - from, rounded = (double) (float) to - s->start;
	const int is_short = exact < SHORT_PART;
	const double length = is_short ? rounded : exact;
	s->origin = is_short ? s->start : 0;
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, *s)
	{
		const double slope = length > NO_PART ? (b[i] - a[i]) / length : 0;
		s->slope[i] = (float) slope;
		s->base[i] = (float) (is_short ? a[i] : a[i] - slope * from);
	}
}

/* The color of a stop as four parts from 0 to 255, with straight alpha */
static void
parts_of_stop(double parts[4], const Stop *s, double opacity)
{
	for (int c = 0; c < 4; c++)
	COUNTS(c, 4, bytes(parts, 4 * sizeof(double)))
		parts[c] = s->color >> 8 * c & 255;
	parts[3] *= s->opacity * opacity;
}

enum { PIECES = MOST_SHADES - 1 };

/* A line in linear RGB is a curve in sRGB. It becomes many short lines. */
static void
add_curved_shades(Shade *shades, double from, double to, const double a[4], const double b[4])
PROMISE(
	needs(object(shades, sizeof(Shade) * PIECES) && object(a, 4 * sizeof(double)) && object(b, 4 * sizeof(double)))
	writes(bytes(shades, sizeof(Shade) * PIECES))
)
{
	double here[4], next[4];
	memcpy(here, a, sizeof(here));
	for (int p = 1; p <= PIECES; p++)
	LOOP(writes(p, whole(here), whole(next), whole(shades)) keeps(p >= 1 && p <= PIECES + 1) lessens(PIECES + 1 - p))
	{
		const double t = (double) p / PIECES;
		for (int c = 0; c < 3; c++)
		COUNTS(c, 3, whole(next))
		{
			const double first = linear_part(a[c] / 255), last = linear_part(b[c] / 255);
			next[c] = 255 * srgb_part(first + (last - first) * t);
		}
		next[3] = a[3] + (b[3] - a[3]) * t;
		add_shade(&shades[p - 1], from + (to - from) * (p - 1) / PIECES, from + (to - from) * p / PIECES, here, next);
		memcpy(here, next, sizeof(here));
	}
}

/* Add the part between two stops. Returns how many shades that takes. */
static int
add_shades(Shade *shades, const Stop *stops, int linear, double opacity)
PROMISE(
	needs(object(shades, sizeof(Shade) * PIECES) && object(stops, sizeof(Stop) * 2))
	writes(bytes(shades, sizeof(Shade) * PIECES))
	gives(returned >= 0 && returned <= PIECES)
)
{
	const double from = stops[0].offset, to = stops[1].offset;
	if (!(to > from))
		return 0;
	double a[4], b[4];
	parts_of_stop(a, &stops[0], opacity);
	parts_of_stop(b, &stops[1], opacity);
	/* In a very short part, floats have no places for so many lines. */
	if (linear && to - from >= SHORT_PART && (a[0] != b[0] || a[1] != b[1] || a[2] != b[2])) {
		add_curved_shades(shades, from, to, a, b);
		return PIECES;
	}
	add_shade(shades, from, to, a, b);
	return 1;
}

/* The gradient has a single color before its first stop and behind its last
 * one. */
static void
add_end(Shade *shade, double start, const Stop *s, double opacity)
{
	double parts[4];
	parts_of_stop(parts, s, opacity);
	add_shade(shade, 0, 0, parts, parts);
	shade->start = (float) start;
}

int
make_shades(Shade *shades, const Stop *stops, int count, int linear, double opacity)
{
	add_end(&shades[0], -HUGE_VAL, &stops[0], opacity);
	int used = 1;
	for (int i = 1; i < count; i++)
	LOOP(
		writes(i, used, whole(shades))
		keeps(i >= 1 && i <= count && used >= 1 && used <= PIECES * (i - 1) + 1)
		lessens(count - i)
	)
		used += add_shades(&shades[used], &stops[i - 1], linear, opacity);
	add_end(&shades[used], stops[count - 1].offset, &stops[count - 1], opacity);
	return used + 1;
}

/* The part of a gradient at a place. That is mostly part i or one close to it. */
static inline int
shade_at(const Ink *ink, double at, int i)
PROMISE(
	needs(object(ink, sizeof(Ink)) && SHADES(ink) && i >= 0 && i < ink->count)
	writes()
	gives(returned >= 0 && returned < ink->count)
)
{
	for (int tries = 0; tries < 8; tries++)
	LOOP(writes(tries, i) keeps(tries >= 0 && tries <= 8 && i >= 0 && i < ink->count) lessens(8 - tries))
	{
		if (i > 0 && at < ink->shades[i].start)
			i--;
		else if (i + 1 < ink->count && at >= ink->shades[i + 1].start)
			i++;
		else
			return i;
	}
	int low = 0, high = ink->count - 1;
	while (low < high)
	LOOP(writes(low, high) keeps(low >= 0 && low <= high && high < ink->count) lessens(high - low))
	{
		const int middle = (low + high + 1) / 2;
		if (at >= ink->shades[middle].start)
			low = middle;
		else
			high = middle - 1;
	}
	return low;
}

/* A color with parts from 0 to 255 and straight alpha, as a pixel */
static inline uint32_t
to_pixel(v128_t color)
{
	const float alpha = wasm_f32x4_extract_lane(color, 3);
	color = wasm_f32x4_mul(color, wasm_f32x4_splat(alpha * (1 / 255.f)));
	color = wasm_f32x4_replace_lane(color, 3, alpha);
	/* No part is larger than alpha, also after rounding. */
	color = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(color, wasm_f32x4_const_splat(0.5f)));
	color = wasm_i32x4_min(color, wasm_i32x4_splat(wasm_i32x4_extract_lane(color, 3)));
	color = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(color, color), color);
	return (uint32_t) wasm_i32x4_extract_lane(color, 0);
}

static inline v128_t
color_at(const Shade *s, double at)
{
	return wasm_f32x4_add(wasm_v128_load(s->base), wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat((float) (at - s->origin))));
}

/* Where a place beyond the gradient takes its color from. Sets whether the
 * gradient goes backwards there. */
static inline double
spread_at(double t, int spread, int *back)
{
	*back = 0;
	if (spread == SPREAD_PAD)
		return t;
	const double turns = floor(t);
	t -= turns;
	*back = spread == SPREAD_REFLECT && turns != 2 * floor(turns / 2);
	return *back ? 1 - t : t;
}

static void
linear_row(const Ink *ink, uint32_t *row, int count, double t, double step)
PROMISE(
	needs(object(ink, sizeof(Ink)) && SHADES(ink) && count >= 1 && count <= MOST_SIDE && PIXELS(row, count))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	int i = 0;
	for (int x = 0; x < count;)
	LOOP(
		writes(x, i, whole(row))
		keeps(x >= 0 && x <= count && i >= 0 && i < ink->count)
		lessens(count - x)
	)
	{
		int back;
		const double at = spread_at(t + step * x, ink->spread, &back), change = back ? -step : step;
		i = shade_at(ink, at, i);
		const Shade *s = &ink->shades[i];
		/* The pixels up to the end of this part, or of this repetition */
		double low = s->start, high = i + 1 < ink->count ? ink->shades[i + 1].start : HUGE_VAL;
		if (ink->spread != SPREAD_PAD) {
			low = fmax(low, 0);
			high = fmin(high, 1);
		}
		const int rest = count - x;
		int run = rest;
		if (change > 0)
			run = limited(ceil((high - at) / change), rest);
		else if (change < 0)
			run = limited(floor((at - low) / -change) + 1, rest);
		run = run > 0 ? run : 1;
		/* A single pixel needs no step, which could be too large. */
		const v128_t base = color_at(s, at), more = wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat(run > 1 ? (float) change : 0));
		if (!wasm_v128_any_true(wasm_f32x4_ne(more, wasm_f32x4_const_splat(0)))) {
			const uint32_t pixel = to_pixel(base);
			for (int k = 0; k < run; k++)
			COUNTS(k, run, whole(row))
				row[x + k] = pixel;
		} else {
			for (int k = 0; k < run; k++)
			COUNTS(k, run, whole(row))
				row[x + k] = to_pixel(wasm_f32x4_add(base, wasm_f32x4_mul(more, wasm_f32x4_splat((float) k))));
		}
		x += run;
	}
}

static void
radial_row(const Ink *ink, uint32_t *row, int count, Point p, double dx, double dy)
PROMISE(
	needs(object(ink, sizeof(Ink)) && SHADES(ink) && count >= 1 && count <= MOST_SIDE && PIXELS(row, count))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	/* A place is on the circle for t if |q - t d| = r + t dr, where q is its
	 * distance from the focus, and d and dr are the changes from the start
	 * circle to the end circle. That is a t^2 - 2 b t + c = 0. */
	const double r = ink->radius, dr = 1 - r;
	const Point d = { -ink->focus.x, -ink->focus.y };
	const double a = d.x * d.x + d.y * d.y - dr * dr;
	const int flat = fabs(a) < 1e-9;
	int i = 0;
	for (int x = 0; x < count; x++)
	LOOP(writes(x, i, whole(row)) keeps(x >= 0 && x <= count && i >= 0 && i < ink->count) lessens(count - x))
	{
		const Point q = { p.x + x * dx - ink->focus.x, p.y + x * dy - ink->focus.y };
		const double b = q.x * d.x + q.y * d.y + r * dr, c = q.x * q.x + q.y * q.y - r * r;
		double t, other;
		if (flat) {
			t = other = c / (2 * b);
		} else {
			const double root = sqrt(b * b - a * c);
			t = (a > 0 ? b + root : b - root) / a;
			other = (a > 0 ? b - root : b + root) / a;
		}
		if (!(r + t * dr >= 0))
			t = other;
		if (!(r + t * dr >= 0) || !(fabs(t) < 1e9)) {
			row[x] = 0;
			continue;
		}
		int back;
		const double at = spread_at(t, ink->spread, &back);
		i = shade_at(ink, at, i);
		row[x] = to_pixel(color_at(&ink->shades[i], at));
	}
}

/* ---- Pictures ---- */

/* A column or row of a picture. Beyond it, it repeats or goes on with its last
 * one. */
static inline int
place_inside(int i, int size, int repeats)
PROMISE(needs(size >= 1) writes() gives(returned >= 0 && returned < size))
{
	if (repeats) {
		i %= size;
		return i < 0 ? i + size : i;
	}
	return i < 0 ? 0 : i < size ? i : size - 1;
}

/* Where a row of a picture begins in its pixels */
static inline int
row_start(const Ink *ink, int row)
PROMISE(
	needs(object(ink, sizeof(Ink)) && ink->height >= 1 && ink->width >= 1 && ink->width <= ink->area)
	writes()
	gives(returned >= 0 && returned <= ink->area - ink->width)
)
{
	const uint32_t at = (uint32_t) place_inside(row, ink->height, ink->repeats) * (uint32_t) ink->width;
	/* It always fits. */
	return at <= (uint32_t) (ink->area - ink->width) ? (int) at : 0;
}

/* How much each of the four closest pixels counts, for a place this far behind
 * the second one */
static inline void
weigh(float t, int smooth, float w[4])
{
	if (smooth == SMOOTH_LINEAR) {
		w[0] = w[3] = 0;
		w[1] = 1 - t;
		w[2] = t;
		return;
	}
	const float u = 1 - t;
	w[0] = u * u * (7 / 18.f * u - 6 / 18.f);
	w[1] = 1 / 18.f + u * (9 / 18.f + u * (27 / 18.f - 21 / 18.f * u));
	w[2] = 1 / 18.f + t * (9 / 18.f + t * (27 / 18.f - 21 / 18.f * t));
	w[3] = t * t * (7 / 18.f * t - 6 / 18.f);
}

/* The four rows of a picture around a place: where they begin, and how much
 * they count */
typedef struct {
	int start[4];
	float share[4];
} Rows;

/* Whether a row with this last start is behind all of them */
#define ROWS(r, last) ((r).start[0] >= 0 && (r).start[0] <= (last) && (r).start[1] >= 0 && (r).start[1] <= (last) && \
	(r).start[2] >= 0 && (r).start[2] <= (last) && (r).start[3] >= 0 && (r).start[3] <= (last))

static Rows
rows_around(const Ink *ink, int smooth, double y)
PROMISE(
	needs(object(ink, sizeof(Ink)) && ink->height >= 1 && ink->width >= 1 && ink->width <= ink->area)
	writes()
	gives(ROWS(returned, ink->area - ink->width))
)
{
	const int top = whole_pixel(y);
	Rows r = { .start = { row_start(ink, top - 1), row_start(ink, top), row_start(ink, top + 1), row_start(ink, top + 2) } };
	weigh((float) (y - top), smooth, r.share);
	return r;
}

/* The color of a picture between its pixels */
static uint32_t
sample_picture(const Ink *ink, int smooth, const Rows *rows, double x)
PROMISE(
	needs(object(ink, sizeof(Ink)) && PICTURE(ink) && object(rows, sizeof(Rows)) && ROWS(*rows, ink->area - ink->width))
	writes()
)
{
	const int left = whole_pixel(x), width = ink->width, repeats = ink->repeats;
	float across[4];
	weigh((float) (x - left), smooth, across);
	const int columns[4] = { place_inside(left - 1, width, repeats), place_inside(left, width, repeats),
		place_inside(left + 1, width, repeats), place_inside(left + 2, width, repeats) };
	v128_t sum = wasm_f32x4_const_splat(0);
	for (int k = 0; k < 4; k++)
	COUNTS(k, 4, sum)
	{
		if (!rows->share[k])
			continue;
		const uint32_t *row = ink->pixels + rows->start[k];
		v128_t part = wasm_f32x4_const_splat(0);
		for (int i = 0; i < 4; i++)
		COUNTS(i, 4, part)
		{
			const v128_t pixel = wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(row + columns[i])));
			part = wasm_f32x4_add(part, wasm_f32x4_mul(wasm_f32x4_convert_i32x4(pixel), wasm_f32x4_splat(across[i])));
		}
		sum = wasm_f32x4_add(sum, wasm_f32x4_mul(part, wasm_f32x4_splat(rows->share[k])));
	}
	/* The sum can be too large or too small. */
	sum = wasm_f32x4_max(wasm_f32x4_const_splat(0), wasm_f32x4_min(sum, wasm_f32x4_const_splat(255)));
	sum = wasm_f32x4_min(sum, wasm_f32x4_splat(wasm_f32x4_extract_lane(sum, 3)));
	sum = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(sum, wasm_f32x4_const_splat(0.5f)));
	sum = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(sum, sum), sum);
	return (uint32_t) wasm_i32x4_extract_lane(sum, 0);
}

static int
is_shift(const Transform *m)
{
	return fabs(m->a - 1) < 1e-6 && fabs(m->d - 1) < 1e-6 && fabs(m->b) < 1e-6 && fabs(m->c) < 1e-6;
}

static void
picture_row(const Ink *ink, uint32_t *row, int count, Point p)
PROMISE(
	needs(object(ink, sizeof(Ink)) && PICTURE(ink) && count >= 1 && count <= MOST_SIDE && PIXELS(row, count))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	const Transform *m = &ink->place;
	const double x = floor(p.x), y = floor(p.y);
	const int shifted = is_shift(m) && fabs(p.x - x - 0.5) < 1e-3 && fabs(p.y - y - 0.5) < 1e-3;
	/* Most pictures aren't turned, so the row stays the same. */
	double last = p.y;
	if (shifted || ink->smooth == SMOOTH_NOT) {
		int start = row_start(ink, whole_pixel(last));
		for (int i = 0; i < count; i++)
		LOOP(
			writes(i, start, last, whole(row))
			keeps(i >= 0 && i <= count && start >= 0 && start <= ink->area - ink->width)
			lessens(count - i)
		)
		{
			const double down = p.y + i * m->b;
			if (down != last)
				start = row_start(ink, whole_pixel(last = down));
			row[i] = ink->pixels[start + place_inside(whole_pixel(p.x + i * m->a), ink->width, ink->repeats)];
		}
	} else {
		/* A shift by a part of a pixel only mixes neighbors. */
		const int smooth = is_shift(m) ? SMOOTH_LINEAR : ink->smooth;
		Rows rows = rows_around(ink, smooth, last - 0.5);
		for (int i = 0; i < count; i++)
		LOOP(
			writes(i, rows, last, whole(row))
			keeps(i >= 0 && i <= count && ROWS(rows, ink->area - ink->width))
			lessens(count - i)
		)
		{
			const double down = p.y + i * m->b;
			if (down != last)
				rows = rows_around(ink, smooth, (last = down) - 0.5);
			row[i] = sample_picture(ink, smooth, &rows, p.x + i * m->a - 0.5);
		}
	}
	const uint32_t alpha = (uint32_t) limited(ink->opacity * 255 + 0.5, 255);
	if (alpha < 255)
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(row))
			row[i] = fade(row[i], alpha);
}

/* The pixels of a row from a place in the picture on */
static void
ink_colors(const Ink *ink, uint32_t *row, int count, int x, int y)
PROMISE(
	needs(INK(ink) && ink->kind != INK_COLOR && count >= 1 && count <= MOST_SIDE && PIXELS(row, count))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	const Point p = apply(&ink->place, (Point) { x + 0.5, y + 0.5 });
	if (ink->kind == INK_LINEAR)
		linear_row(ink, row, count, p.x, ink->place.a);
	else if (ink->kind == INK_RADIAL)
		radial_row(ink, row, count, p, ink->place.a, ink->place.b);
	else
		picture_row(ink, row, count, p);
}

/* ---- Shapes ---- */

/* Whether so many cells are enough for a cover of this size */
#define FITS(width, height, cells) ((width) >= 1 && (width) <= MOST_SIDE && (height) >= 1 && (height) <= MOST_SIDE && \
	((height) - 1) * ((width) + 2) + (width) + 2 <= (cells))

/* How many rows of this width fit into the cells of a brush, but not more than
 * there are */
static int
rows_that_fit(int cells, int width, int rows)
PROMISE(
	needs(cells >= MOST_SIDE + 2 && cells <= MOST_CELLS && width >= 1 && width <= MOST_SIDE && rows >= 1)
	writes()
	gives(returned <= rows && FITS(width, returned, cells))
)
{
	const int fit = cells / (width + 2), most = fit < MOST_SIDE ? fit : MOST_SIDE;
	return rows < most ? rows : most;
}

/* Paint pixels of a canvas from this place on. */
static inline __attribute__((always_inline)) void
paint_at(Canvas *c, int x, int y, const uint32_t *colors, uint32_t color, uint32_t *cells, int count, int even_odd)
PROMISE(
	needs(CANVAS(c) && c->pixels && count >= 1 && count <= MOST_SIDE && count <= c->count)
	needs(PIXELS(cells, count) && (colors == NULL || PIXELS(colors, count)))
	writes(whole(c->pixels), bytes(cells, sizeof(uint32_t) * count))
)
{
	paint_row(row_at(c, x, y, count), colors, color, cells, count, even_odd);
}

/* Go on, or back, to the next cell that isn't zero. There can also be up to
 * three zeros left. */
static inline int
next_change(const uint32_t *cells, int from, int to)
PROMISE(
	needs(from >= 0 && from <= to && to <= MOST_SIDE && PIXELS(cells, to))
	writes()
	gives(returned >= from && returned <= to)
)
{
	while (from + 4 <= to && !wasm_v128_any_true(wasm_v128_load(cells + from)))
	COUNTS(from, to)
		from += 4;
	return from;
}

static inline int
last_change(const uint32_t *cells, int from, int to)
PROMISE(
	needs(from >= 0 && from <= to && to <= MOST_SIDE && PIXELS(cells, to))
	writes()
	gives(returned >= from && returned <= to)
)
{
	while (from + 4 <= to && !wasm_v128_any_true(wasm_v128_load(cells + to - 4)))
	LOOP(writes(to) keeps(to >= from && to <= entered(to)) lessens(to))
		to -= 4;
	return to;
}

/* A part of a canvas which begins at (left, top) */
#define PLACED(c, left, top, width) ((left) >= (c)->all.left && (left) < (c)->all.right && (width) <= (c)->all.right - (left) && \
	(top) >= -FARTHEST && (top) <= FARTHEST)

/* Paint one row of what is covered in a part of the canvas. `colors` has room
 * for a row. */
static void
paint_covered(Canvas *c, int left, int top, const Cover *cover, int row, const Ink *ink, uint32_t *colors, int even_odd)
PROMISE(
	needs(CANVAS(c) && c->pixels && DRAWING(cover) && INSIDE(cover) && PLACED(c, left, top, cover->width))
	needs(row >= 0 && row < cover->height && INK(ink) && PIXELS(colors, MOST_SIDE))
	writes(whole(cover->cells), whole(colors), whole(c->pixels))
)
{
	const int width = cover->width, y = top + row;
	uint32_t *cells = row_of(cover, row);
	int from = cover->drawn.left, to = cover->drawn.right;
	cells[width] = cells[width + 1] = 0;
	if (from >= to)
		return;
	if (ink->kind == INK_COLOR) {
		paint_at(c, left + from, y, NULL, ink->color, cells + from, to - from, even_odd);
		return;
	}
	from = next_change(cells, from, to);
	/* Outlines are complete, except for what is on the right of this part. */
	if (to < width)
		to = last_change(cells, from, to);
	if (from >= to)
		return;
	ink_colors(ink, colors + from, to - from, left + from, y);
	paint_at(c, left + from, y, colors + from, 0, cells + from, to - from, even_odd);
}

/* What a pixel of this ink costs */
static uint32_t
price_of(const Ink *ink)
{
	if (ink->kind == INK_PICTURE)
		return ink->smooth == SMOOTH_CUBIC ? PRICE_SMOOTH : PRICE_RADIAL;
	if (ink->kind == INK_COLOR)
		return PRICE_COLOR;
	/* If it repeats, each pixel can be in another part. */
	return (ink->kind == INK_LINEAR ? PRICE_LINEAR : PRICE_RADIAL) + (ink->spread != SPREAD_PAD ? PRICE_SPREAD : 0);
}

static uint64_t
pixels_of(const Drawn *d)
{
	return d->left < d->right && d->top < d->bottom ? (uint64_t) (d->right - d->left) * (uint64_t) (d->bottom - d->top) : 0;
}

/* Draw the outline of a shape, or the area of a line along it. */
static void
cover_shape(Cover *c, const Shape *s, int left, int top)
{
	Transform place = s->place;
	place.e -= left;
	place.f -= top;
	if (s->line)
		cover_stroke(c, s->outline, s->line, &place);
	else
		cover_outline(c, s->outline, &place);
}

/* Follow an outline once for all bands of an area, which has at most MOST_SIDE rows. Returns whether there is room for its lines. */
static int
keep_shape(Brush *b, const Shape *s, Area area, Work *work)
{
	b->kept.lost = 0;
	first_edges(&b->kept, 0);
	Cover cover = { .cells = b->cells, .width = area.right - area.left, .height = area.bottom - area.top, .crisp = s->crisp, .most = *work, .kept = &b->kept };
	cover_shape(&cover, s, area.left, area.top);
	spend(work, cover.spent);
	return !b->kept.lost;
}

/* Paint what is in a part with not more cells than the brush has. Its lines can be known already: `down` is how far it is
 * below their first row. */
static void
paint_band(Canvas *c, Brush *b, const Shape *s, const Ink *ink, int left, int top, int width, int height, Edges *kept, int down, Work *work)
PROMISE(
	needs(CANVAS(c) && c->pixels && BRUSH(b) && SHAPE(s) && INK(ink) && PLACED(c, left, top, width) && FITS(width, height, b->count))
	needs(object(work, sizeof(Work)) && (kept == NULL || (points(kept, &b->kept) && down >= 0 && down <= MOST_SIDE)))
	writes(whole(c->pixels), *work, BRUSH_CHANGES(b))
)
{
	Cover cover = { .cells = b->cells, .width = width, .height = height, .crisp = s->crisp, .most = *work };
	if (kept) {
		cover_begin(&cover);
		cover_kept(&cover, kept, down);
	} else {
		cover_shape(&cover, s, left, top);
	}
	spend(work, cover.spent + price_of(ink) * pixels_of(&cover.drawn));
	for (int row = cover.drawn.top; row < cover.drawn.bottom; row++)
	LOOP(
		writes(row, whole(b->cells), whole(b->row), whole(c->pixels))
		keeps(row >= 0)
		lessens(row < cover.drawn.bottom ? cover.drawn.bottom - row : 0)
	)
		paint_covered(c, left, top, &cover, row, ink, b->row, s->even_odd);
}

/* Paint what is in an area with at most MOST_SIDE columns. Proof: separate */
static void
paint_area(Canvas *c, Brush *b, const Shape *s, const Ink *ink, Area area, Work *work)
PROMISE(
	needs(CANVAS(c) && c->pixels && BRUSH(b) && SHAPE(s) && INK(ink) && object(work, sizeof(Work)))
	needs(PART_OF(area, c->all) && area.left < area.right && area.right - area.left <= MOST_SIDE && area.top < area.bottom)
	writes(whole(c->pixels), *work, BRUSH_CHANGES(b))
)
{
	const int width = area.right - area.left, height = area.bottom - area.top;
	const int several = rows_that_fit(b->count, width, height) < height && height <= MOST_SIDE;
	Edges *const kept = several && keep_shape(b, s, area, work) ? &b->kept : NULL;
	for (int top = area.top, rows; top < area.bottom && *work; top += rows)
	LOOP(
		writes(top, rows, whole(c->pixels), *work, BRUSH_CHANGES(b))
		keeps(top >= area.top && top <= area.bottom)
		lessens(area.bottom - top)
	)
	{
		rows = rows_that_fit(b->count, width, area.bottom - top);
		paint_band(c, b, s, ink, area.left, top, width, rows, kept, top - area.top, work);
	}
}

void
paint(Canvas *c, Brush *b, const Shape *s, const Ink *ink, Work *work)
{
	const Transform *m = &s->place;
	Box box = s->bounds ? move_box(m, s->bounds) : outline_bounds(s->outline, m);
	if (s->line && !is_empty(&box)) {
		const double reach = stroke_reach(s->line), x = reach * hypot(m->a, m->c), y = reach * hypot(m->b, m->d);
		box = (Box) { box.left - x, box.top - y, box.right + x, box.bottom + y };
	}
	const Area area = common_area(area_of(&box), c->open);
	if (no_area(area) || (ink->kind == INK_COLOR && !ink->color))
		return;
	/* The layers of filters can be wider than any picture. */
	for (int left = area.left; left < area.right; left += MOST_SIDE)
	LOOP(
		writes(left, whole(c->pixels), *work, BRUSH_CHANGES(b))
		keeps(left >= area.left && left < area.right + MOST_SIDE)
		lessens(area.right + MOST_SIDE - left)
	)
	{
		const int right = area.right - left < MOST_SIDE ? area.right : left + MOST_SIDE;
		paint_area(c, b, s, ink, (Area) { left, area.top, right, area.bottom }, work);
	}
}

/* ---- Layers ---- */

static inline float
least(float a, float b)
{
	return a < b ? a : b;
}

static inline float
most(float a, float b)
{
	return a > b ? a : b;
}

static inline float
hard_light(float under, float top)
{
	return top <= 0.5f ? under * 2 * top : under + (2 * top - 1) - under * (2 * top - 1);
}

/* How a color looks on top of another one. Both have parts from 0 to 1. */
static float
blend_part(int mode, float under, float top)
{
	switch (mode) {
	case BLEND_MULTIPLY:
		return under * top;
	case BLEND_SCREEN:
		return under + top - under * top;
	case BLEND_OVERLAY:
		return hard_light(top, under);
	case BLEND_DARKEN:
		return least(under, top);
	case BLEND_LIGHTEN:
		return most(under, top);
	case BLEND_DODGE:
		return under == 0 ? 0 : top >= 1 ? 1 : least(1, under / (1 - top));
	case BLEND_BURN:
		return under >= 1 ? 1 : top <= 0 ? 0 : 1 - least(1, (1 - under) / top);
	case BLEND_HARD_LIGHT:
		return hard_light(under, top);
	case BLEND_SOFT_LIGHT: {
		if (top <= 0.5f)
			return under - (1 - 2 * top) * under * (1 - under);
		const float curve = under <= 0.25f ? ((16 * under - 12) * under + 4) * under : sqrtf(under);
		return under + (2 * top - 1) * (curve - under);
	}
	case BLEND_DIFFERENCE:
		return fabsf(under - top);
	case BLEND_EXCLUSION:
		return under + top - 2 * under * top;
	default:
		return top;
	}
}

static inline float
brightness(const float c[3])
{
	return 0.11f * c[0] + 0.59f * c[1] + 0.3f * c[2];
}

static inline float
colorfulness(const float c[3])
{
	return most(most(c[0], c[1]), c[2]) - least(least(c[0], c[1]), c[2]);
}

/* A color with the brightness of another one */
static void
set_brightness(const float c[3], float wanted, float to[3])
{
	const float more = wanted - brightness(c);
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, bytes(to, 3 * sizeof(float)))
		to[i] = c[i] + more;
	const float low = least(least(to[0], to[1]), to[2]), high = most(most(to[0], to[1]), to[2]);
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, bytes(to, 3 * sizeof(float)))
	{
		if (low < 0)
			to[i] = wanted + (to[i] - wanted) * wanted / (wanted - low);
		if (high > 1)
			to[i] = wanted + (to[i] - wanted) * (1 - wanted) / (high - wanted);
	}
}

static void
set_colorfulness(const float c[3], float wanted, float to[3])
{
	const float low = least(least(c[0], c[1]), c[2]), all = colorfulness(c);
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, bytes(to, 3 * sizeof(float)))
		to[i] = all > 0 ? (c[i] - low) * wanted / all : 0;
}

static void
blend_color(int mode, const float under[3], const float top[3], float to[3])
{
	float mixed[3];
	switch (mode) {
	case BLEND_HUE:
		set_colorfulness(top, colorfulness(under), mixed);
		set_brightness(mixed, brightness(under), to);
		break;
	case BLEND_SATURATION:
		set_colorfulness(under, colorfulness(top), mixed);
		set_brightness(mixed, brightness(under), to);
		break;
	case BLEND_COLOR:
		set_brightness(top, brightness(under), to);
		break;
	case BLEND_LUMINOSITY:
		set_brightness(under, brightness(top), to);
		break;
	default:
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, bytes(to, 3 * sizeof(float)))
			to[i] = blend_part(mode, under[i], top[i]);
	}
}

#ifdef CBMC
#include "../proofs/memory/svg-layers.h"
#endif

/* Proof: separate; no-tables */
static uint32_t
blend(uint32_t under, uint32_t top, int mode)
PROMISE(writes() gives(LAYER_OVER(under, top, LAYER_A(under), LAYER_A(top), mode, returned)))
{
	const uint32_t a = under >> 24, b = top >> 24;
	if (!a || !b)
		return a ? under : top;
	uint32_t sum = 0;
	if (mode == BLEND_PLUS) {
		for (int i = 0; i < 4; i++)
		LOOP(
			writes(i, sum)
			keeps(i >= 0 && i <= 4)
			keeps(LAYER_AT(sum) == (LAYER_K < (unsigned) i ? LAYER_PLUS(under, top, LAYER_K) : 0))
			lessens(4 - i)
		)
		{
			const uint32_t part = (under >> 8 * i & 255) + (top >> 8 * i & 255);
			sum |= (part < 255 ? part : 255) << 8 * i;
		}
		return sum;
	}
	float below[3], above[3], both[3];
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, whole(below), whole(above))
	{
		below[i] = least((float) (under >> 8 * i & 255) / (float) a, 1);
		above[i] = least((float) (top >> 8 * i & 255) / (float) b, 1);
	}
	blend_color(mode, below, above, both);
	const uint32_t alpha = a + b - part_of(a, b);
	const float share = (float) a * (float) b * (1 / 255.f);
	for (int i = 0; i < 3; i++)
	LOOP(
		writes(i, sum)
		keeps(i >= 0 && i <= 3)
		keeps(LAYER_A(sum) == 0 && (LAYER_K < (unsigned) i ? LAYER_AT(sum) <= alpha : !LAYER_AT(sum)))
		lessens(3 - i)
	)
	{
		const float rest = below[i] * ((float) a - share) + above[i] * ((float) b - share);
		const uint32_t part = (uint32_t) limited(rest + both[i] * share + 0.5f, 255);
		sum |= (part < alpha ? part : alpha) << 8 * i;
	}
	return sum | alpha << 24;
}

/* Proof: separate; no-tables */
static void
blend_run(uint32_t *to, const uint32_t *from, int count, uint32_t alpha, int mode)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(to, count) && PIXELS(from, count))
	writes(bytes(to, sizeof(uint32_t) * count))
	gives(whichever(layer_place, count, alpha > 255 || LAYER_ON_TOP(before(to[layer_place]), mode)))
)
{
	for (int x = 0; x < count; x++)
	LOOP(
		writes(x, whole(to))
		keeps(x >= 0 && x <= count)
		keeps(whichever(layer_place, count, layer_place < x ?
			(alpha > 255 || LAYER_ON_TOP(entered(to[layer_place]), mode)) : to[layer_place] == entered(to[layer_place])))
		lessens(count - x)
	)
		to[x] = blend(to[x], fade(from[x], alpha), mode);
}

void
add_canvas(Canvas *c, const Canvas *top, uint32_t alpha, int mode)
{
	const Area a = common_area(c->open, top->all);
	if (no_area(a))
		return;
	const int width = a.right - a.left;
	for (int y = a.top; y < a.bottom; y++)
	LOOP(writes(y, whole(c->pixels)) keeps(y >= a.top && y <= a.bottom) lessens(a.bottom - y))
	{
		uint32_t *to = row_at(c, a.left, y, width);
		const uint32_t *from = row_at(top, a.left, y, width);
		if (mode == BLEND_NORMAL)
			add_over(to, from, width, alpha);
		else
			blend_run(to, from, width, alpha, mode);
	}
}

/* Multiply pixels by the alpha of others. */
static void
clip_run(uint32_t *to, const uint32_t *shape, int count)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(to, count) && PIXELS(shape, count))
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	int x = 0;
	for (; x + 4 <= count; x += 4)
	LOOP(writes(x, whole(to)) keeps(x >= 0 && x <= count) lessens(count - x))
	{
		const v128_t alpha = wasm_v128_load(shape + x);
		wasm_v128_store(to + x, fade_four(wasm_v128_load(to + x),
			wasm_i8x16_shuffle(alpha, alpha, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15)));
	}
	for (; x < count; x++)
	COUNTS(x, count, whole(to))
		to[x] = fade(to[x], shape[x] >> 24);
}

void
clip_canvas(Canvas *c, const Canvas *shape)
{
	const Area all = c->all, a = common_area(all, shape->all);
	if (no_area(all))
		return;
	const int width = all.right - all.left;
	for (int y = all.top; y < all.bottom; y++)
	LOOP(writes(y, whole(c->pixels)) keeps(y >= all.top && y <= all.bottom) lessens(all.bottom - y))
	{
		uint32_t *row = row_at(c, all.left, y, width);
		if (no_area(a) || y < a.top || y >= a.bottom) {
			memset(row, 0, sizeof(uint32_t) * (size_t) width);
			continue;
		}
		const int before = a.left - all.left, last = a.right - all.left;
		memset(row, 0, sizeof(uint32_t) * (size_t) before);
		memset(row + last, 0, sizeof(uint32_t) * (size_t) (width - last));
		clip_run(row + before, row_at(shape, a.left, y, last - before), last - before);
	}
}

#ifdef CBMC
/* The two fades get complementary weights. The channel bounds keep
 * every byte of their sum below 256, including those to the right
 * of the channel selected for the comparison. */
#define LAYER_BOUNDS(v, limit) (LAYER_C(v, 0) <= (limit) && LAYER_C(v, 1) <= (limit) && \
	LAYER_C(v, 2) <= (limit) && LAYER_C(v, 3) <= (limit))
#ifdef LAYER_COMPONENT
#define LAYER_CHOICE needs(LAYER_K == LAYER_COMPONENT)
#else
#define LAYER_CHOICE
#endif

/* Proof: separate; no-tables; cases LAYER_COMPONENT:4 */
static uint32_t
layer_fade(uint32_t pixel, uint32_t alpha)
PROMISE(
	needs(alpha <= 255)
	LAYER_CHOICE
	writes()
	gives(LAYER_BOUNDS(returned, alpha))
	gives(LAYER_AT(returned) == LAYER_FADE(LAYER_AT(pixel), alpha))
)
{
	return fade(pixel, alpha);
}
#define fade(pixel, alpha) layer_fade(pixel, alpha)
#endif

/* Proof: separate; no-tables */
static void
replace_run(uint32_t *to, const uint32_t *from, const uint32_t *shape, int count)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(to, count) && PIXELS(from, count) && PIXELS(shape, count))
	writes(bytes(to, sizeof(uint32_t) * count))
	gives(whichever(layer_place, count, LAYER_PART(before(to[layer_place]))))
)
{
	for (int x = 0; x < count; x++)
	LOOP(
		writes(x, whole(to))
		keeps(x >= 0 && x <= count)
		keeps(whichever(layer_place, count, layer_place < x ?
			(LAYER_PART(entered(to[layer_place]))) : to[layer_place] == entered(to[layer_place])))
		lessens(count - x)
	)
	{
		const uint32_t part = shape[x] >> 24;
		to[x] = fade(to[x], 255 - part) + fade(from[x], part);
	}
}

#ifdef CBMC
#undef fade
#endif

void
replace_canvas(Canvas *c, const Canvas *other, const Canvas *shape)
{
	const Area a = common_area(common_area(c->open, other->all), shape->all);
	if (no_area(a))
		return;
	const int width = a.right - a.left;
	for (int y = a.top; y < a.bottom; y++)
	LOOP(writes(y, whole(c->pixels)) keeps(y >= a.top && y <= a.bottom) lessens(a.bottom - y))
		replace_run(row_at(c, a.left, y, width), row_at(other, a.left, y, width), row_at(shape, a.left, y, width), width);
}

/* ---- Colors ---- */

Curve to_linear, to_srgb;

static float
curve_at(const Curve *c, float v)
{
	const float place = v * CURVE_STEPS;
	const int step = limited(place, CURVE_STEPS);
	return c->curve[step] + (c->curve[step + 1] - c->curve[step]) * (place - (float) step);
}

static void
make_curves(void)
PROMISE(writes(CURVES))
{
	if (to_linear.bytes[255])
		return;
	for (int i = 0; i < CURVE_STEPS + 2; i++)
	COUNTS(i, CURVE_STEPS + 2, CURVES)
	{
		to_linear.curve[i] = (float) linear_part((double) i / CURVE_STEPS);
		to_srgb.curve[i] = (float) srgb_part((double) i / CURVE_STEPS);
	}
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, CURVES)
	{
		to_linear.bytes[i] = (uint8_t) limited(linear_part(i / 255.) * 255 + 0.5, 255);
		to_srgb.bytes[i] = (uint8_t) limited(srgb_part(i / 255.) * 255 + 0.5, 255);
	}
}

static void
convert_colors(uint32_t *pixels, size_t count, const Curve *c)
PROMISE(
	needs(count <= MOST_AREA && PIXELS(pixels, count) && object(c, sizeof(Curve)))
	writes(bytes(pixels, sizeof(uint32_t) * count))
)
{
	uint32_t last = 0, result = 0;
	for (size_t i = 0; i < count; i++)
	COUNTS(i, count, last, result, whole(pixels))
	{
		const uint32_t p = pixels[i], alpha = p >> 24;
		if (p != last) {
			last = p;
			if (alpha == 255) {
				result = c->bytes[p & 255] | (uint32_t) c->bytes[p >> 8 & 255] << 8 | (uint32_t) c->bytes[p >> 16 & 255] << 16 | 255u << 24;
			} else if (p & 0xffffff) {
				const float a = (float) alpha;
				result = p & 255u << 24;
				for (int k = 0; k < 3; k++)
				COUNTS(k, 3, result)
					result |= (uint32_t) limited(curve_at(c, (float) (p >> 8 * k & 255) / a) * a + 0.5f, (int) alpha) << 8 * k;
			} else {
				result = p;
			}
		}
		pixels[i] = result;
	}
}

void
make_linear(uint32_t *pixels, size_t count)
{
	make_curves();
	convert_colors(pixels, count, &to_linear);
}

void
make_srgb(uint32_t *pixels, size_t count)
{
	make_curves();
	convert_colors(pixels, count, &to_srgb);
}

void
make_mask(Canvas *c, int linear)
{
	const size_t count = (size_t) c->count;
	if (!count)
		return;
	if (linear)
		make_linear(c->pixels, count);
	for (size_t i = 0; i < count; i++)
	COUNTS(i, count, whole(c->pixels))
	{
		const uint32_t p = c->pixels[i];
		c->pixels[i] = ((p & 255) * 19 + (p >> 8 & 255) * 183 + (p >> 16 & 255) * 54 + 128) / 256 << 24;
	}
}

/* A pixel divided by its alpha, which stays the same */
static inline uint32_t
divide(uint32_t pixel, uint32_t alpha)
{
	v128_t color = wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(wasm_i32x4_splat((int) pixel)));
	color = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(color), wasm_f32x4_splat(255.f / (float) alpha));
	color = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(color, wasm_f32x4_const_splat(0.5f)));
	color = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(color, color), color);
	return ((uint32_t) wasm_i32x4_extract_lane(color, 0) & 0xffffff) | alpha << 24;
}

/* For each of four pixels: 0 if it is opaque or empty, or any other number up to 254 */
static inline v128_t
translucent(const uint32_t *pixels)
{
	const v128_t next = wasm_i32x4_add(wasm_v128_load(pixels), wasm_i32x4_const_splat(1 << 24));
	return wasm_u32x4_shr(wasm_v128_and(next, wasm_i32x4_const_splat((int) (254u << 24))), 24);
}

void
make_straight(uint32_t *pixels, size_t count)
{
	size_t i = 0;
	for (; i + 16 <= count; i += 16)
	LOOP(writes(i, whole(pixels)) keeps(i <= count) lessens(count - i))
	{
		/* Most pixels are opaque or empty. */
		const v128_t a = translucent(pixels + i), b = translucent(pixels + i + 4), c = translucent(pixels + i + 8), d = translucent(pixels + i + 12);
		if (!wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d))))
			continue;
		/* These numbers are from 0 to 254, and the lowest bit is 0. */
		const v128_t all = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d));
		for (uint32_t left = (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_ne(all, wasm_i32x4_const_splat(0))); left; left &= left - 1)
		LOOP(writes(left, whole(pixels)) keeps(left >> 16 == 0) lessens(left))
		{
			uint32_t *const p = pixels + i + __builtin_ctz(left);
			*p = divide(*p, *p >> 24);
		}
	}
	for (; i < count; i++)
	LOOP(writes(i, whole(pixels)) keeps(i <= count) lessens(count - i))
	{
		const uint32_t alpha = pixels[i] >> 24;
		if (alpha && alpha < 255)
			pixels[i] = divide(pixels[i], alpha);
	}
}

void
make_multiplied(uint32_t *pixels, size_t count)
{
	const v128_t opaque = wasm_i32x4_const_splat((int) 0xff000000);
	size_t i = 0;
	for (; i + 4 <= count; i += 4)
	LOOP(writes(i, whole(pixels)) keeps(i <= count) lessens(count - i))
	{
		const v128_t p = wasm_v128_load(pixels + i);
		const v128_t alpha = wasm_i8x16_shuffle(p, p, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
		wasm_v128_store(pixels + i, fade_four(wasm_v128_or(p, opaque), alpha));
	}
	for (; i < count; i++)
	COUNTS(i, count, whole(pixels))
		pixels[i] = fade(pixels[i] | 255u << 24, pixels[i] >> 24);
}

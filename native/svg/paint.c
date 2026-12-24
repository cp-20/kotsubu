#include "paint.h"
#include <math.h>
#include <stdlib.h>
#include <wasm_simd128.h>

/* ---- Canvases ---- */

static int
whole_pixel(double v)
{
	return v > -FAR ? v < FAR ? (int) floor(v) : FAR : -FAR;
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
	if (no_area(all))
		all = (Area) { 0, 0, 0, 0 };
	const uint64_t size = (uint64_t) (all.right - all.left) * (uint64_t) (all.bottom - all.top);
	*c = (Canvas) { .all = all, .open = all };
	if (size <= MOST_LAYER)
		c->pixels = calloc(size ? size : 1, sizeof(uint32_t));
	return c->pixels != NULL;
}

void
close_canvas(Canvas *c)
{
	free(c->pixels);
	c->pixels = NULL;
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
add_run(uint32_t *to, const uint32_t *from, int count, uint32_t alpha)
{
	const v128_t same = wasm_i8x16_splat((int8_t) alpha);
	int x = 0;
	for (; x + 4 <= count; x += 4) {
		v128_t pixels = wasm_v128_load(from + x);
		if (alpha != 255)
			pixels = fade_four(pixels, same);
		wasm_v128_store(to + x, over_four(wasm_v128_load(to + x), pixels));
	}
	for (; x < count; x++)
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

static inline void
paint_row(uint32_t *to, const uint32_t *from, uint32_t color, uint32_t *cells, int count, int even_odd)
{
	const v128_t four = wasm_i32x4_splat((int) color);
	Run r = { wasm_i32x4_const_splat(0), wasm_i32x4_const_splat(0), 0 };
	int x = 0;
	for (; x + 4 <= count; x += 4)
		paint_four(&r, to + x, from ? from + x : NULL, four, cells + x, even_odd);
	if (x < count) {
		uint32_t rest[3][4] = { 0 };
		const size_t size = sizeof(uint32_t) * (size_t) (count - x);
		memcpy(rest[0], to + x, size);
		memcpy(rest[1], cells + x, size);
		if (from)
			memcpy(rest[2], from + x, size);
		paint_four(&r, rest[0], from ? rest[2] : NULL, four, rest[1], even_odd);
		memcpy(to + x, rest[0], size);
		memset(cells + x, 0, size);
	}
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

static void
add_shade(Shade *s, double from, double to, const double a[4], const double b[4])
{
	s->start = (float) from;
	for (int i = 0; i < 4; i++) {
		const double slope = to > from ? (b[i] - a[i]) / (to - from) : 0;
		s->slope[i] = (float) slope;
		s->base[i] = (float) (a[i] - slope * from);
	}
}

int
make_shades(Shade *shades, const Stop *stops, int count, int linear, double opacity)
{
	double colors[2][4];
	int used = 0;
	for (int i = 0; i <= count; i++) {
		/* The colors at both ends of this part. The gradient is constant before
		 * the first stop and behind the last one. */
		for (int k = 0; k < 2; k++) {
			const int which = i - 1 + k;
			const Stop *s = &stops[which < 0 ? 0 : which < count ? which : count - 1];
			for (int c = 0; c < 4; c++)
				colors[k][c] = s->color >> 8 * c & 255;
			colors[k][3] *= s->opacity * opacity;
		}
		const double from = i ? stops[i - 1].offset : -HUGE_VAL, to = i < count ? stops[i].offset : HUGE_VAL;
		if (!i || i == count) {
			add_shade(&shades[used++], 0, 0, colors[1 - !!i], colors[1 - !!i]);
			shades[used - 1].start = (float) from;
			continue;
		}
		if (!(to > from))
			continue;
		int same = 1;
		for (int c = 0; c < 3; c++)
			same &= colors[0][c] == colors[1][c];
		if (!linear || same) {
			add_shade(&shades[used++], from, to, colors[0], colors[1]);
			continue;
		}
		/* A curve in sRGB, as many short lines */
		const int pieces = MOST_SHADES - 1;
		double here[4], next[4];
		memcpy(here, colors[0], sizeof(here));
		for (int p = 1; p <= pieces; p++) {
			const double t = (double) p / pieces;
			for (int c = 0; c < 3; c++) {
				const double a = linear_part(colors[0][c] / 255), b = linear_part(colors[1][c] / 255);
				next[c] = 255 * srgb_part(a + (b - a) * t);
			}
			next[3] = colors[0][3] + (colors[1][3] - colors[0][3]) * t;
			add_shade(&shades[used++], from + (to - from) * (p - 1) / pieces, from + (to - from) * p / pieces, here, next);
			memcpy(here, next, sizeof(here));
		}
	}
	return used;
}

/* The part of a gradient at a place, beginning the search at another part */
static inline int
shade_at(const Ink *ink, double at, int i)
{
	while (i > 0 && at < ink->shades[i].start)
		i--;
	while (i + 1 < ink->count && at >= ink->shades[i + 1].start)
		i++;
	return i;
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
color_at(const Shade *s, float at)
{
	return wasm_f32x4_add(wasm_v128_load(s->base), wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat(at)));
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
{
	int i = 0;
	for (int x = 0; x < count;) {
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
		const v128_t base = color_at(s, (float) at), more = wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat((float) change));
		if (!wasm_v128_any_true(wasm_f32x4_ne(more, wasm_f32x4_const_splat(0)))) {
			const uint32_t pixel = to_pixel(base);
			for (int k = 0; k < run; k++)
				row[x + k] = pixel;
		} else {
			for (int k = 0; k < run; k++)
				row[x + k] = to_pixel(wasm_f32x4_add(base, wasm_f32x4_mul(more, wasm_f32x4_splat((float) k))));
		}
		x += run;
	}
}

static void
radial_row(const Ink *ink, uint32_t *row, int count, Point p, double dx, double dy)
{
	/* A place is on the circle for t if |q - t d| = r + t dr, where q is its
	 * distance from the focus, and d and dr are the changes from the start
	 * circle to the end circle. That is a t^2 - 2 b t + c = 0. */
	const double r = ink->radius, dr = 1 - r;
	const Point d = { -ink->focus.x, -ink->focus.y };
	const double a = d.x * d.x + d.y * d.y - dr * dr;
	const int flat = fabs(a) < 1e-9;
	int i = 0;
	for (int x = 0; x < count; x++) {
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
		row[x] = to_pixel(color_at(&ink->shades[i], (float) at));
	}
}

/* ---- Pictures ---- */

/* A column or row of a picture. Beyond it, it repeats or goes on with its last
 * one. */
static inline int
inside(int i, int size, int repeats)
{
	if (repeats) {
		i %= size;
		return i < 0 ? i + size : i;
	}
	return i < 0 ? 0 : i < size ? i : size - 1;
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

static uint32_t
sample(const Ink *ink, int smooth, double x, double y)
{
	const int left = whole_pixel(x), top = whole_pixel(y);
	float across[4], down[4];
	weigh((float) (x - left), smooth, across);
	weigh((float) (y - top), smooth, down);
	int columns[4];
	for (int i = 0; i < 4; i++)
		columns[i] = inside(left + i - 1, ink->width, ink->repeats);
	v128_t sum = wasm_f32x4_const_splat(0);
	for (int k = 0; k < 4; k++) {
		if (!down[k])
			continue;
		const uint32_t *row = ink->pixels + inside(top + k - 1, ink->height, ink->repeats) * ink->width;
		v128_t part = wasm_f32x4_const_splat(0);
		for (int i = 0; i < 4; i++) {
			const v128_t pixel = wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(row + columns[i])));
			part = wasm_f32x4_add(part, wasm_f32x4_mul(wasm_f32x4_convert_i32x4(pixel), wasm_f32x4_splat(across[i])));
		}
		sum = wasm_f32x4_add(sum, wasm_f32x4_mul(part, wasm_f32x4_splat(down[k])));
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
{
	const Transform *m = &ink->place;
	const double x = floor(p.x), y = floor(p.y);
	const int shifted = is_shift(m) && fabs(p.x - x - 0.5) < 1e-3 && fabs(p.y - y - 0.5) < 1e-3;
	if (shifted || ink->smooth == SMOOTH_NOT) {
		for (int i = 0; i < count; i++) {
			const int column = inside(whole_pixel(p.x + i * m->a), ink->width, ink->repeats);
			row[i] = ink->pixels[inside(whole_pixel(p.y + i * m->b), ink->height, ink->repeats) * ink->width + column];
		}
	} else {
		/* A shift by a part of a pixel only mixes neighbors. */
		const int smooth = is_shift(m) ? SMOOTH_LINEAR : ink->smooth;
		for (int i = 0; i < count; i++)
			row[i] = sample(ink, smooth, p.x + i * m->a - 0.5, p.y + i * m->b - 0.5);
	}
	const uint32_t alpha = (uint32_t) limited(ink->opacity * 255 + 0.5, 255);
	if (alpha < 255)
		for (int i = 0; i < count; i++)
			row[i] = fade(row[i], alpha);
}

/* The pixels of a row from a place in the picture on */
static void
ink_row(const Ink *ink, uint32_t *row, int count, int x, int y)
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

/* Paint what is in this area. It has at most MOST_SIDE columns. */
static void
paint_area(Canvas *c, Brush *b, const Shape *s, const Ink *ink, Area area)
{
	const int width = area.right - area.left, most = b->count / (width + 2);
	for (int top = area.top, height; top < area.bottom; top += height) {
		height = area.bottom - top < most ? area.bottom - top : most;
		Cover cover = { .cells = b->cells, .width = width, .height = height, .crisp = s->crisp };
		Transform place = s->place;
		place.e -= area.left;
		place.f -= top;
		if (s->line)
			cover_stroke(&cover, s->outline, s->line, &place);
		else
			cover_outline(&cover, s->outline, &place);
		for (int y = cover.top; y < cover.bottom; y++) {
			uint32_t *cells = b->cells + y * (width + 2);
			int from = cover.left, to = cover.right;
			cells[width] = cells[width + 1] = 0;
			if (ink->kind == INK_COLOR) {
				paint_row(pixel_at(c, area.left + from, top + y), NULL, ink->color, cells + from, to - from, s->even_odd);
				continue;
			}
			while (from + 4 <= to && !wasm_v128_any_true(wasm_v128_load(cells + from)))
				from += 4;
			/* Outlines are complete, except for what is on the right of the area. */
			while (to < width && from + 4 <= to && !wasm_v128_any_true(wasm_v128_load(cells + to - 4)))
				to -= 4;
			if (from >= to)
				continue;
			ink_row(ink, b->row + from, to - from, area.left + from, top + y);
			paint_row(pixel_at(c, area.left + from, top + y), b->row + from, 0, cells + from, to - from, s->even_odd);
		}
	}
}

void
paint(Canvas *c, Brush *b, const Shape *s, const Ink *ink)
{
	const Transform *m = &s->place;
	Box box = outline_bounds(s->outline, m);
	if (s->line && !is_empty(&box)) {
		const double reach = stroke_reach(s->line), x = reach * hypot(m->a, m->c), y = reach * hypot(m->b, m->d);
		box = (Box) { box.left - x, box.top - y, box.right + x, box.bottom + y };
	}
	const Area area = common_area(area_of(&box), c->open);
	if (no_area(area) || (ink->kind == INK_COLOR && !ink->color))
		return;
	/* The layers of filters can be wider than any picture. */
	for (int left = area.left; left < area.right; left += MOST_SIDE) {
		const int right = area.right - left < MOST_SIDE ? area.right : left + MOST_SIDE;
		paint_area(c, b, s, ink, (Area) { left, area.top, right, area.bottom });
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
		return blend_part(BLEND_HARD_LIGHT, top, under);
	case BLEND_DARKEN:
		return least(under, top);
	case BLEND_LIGHTEN:
		return most(under, top);
	case BLEND_DODGE:
		return under == 0 ? 0 : top >= 1 ? 1 : least(1, under / (1 - top));
	case BLEND_BURN:
		return under >= 1 ? 1 : top <= 0 ? 0 : 1 - least(1, (1 - under) / top);
	case BLEND_HARD_LIGHT:
		return top <= 0.5f ? under * 2 * top : under + (2 * top - 1) - under * (2 * top - 1);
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
		to[i] = c[i] + more;
	const float low = least(least(to[0], to[1]), to[2]), high = most(most(to[0], to[1]), to[2]);
	for (int i = 0; i < 3; i++) {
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
			to[i] = blend_part(mode, under[i], top[i]);
	}
}

static uint32_t
blend(uint32_t under, uint32_t top, int mode)
{
	const uint32_t a = under >> 24, b = top >> 24;
	if (!a || !b)
		return a ? under : top;
	uint32_t sum = 0;
	if (mode == BLEND_PLUS) {
		for (int i = 0; i < 4; i++) {
			const uint32_t part = (under >> 8 * i & 255) + (top >> 8 * i & 255);
			sum |= (part < 255 ? part : 255) << 8 * i;
		}
		return sum;
	}
	float below[3], above[3], both[3];
	for (int i = 0; i < 3; i++) {
		below[i] = least((float) (under >> 8 * i & 255) / (float) a, 1);
		above[i] = least((float) (top >> 8 * i & 255) / (float) b, 1);
	}
	blend_color(mode, below, above, both);
	const uint32_t alpha = a + b - part_of(a, b);
	const float share = (float) a * (float) b * (1 / 255.f);
	for (int i = 0; i < 3; i++) {
		const float rest = below[i] * ((float) a - share) + above[i] * ((float) b - share);
		const uint32_t part = (uint32_t) limited(rest + both[i] * share + 0.5f, 255);
		sum |= (part < alpha ? part : alpha) << 8 * i;
	}
	return sum | alpha << 24;
}

void
add_canvas(Canvas *c, const Canvas *top, uint32_t alpha, int mode)
{
	const Area a = common_area(c->open, top->all);
	for (int y = a.top; y < a.bottom && a.left < a.right; y++) {
		uint32_t *to = pixel_at(c, a.left, y);
		const uint32_t *from = pixel_at(top, a.left, y);
		if (mode == BLEND_NORMAL)
			add_run(to, from, a.right - a.left, alpha);
		else
			for (int x = 0; x < a.right - a.left; x++)
				to[x] = blend(to[x], fade(from[x], alpha), mode);
	}
}

void
clip_canvas(Canvas *c, const Canvas *shape)
{
	const Area a = common_area(c->all, shape->all);
	const int width = c->all.right - c->all.left;
	for (int y = c->all.top; y < c->all.bottom; y++) {
		uint32_t *row = pixel_at(c, c->all.left, y);
		if (no_area(a) || y < a.top || y >= a.bottom) {
			memset(row, 0, sizeof(uint32_t) * (size_t) width);
			continue;
		}
		const int before = a.left - c->all.left, last = a.right - c->all.left;
		memset(row, 0, sizeof(uint32_t) * (size_t) before);
		memset(row + last, 0, sizeof(uint32_t) * (size_t) (width - last));
		const uint32_t *from = pixel_at(shape, a.left, y);
		int x = before;
		for (; x + 4 <= last; x += 4) {
			const v128_t alpha = wasm_v128_load(from + x - before);
			wasm_v128_store(row + x, fade_four(wasm_v128_load(row + x),
				wasm_i8x16_shuffle(alpha, alpha, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15)));
		}
		for (; x < last; x++)
			row[x] = fade(row[x], from[x - before] >> 24);
	}
}

/* ---- Colors ---- */

/* Values between sRGB and linear RGB: from 0 to 1 in equal steps, and for all
 * bytes. */
enum { CURVE_STEPS = 1024 };
typedef struct {
	float curve[CURVE_STEPS + 2];
	uint8_t bytes[256];
} Curve;
static Curve to_linear, to_srgb;

static float
curve_at(const Curve *c, float v)
{
	const float place = v * CURVE_STEPS;
	const int step = limited(place, CURVE_STEPS);
	return c->curve[step] + (c->curve[step + 1] - c->curve[step]) * (place - (float) step);
}

static void
make_curves(void)
{
	if (to_linear.bytes[255])
		return;
	for (int i = 0; i < CURVE_STEPS + 2; i++) {
		to_linear.curve[i] = (float) linear_part((double) i / CURVE_STEPS);
		to_srgb.curve[i] = (float) srgb_part((double) i / CURVE_STEPS);
	}
	for (int i = 0; i < 256; i++) {
		to_linear.bytes[i] = (uint8_t) (linear_part(i / 255.) * 255 + 0.5);
		to_srgb.bytes[i] = (uint8_t) (srgb_part(i / 255.) * 255 + 0.5);
	}
}

static void
convert(uint32_t *pixels, size_t count, const Curve *c)
{
	uint32_t last = 0, result = 0;
	for (size_t i = 0; i < count; i++) {
		const uint32_t p = pixels[i], alpha = p >> 24;
		if (p != last) {
			last = p;
			if (alpha == 255) {
				result = c->bytes[p & 255] | (uint32_t) c->bytes[p >> 8 & 255] << 8 | (uint32_t) c->bytes[p >> 16 & 255] << 16 | 255u << 24;
			} else if (p & 0xffffff) {
				const float a = (float) alpha;
				result = p & 255u << 24;
				for (int k = 0; k < 3; k++)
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
	convert(pixels, count, &to_linear);
}

void
make_srgb(uint32_t *pixels, size_t count)
{
	make_curves();
	convert(pixels, count, &to_srgb);
}

void
make_mask(Canvas *c, int linear)
{
	const size_t count = (size_t) (c->all.right - c->all.left) * (size_t) (c->all.bottom - c->all.top);
	if (linear)
		make_linear(c->pixels, count);
	for (size_t i = 0; i < count; i++) {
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

void
make_straight(uint32_t *pixels, size_t count)
{
	size_t i = 0;
	while (i < count) {
		/* Most pixels are opaque or empty. */
		for (; i + 4 <= count; i += 4) {
			const v128_t next = wasm_i32x4_add(wasm_v128_load(pixels + i), wasm_i32x4_const_splat(1 << 24));
			if (wasm_v128_any_true(wasm_v128_and(next, wasm_i32x4_const_splat((int) (254u << 24)))))
				break;
		}
		for (size_t end = i + 4 < count ? i + 4 : count; i < end; i++) {
			const uint32_t alpha = pixels[i] >> 24;
			if (alpha && alpha < 255)
				pixels[i] = divide(pixels[i], alpha);
		}
	}
}

void
make_multiplied(uint32_t *pixels, size_t count)
{
	const v128_t opaque = wasm_i32x4_const_splat((int) 0xff000000);
	size_t i = 0;
	for (; i + 4 <= count; i += 4) {
		const v128_t p = wasm_v128_load(pixels + i);
		const v128_t alpha = wasm_i8x16_shuffle(p, p, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
		wasm_v128_store(pixels + i, fade_four(wasm_v128_or(p, opaque), alpha));
	}
	for (; i < count; i++)
		pixels[i] = fade(pixels[i] | 255u << 24, pixels[i] >> 24);
}

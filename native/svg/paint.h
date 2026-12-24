/* Pixels, and what they are painted with. */
#pragma once
#include "outline.h"
#include "style.h"

/* Pixels of a picture. `right` and `bottom` are behind the last ones. */
typedef struct {
	int left, top, right, bottom;
} Area;

/* The pixels in one area of a picture. All places stay the same for all of
 * its canvases. */
typedef struct {
	uint32_t *pixels;           /* BGRA, multiplied with alpha */
	Area all;                   /* where they are */
	Area open;                  /* a part of it. Only these pixels change. */
} Canvas;

enum { MOST_LAYER = 1 << 22 };    /* pixels */

static inline Area
common_area(Area a, Area b)
{
	return (Area) {
		a.left > b.left ? a.left : b.left, a.top > b.top ? a.top : b.top,
		a.right < b.right ? a.right : b.right, a.bottom < b.bottom ? a.bottom : b.bottom,
	};
}

static inline int
no_area(Area a)
{
	return a.left >= a.right || a.top >= a.bottom;
}

/* All pixels which a box touches */
Area area_of(const Box *b);
/* An empty canvas. Returns whether there was enough memory. Free it with
 * close_canvas(). */
int open_canvas(Canvas *c, Area all);
void close_canvas(Canvas *c);
/* The pixel at a place that is in c->all */
static inline uint32_t *
pixel_at(const Canvas *c, int x, int y)
{
	return c->pixels + (y - c->all.top) * (c->all.right - c->all.left) + (x - c->all.left);
}

/* v * alpha / 255, rounded. Both are at most 255. */
static inline uint32_t
part_of(uint32_t v, uint32_t alpha)
{
	const uint32_t t = v * alpha + 128;
	return (t + (t >> 8)) >> 8;
}

/* The same for all four parts of a pixel */
static inline uint32_t
fade(uint32_t pixel, uint32_t alpha)
{
	const uint32_t even = (pixel & 0xff00ff) * alpha + 0x800080, odd = (pixel >> 8 & 0xff00ff) * alpha + 0x800080;
	return ((even + (even >> 8 & 0xff00ff)) >> 8 & 0xff00ff) | ((odd + (odd >> 8 & 0xff00ff)) & 0xff00ff00);
}

/* A pixel on top of another one */
static inline uint32_t
over(uint32_t under, uint32_t pixel)
{
	return pixel + fade(under, 255 - (pixel >> 24));
}

/* A color with this opacity from 0 to 1, multiplied with alpha */
static inline uint32_t
with_opacity(uint32_t color, double opacity)
{
	return fade(color | 255u << 24, (uint32_t) limited((color >> 24) * opacity + 0.5, 255));
}

enum { INK_COLOR, INK_LINEAR, INK_RADIAL, INK_PICTURE };
enum { SPREAD_PAD, SPREAD_REFLECT, SPREAD_REPEAT };
enum { SMOOTH_NOT, SMOOTH_LINEAR, SMOOTH_CUBIC };

/* A part of a gradient from `start` to the start of the next one. Its color at
 * t is base + slope * t, not multiplied with alpha. */
typedef struct {
	float start;
	float base[4], slope[4];    /* from 0 to 255 */
} Shade;

typedef struct {
	int kind;
	uint32_t color;             /* multiplied with alpha, for INK_COLOR */
	double opacity;             /* for all others */
	/* From places in the picture to those of the gradient. A linear one goes
	 * from x = 0 to 1. The end circle of a radial one is around the origin with
	 * a radius of 1. For INK_PICTURE, it goes to the places of its pixels. */
	Transform place;
	/* Gradients */
	Shade *shades;
	int count, spread;
	Point focus;                /* the middle of the start circle */
	double radius;              /* of the start circle */
	/* Pictures */
	uint32_t *pixels;           /* multiplied with alpha */
	int width, height;
	int smooth;
	int repeats;                /* It is a tile. */
} Ink;

/* Memory for painting. The cells are zero whenever it isn't in use. */
typedef struct {
	uint32_t *cells;
	int count;                  /* of the cells, enough for a row of any canvas */
	uint32_t *row;              /* MOST_SIDE pixels */
} Brush;

/* For canvases that are mostly not larger than this */
int open_brush(Brush *b, int width, int height);
void close_brush(Brush *b);

/* What is painted: the inside of an outline, or a line along it */
typedef struct {
	const Outline *outline;
	const Stroke *line;         /* or NULL */
	Transform place;            /* from the outline to the picture */
	int even_odd;
	int crisp;                  /* without smooth edges */
} Shape;

void paint(Canvas *c, Brush *b, const Shape *s, const Ink *ink);

/* Put a canvas on top of another one, as a whole. `mode` is one of BLEND_*. */
void add_canvas(Canvas *c, const Canvas *top, uint32_t alpha, int mode);
/* Multiply all pixels by the alpha of those of another canvas. Outside of that
 * one, nothing is left. */
void clip_canvas(Canvas *c, const Canvas *shape);
/* Turn the brightness of all pixels into alpha. */
void make_mask(Canvas *c, int linear);

/* Between sRGB and linear RGB, for pixels which are multiplied with alpha */
void make_linear(uint32_t *pixels, size_t count);
void make_srgb(uint32_t *pixels, size_t count);
/* Divide or multiply by alpha. */
void make_straight(uint32_t *pixels, size_t count);
void make_multiplied(uint32_t *pixels, size_t count);

/* Prepare the shades of a gradient. Offsets don't get smaller from stop to
 * stop. Returns how many there are. `shades` needs place for MOST_SHADES per
 * stop. */
typedef struct {
	double offset;
	uint32_t color;             /* with straight alpha */
	double opacity;
} Stop;
enum { MOST_SHADES = 1 << 5 };
int make_shades(Shade *shades, const Stop *stops, int count, int linear, double opacity);

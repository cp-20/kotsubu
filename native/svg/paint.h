/* Pixels, and what they are painted with. */
#pragma once
#include "outline.h"
#include "style.h"

/* Pixels of a picture. `right` and `bottom` are behind the last ones. */
typedef struct {
	int left, top, right, bottom;
} Area;

enum {
	MOST_LAYER = 1 << 22,       /* pixels */
	FARTHEST = 1 << 29,         /* No edge of a canvas is further away from the origin. */
};

/* The pixels in one area of a picture. All places stay the same for all of
 * its canvases. It starts as { 0 }, and close_canvas() frees it. */
typedef struct {
	uint32_t *pixels;           /* BGRA, multiplied with alpha */
	int count;                  /* of the pixels */
	Area all;                   /* where they are */
	Area open;                  /* a part of it, or empty. Only these pixels change. */
} Canvas;

#define PIXELS(p, count) object(p, sizeof(uint32_t) * (count))
/* What a proof has to know about an area and about a canvas. That there are as
 * many pixels as columns times rows isn't a part of it, since products are hard
 * to prove. So row_at() looks at the number of pixels. */
#define AREA(a) ((a).left >= -FARTHEST && (a).left <= (a).right && (a).right <= FARTHEST && \
	(a).top >= -FARTHEST && (a).top <= (a).bottom && (a).bottom <= FARTHEST)
#define NO_AREA(a) ((a).left >= (a).right || (a).top >= (a).bottom)
#define PART_OF(a, all) ((a).left >= (all).left && (a).left <= (a).right && (a).right <= (all).right && \
	(a).top >= (all).top && (a).top <= (a).bottom && (a).bottom <= (all).bottom)
#define SAME_AREA(a, b) ((a).left == (b).left && (a).top == (b).top && (a).right == (b).right && (a).bottom == (b).bottom)
#define CANVAS(c) (object(c, sizeof(Canvas)) && CANVAS_PLACE(c) && CANVAS_MEMORY(c))
#define CANVAS_PLACE(c) (AREA((c)->all) && CANVAS_COUNT(c) && CANVAS_OPEN(c))
#define CANVAS_COUNT(c) ((c)->count >= 0 && (c)->count <= MOST_LAYER && ((c)->count ? \
	(c)->all.left < (c)->all.right && (c)->all.top < (c)->all.bottom && (c)->all.right - (c)->all.left <= (c)->count : \
	(c)->all.left == (c)->all.right && (c)->all.top == (c)->all.bottom))
#define CANVAS_OPEN(c) (NO_AREA((c)->open) || PART_OF((c)->open, (c)->all))
#define CANVAS_MEMORY(c) (((c)->pixels == NULL && (c)->count == 0) || PIXELS((c)->pixels, (c)->count))
/* In writes(), its pixels. Nothing can follow this. */
#define CANVAS_STATE(c) (c)->pixels != NULL: whole((c)->pixels)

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
	return NO_AREA(a);
}

/* How many pixels these are, or -1 if a canvas can't have so many */
static inline int
size_of_area(Area a)
PROMISE(
	writes()
	gives(returned >= -1 && returned <= MOST_LAYER)
	gives(returned == 0 ? NO_AREA(a) : returned < 0 || (AREA(a) && a.left < a.right && a.top < a.bottom && a.right - a.left <= returned))
)
{
	if (no_area(a))
		return 0;
	if (!AREA(a))
		return -1;
	const int64_t size = (int64_t) (a.right - a.left) * (a.bottom - a.top);
	return size > MOST_LAYER ? -1 : (int) size;
}

/* All pixels which a box touches */
Area area_of(const Box *b)
PROMISE(
	needs(object(b, sizeof(Box)))
	writes()
	gives(returned.left >= -FAR && returned.right <= FAR + 1 && returned.top >= -FAR && returned.bottom <= FAR + 1)
	gives(returned.left <= FAR && returned.right > -FAR && returned.top <= FAR && returned.bottom > -FAR)
);
/* An empty canvas. Returns whether there was enough memory. */
int open_canvas(Canvas *c, Area all)
PROMISE(
	needs(object(c, sizeof(Canvas)))
	writes(*c, heap)
	gives(CANVAS_PLACE(c) && CANVAS_MEMORY(c) && SAME_AREA(c->open, c->all))
	gives(!returned || (c->pixels && (SAME_AREA(c->all, all) || NO_AREA(all))))
);
void close_canvas(Canvas *c)
PROMISE(
	needs(object(c, sizeof(Canvas)) && CANVAS_MEMORY(c) && c->count >= 0 && c->count <= MOST_LAYER)
	writes(*c, heap)
	frees(c->pixels)
	gives(CANVAS_PLACE(c) && !c->pixels && !c->count)
);
/* So many pixels of a row, which are in c->all */
static inline uint32_t *
row_at(const Canvas *c, int x, int y, int count)
PROMISE(
	needs(CANVAS(c) && c->pixels && count >= 0 && count <= c->count)
	writes()
	gives(within(c->pixels, returned, c->pixels + (c->count - count)))
)
{
	const uint32_t width = (uint32_t) (c->all.right - c->all.left);
	const uint32_t at = ((uint32_t) y - (uint32_t) c->all.top) * width + ((uint32_t) x - (uint32_t) c->all.left);
	/* It always fits. */
	return c->pixels + (at <= (uint32_t) (c->count - count) ? at : 0);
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
PROMISE(needs(1) writes())
{
	return fade(color | 255u << 24, (uint32_t) limited((color >> 24) * opacity + 0.5, 255));
}

enum { INK_COLOR, INK_LINEAR, INK_RADIAL, INK_PICTURE };
enum { SPREAD_PAD, SPREAD_REFLECT, SPREAD_REPEAT };
enum { SMOOTH_NOT, SMOOTH_LINEAR, SMOOTH_CUBIC };

enum {
	MOST_STOPS = 1 << 20,       /* of a gradient */
	MOST_SHADES = 1 << 5,       /* for each of them */
};

/* A part of a gradient from `start` to the start of the next one. Its color at
 * t is base + slope * (t - origin), not multiplied with alpha. */
typedef struct {
	float start;
	float origin;               /* 0, or the start of a very short part */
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
	int area;                   /* how many pixels these are */
	int smooth;
	int repeats;                /* It is a tile. */
} Ink;

/* What a proof has to know about it */
enum { MOST_AREA = 1 << 28 };
#define INK(i) (object(i, sizeof(Ink)) && INK_MEMORY(i))
#define INK_MEMORY(i) ((i)->kind >= INK_COLOR && (i)->kind <= INK_PICTURE && \
	(((i)->kind != INK_LINEAR && (i)->kind != INK_RADIAL) || SHADES(i)) && ((i)->kind != INK_PICTURE || PICTURE(i)))
#define SHADES(i) ((i)->count >= 1 && (i)->count <= MOST_SHADES * MOST_STOPS && object((i)->shades, sizeof(Shade) * (i)->count))
#define PICTURE(i) ((i)->width >= 1 && (i)->height >= 1 && (i)->width <= (i)->area && (i)->area <= MOST_AREA && \
	PIXELS((i)->pixels, (i)->area))

/* Memory for painting. The cells are zero whenever it isn't in use. */
typedef struct {
	uint32_t *cells;
	int count;                  /* of the cells, enough for a row of any canvas */
	uint32_t *row;              /* MOST_SIDE pixels */
	Edges kept;                 /* of the shape that is painted now */
	uint64_t rows;              /* of all shapes until now */
} Brush;

#define BRUSH(b) (object(b, sizeof(Brush)) && BRUSH_MEMORY(b))
#define BRUSH_MEMORY(b) ((b)->count >= MOST_SIDE + 2 && (b)->count <= MOST_CELLS && \
	PIXELS((b)->cells, (b)->count) && PIXELS((b)->row, MOST_SIDE) && EDGES(&(b)->kept))
/* What painting changes there */
#define BRUSH_CHANGES(b) whole((b)->cells), whole((b)->row), bytes(&(b)->kept, sizeof(Edges)), (b)->rows, heap

/* For canvases that are mostly not larger than this. Returns whether there was
 * enough memory. */
int open_brush(Brush *b, int width, int height)
PROMISE(
	needs(object(b, sizeof(Brush)))
	writes(*b, heap)
	gives(b->count >= MOST_SIDE + 2 && b->count <= MOST_CELLS && (!returned || (b->cells && b->row)))
	gives(b->cells == NULL || PIXELS(b->cells, b->count))
	gives(b->row == NULL || PIXELS(b->row, MOST_SIDE))
);
void close_brush(Brush *b)
PROMISE(
	needs(object(b, sizeof(Brush)) && b->count >= 0 && b->count <= MOST_CELLS)
	needs(b->cells == NULL || PIXELS(b->cells, b->count))
	needs(b->row == NULL || PIXELS(b->row, MOST_SIDE))
	needs(EDGES(&b->kept))
	writes(*b, heap)
	frees(b->cells, b->row)
	gives(!b->cells && !b->row && !b->count)
);

/* What is painted: the inside of an outline, or a line along it */
typedef struct {
	const Outline *outline;
	const Stroke *line;         /* or NULL */
	Transform place;            /* from the outline to the picture */
	int even_odd;
	int crisp;                  /* without smooth edges */
	const Box *bounds;   /* local bounds, or NULL to find them */
} Shape;

#define SHAPE(s) (object(s, sizeof(Shape)) && OUTLINE((s)->outline) && ((s)->line == NULL || STROKE((s)->line)) && \
	((s)->bounds == NULL || object((s)->bounds, sizeof(Box))))

/* This takes some of the work that is `left`. The shape isn't complete if there
 * is nothing left after it. */
void paint(Canvas *c, Brush *b, const Shape *s, const Ink *ink, Work *left)
PROMISE(
	needs(CANVAS(c) && BRUSH(b) && SHAPE(s) && INK(ink) && object(left, sizeof(Work)))
	writes(*left, BRUSH_CHANGES(b); CANVAS_STATE(c))
);

/* Put a canvas on top of another one, as a whole. `mode` is one of BLEND_*. */
void add_canvas(Canvas *c, const Canvas *top, uint32_t alpha, int mode)
PROMISE(needs(CANVAS(c) && CANVAS(top) && alpha <= 255) writes(CANVAS_STATE(c)));
/* Multiply all pixels by the alpha of those of another canvas. Outside of that
 * one, nothing is left. */
void clip_canvas(Canvas *c, const Canvas *shape)
PROMISE(needs(CANVAS(c) && CANVAS(shape)) writes(CANVAS_STATE(c)));
/* Change pixels into those of another canvas, as far as the alpha of `shape`
 * says. Nothing changes outside of these two. */
void replace_canvas(Canvas *c, const Canvas *other, const Canvas *shape)
PROMISE(needs(CANVAS(c) && CANVAS(other) && CANVAS(shape)) writes(CANVAS_STATE(c)));

/* Values between sRGB and linear RGB: from 0 to 1 in equal steps, and for all
 * bytes. They are computed when they are needed first. */
enum { CURVE_STEPS = 1024 };
typedef struct {
	float curve[CURVE_STEPS + 2];
	uint8_t bytes[256];
} Curve;
extern Curve to_linear, to_srgb;
#define CURVES to_linear, to_srgb

/* Turn the brightness of all pixels into alpha. */
void make_mask(Canvas *c, int linear)
PROMISE(needs(CANVAS(c)) writes(CURVES; CANVAS_STATE(c)));

/* Between sRGB and linear RGB, for pixels which are multiplied with alpha */
void make_linear(uint32_t *pixels, size_t count)
PROMISE(needs(count <= MOST_AREA && PIXELS(pixels, count)) writes(bytes(pixels, sizeof(uint32_t) * count), CURVES));
void make_srgb(uint32_t *pixels, size_t count)
PROMISE(needs(count <= MOST_AREA && PIXELS(pixels, count)) writes(bytes(pixels, sizeof(uint32_t) * count), CURVES));
/* Divide or multiply by alpha. */
void make_straight(uint32_t *pixels, size_t count)
PROMISE(needs(count <= MOST_AREA && PIXELS(pixels, count)) writes(bytes(pixels, sizeof(uint32_t) * count)));
void make_multiplied(uint32_t *pixels, size_t count)
PROMISE(needs(count <= MOST_AREA && PIXELS(pixels, count)) writes(bytes(pixels, sizeof(uint32_t) * count)));

/* Prepare the shades of a gradient. Offsets don't get smaller from stop to
 * stop. Returns how many there are. `shades` needs place for MOST_SHADES per
 * stop. */
typedef struct {
	double offset;
	uint32_t color;             /* with straight alpha */
	double opacity;
} Stop;
int make_shades(Shade *shades, const Stop *stops, int count, int linear, double opacity)
PROMISE(
	needs(count >= 1 && count <= MOST_STOPS && object(stops, sizeof(Stop) * count))
	needs(object(shades, sizeof(Shade) * MOST_SHADES * count))
	writes(whole(shades))
	gives(returned >= 1 && returned <= MOST_SHADES * count)
);

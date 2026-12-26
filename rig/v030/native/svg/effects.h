/* What filters do with pixels. Each function fills a canvas completely. Those
 * that it reads are transparent outside of their areas. Most return whether
 * there was enough memory. */
#pragma once
#include "paint.h"

/* The areas of filters can be anywhere. Their sides are limited to where those
 * of canvases can be. */
static inline int
limited_side(int64_t v)
{
	return v > -FARTHEST ? v < FARTHEST ? (int) v : FARTHEST : -FARTHEST;
}

#define LIMITED_AREA(a) ((a).left >= -FARTHEST && (a).left <= FARTHEST && (a).top >= -FARTHEST && (a).top <= FARTHEST && \
	(a).right >= -FARTHEST && (a).right <= FARTHEST && (a).bottom >= -FARTHEST && (a).bottom <= FARTHEST)

/* An area which is wider by this much on all sides */
static inline Area
wider_area(Area a, int x, int y)
PROMISE(writes() gives(LIMITED_AREA(returned)))
{
	return (Area) {
		limited_side((int64_t) a.left - x), limited_side((int64_t) a.top - y),
		limited_side((int64_t) a.right + x), limited_side((int64_t) a.bottom + y),
	};
}

static inline Area
moved_area(Area a, int x, int y)
PROMISE(writes() gives(LIMITED_AREA(returned)))
{
	return (Area) {
		limited_side((int64_t) a.left + x), limited_side((int64_t) a.top + y),
		limited_side((int64_t) a.right + x), limited_side((int64_t) a.bottom + y),
	};
}

/* Whether no pixel belongs to both */
static inline int
are_apart(const Canvas *a, const Canvas *b)
{
	const uintptr_t first = (uintptr_t) a->pixels, second = (uintptr_t) b->pixels, size = sizeof(uint32_t);
	return !a->count || !b->count || first + size * (size_t) a->count <= second || second + size * (size_t) b->count <= first;
}

/* The same pixels in another place */
void move_pixels(Canvas *to, const Canvas *from, int x, int y)
PROMISE(needs(CANVAS(to) && CANVAS(from)) writes(CANVAS_STATE(to)));
/* Repeat the pixels of a cell. */
void tile_pixels(Canvas *to, const Canvas *from, Area cell)
PROMISE(needs(CANVAS(to) && CANVAS(from)) writes(CANVAS_STATE(to)));
void fill_pixels(Canvas *to, uint32_t color)
PROMISE(needs(CANVAS(to)) writes(CANVAS_STATE(to)));
/* Only the alpha of all pixels */
void darken_pixels(Canvas *to, const Canvas *from)
PROMISE(needs(CANVAS(to) && CANVAS(from)) writes(CANVAS_STATE(to)));

/* The four parts of a color, without alpha multiplied into them, become sums
 * of all of them and 1. `m` has the five factors for each. */
void mix_pixels(Canvas *to, const Canvas *from, const float m[20])
PROMISE(needs(CANVAS(to) && CANVAS(from) && object(m, sizeof(float) * 20)) writes(CANVAS_STATE(to)));
/* Look up each part in a table of its own. */
void map_pixels(Canvas *to, const Canvas *from, const float tables[4][256])
PROMISE(needs(CANVAS(to) && CANVAS(from) && object(tables, sizeof(float) * 4 * 256)) writes(CANVAS_STATE(to)));

/* Which pixels a blur reads for those in an area, and which ones can become
 * visible if only those in an area are. The deviations are in pixels. */
Area blur_reads(Area a, double x, double y)
PROMISE(writes() gives(LIMITED_AREA(returned)));
Area blur_fills(Area a, double x, double y)
PROMISE(writes() gives(LIMITED_AREA(returned)));
int blur_pixels(Canvas *to, const Canvas *from, double x, double y)
PROMISE(needs(CANVAS(to) && CANVAS(from)) writes(heap; CANVAS_STATE(to)));

/* The least or the largest values among all pixels which are this close */
int spread_pixels(Canvas *to, const Canvas *from, int x, int y, int largest)
PROMISE(needs(CANVAS(to) && CANVAS(from)) writes(heap; CANVAS_STATE(to)));

/* Sums of pixels next to each other */
enum { EDGE_COPY, EDGE_NONE, EDGE_WRAP, EDGE_MIRROR };
enum { MOST_WEIGHTS = 1 << 10 };
typedef struct {
	int width, height;          /* of the matrix */
	int x, y;                   /* which weight belongs to the pixel itself */
	float weights[MOST_WEIGHTS];
	float bias;
	int edge;                   /* what is beyond the edges of `limits` */
	int keep_alpha;
	Area limits;
} Weights;
/* What callers have to make sure of */
#define WEIGHTS(w) (object(w, sizeof(Weights)) && WEIGHTS_FIT(w))
#define WEIGHTS_FIT(w) ((w)->width >= 1 && (w)->width <= MOST_WEIGHTS && \
	(w)->height >= 1 && (w)->height <= MOST_WEIGHTS && (w)->width * (w)->height <= MOST_WEIGHTS && \
	(w)->x >= 0 && (w)->x < (w)->width && (w)->y >= 0 && (w)->y < (w)->height)
int sum_pixels(Canvas *to, const Canvas *from, const Weights *w)
PROMISE(needs(CANVAS(to) && CANVAS(from) && WEIGHTS(w)) writes(heap; CANVAS_STATE(to)));

enum { JOIN_OVER, JOIN_IN, JOIN_OUT, JOIN_ATOP, JOIN_XOR, JOIN_LIGHTER, JOIN_SUM };
/* Put two pictures together. `k` is for JOIN_SUM. */
int join_pixels(Canvas *to, const Canvas *top, const Canvas *under, int how, const float k[4])
PROMISE(
	needs(CANVAS(to) && CANVAS(top) && CANVAS(under) && object(k, sizeof(float) * 4))
	writes(heap; CANVAS_STATE(to))
);

/* Take each pixel from another place. Two parts of a map say how far away that
 * is, up to half of x and y. They are 0 for red, 1 for green, 2 for blue, and
 * otherwise alpha. */
void shift_pixels(Canvas *to, const Canvas *from, const Canvas *map, double x, double y, const int parts[2])
PROMISE(
	needs(CANVAS(to) && CANVAS(from) && CANVAS(map) && object(parts, sizeof(int) * 2))
	writes(CANVAS_STATE(to))
);

enum { MOST_OCTAVES = 24 };
typedef struct {
	double left, top;           /* where the pattern begins, in pixels */
	double across, down;        /* how often it changes per pixel */
	int octaves;
	int64_t seed;
	int fractal;                /* Values can be negative, and 0 is a medium color. */
	int stitched;               /* It repeats in the size of `tile`. */
	Area tile;
} Noise;
void make_noise(Canvas *to, const Noise *n)
PROMISE(needs(CANVAS(to) && object(n, sizeof(Noise))) writes(CANVAS_STATE(to)));

enum { LIGHT_DISTANT, LIGHT_POINT, LIGHT_SPOT };
/* A light on a surface whose height is the alpha of a picture. Places are in
 * user space, which has `scale` pixels per unit, and `origin` at 0. */
typedef struct {
	int kind;
	float place[3];             /* For LIGHT_DISTANT, it is the direction towards it. */
	float direction[3];         /* of the middle of a LIGHT_SPOT */
	float focus, cone;          /* how fast it gets darker, and the least cosine, or -2 */
	float color[3];             /* from 0 to 1 */
	float height, strength;     /* of the surface, and how much light comes back */
	int shiny;
	float exponent;             /* of a shiny surface */
	double origin[2], scale[2];
	Area limits;                /* The slope at its edges is different. */
} Light;
int light_pixels(Canvas *to, const Canvas *from, const Light *l)
PROMISE(needs(CANVAS(to) && CANVAS(from) && object(l, sizeof(Light))) writes(heap; CANVAS_STATE(to)));

/* What filters do with pixels. Each function fills a canvas completely. Those
 * that it reads are transparent outside of their areas. Most return whether
 * there was enough memory. */
#pragma once
#include "paint.h"

/* An area which is wider by this much on all sides */
static inline Area
wider_area(Area a, int x, int y)
{
	return (Area) { a.left - x, a.top - y, a.right + x, a.bottom + y };
}

static inline Area
moved_area(Area a, int x, int y)
{
	return (Area) { a.left + x, a.top + y, a.right + x, a.bottom + y };
}

/* The same pixels in another place */
void move_pixels(Canvas *to, const Canvas *from, int x, int y);
/* Repeat the pixels of a cell. */
void tile_pixels(Canvas *to, const Canvas *from, Area cell);
void fill_pixels(Canvas *to, uint32_t color);
/* Only the alpha of all pixels */
void darken_pixels(Canvas *to, const Canvas *from);

/* The four parts of a color, without alpha multiplied into them, become sums
 * of all of them and 1. `m` has the five factors for each. */
void mix_pixels(Canvas *to, const Canvas *from, const float m[20]);
/* Look up each part in a table of its own. */
void map_pixels(Canvas *to, const Canvas *from, const float tables[4][256]);

/* Which pixels a blur reads for those in an area, and which ones can become
 * visible if only those in an area are. The deviations are in pixels. */
Area blur_reads(Area a, double x, double y);
Area blur_fills(Area a, double x, double y);
int blur_pixels(Canvas *to, const Canvas *from, double x, double y);

/* The least or the largest values among all pixels which are this close */
int spread_pixels(Canvas *to, const Canvas *from, int x, int y, int largest);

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
int sum_pixels(Canvas *to, const Canvas *from, const Weights *w);

enum { JOIN_OVER, JOIN_IN, JOIN_OUT, JOIN_ATOP, JOIN_XOR, JOIN_LIGHTER, JOIN_SUM };
/* Put two pictures together. `k` is for JOIN_SUM. */
int join_pixels(Canvas *to, const Canvas *top, const Canvas *under, int how, const float k[4]);

/* Take each pixel from another place. Two parts of a map say how far away that
 * is, up to half of x and y. */
void shift_pixels(Canvas *to, const Canvas *from, const Canvas *map, double x, double y, const int parts[2]);

typedef struct {
	double left, top;           /* where the pattern begins, in pixels */
	double across, down;        /* how often it changes per pixel */
	int octaves;
	int64_t seed;
	int fractal;                /* Values can be negative, and 0 is a medium color. */
	int stitched;               /* It repeats in the size of `tile`. */
	Area tile;
} Noise;
void make_noise(Canvas *to, const Noise *n);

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
int light_pixels(Canvas *to, const Canvas *from, const Light *l);

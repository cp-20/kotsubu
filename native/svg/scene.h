/* What the parts of the SVG renderer share while it draws a document. */
#pragma once
#include <math.h>
#include "paint.h"
#include "picture.h"

enum {
	MOST_DEPTH = 64,            /* of elements inside of each other, also through links */
	MOST_WORK = 1 << 20,        /* How many elements can be drawn or measured. */
};

typedef struct {
	const Document *document;
	const Sheet *sheet;
	Brush brush;
	uint8_t *busy;              /* one for each node: whether it is being drawn */
	uint8_t mark;               /* the bit of them that is used now */
	int depth;                  /* of those */
	int work;                   /* how much is left of MOST_WORK */
	int status;                 /* an HTTP status, or 0 while everything goes well */
	uint32_t shown;             /* the last element with a picture, */
	Picture picture;            /* and this picture */
} Scene;

typedef struct Context Context;

/* Where an element is, and what it takes over from those around it */
typedef struct {
	const Style *style;
	Transform matrix;           /* from its user space to the picture */
	double width, height;       /* of the closest svg or symbol, for percentages */
	double opacity;             /* It is only different from 1 for a single fill or line. */
	const Context *context;     /* what context-fill and context-stroke mean, or NULL */
} Place;

struct Context {
	Place place;
	uint32_t node;              /* of a use element. Otherwise, the box is known. */
	Box object;
};

/* The box around the shapes of the element, in its user space */
Box context_box(Scene *s, const Context *c);

/* What happens to an element: It is painted on a canvas, or measured. */
typedef struct {
	Canvas *canvas;             /* or NULL */
	int clip;                   /* Only the areas of its shapes matter. */
	/* Boxes in the space that the matrix of the place leads to: around the
	 * shapes themselves, and around everything that is painted */
	Box object, drawn;
} Target;

/* Begin with an element, unless it is being drawn already. Returns whether to
 * go on. Call leave() afterwards in this case. */
int enter(Scene *s, uint32_t number);
void leave(Scene *s, uint32_t number);
void fail(Scene *s, int status);

void draw_element(Scene *s, Target *t, uint32_t number, const Place *outside);
/* An element with a style and a place of its own, including its opacity, clip
 * path, mask and filter */
void draw_group(Scene *s, Target *t, uint32_t number, const Place *here);
/* Apply the transform of a style. */
void move_place(Place *p);
/* Whether everything is available that an element requires */
int applies(const Scene *s, const Node *n);
void draw_children(Scene *s, Target *t, uint32_t number, const Place *place);
/* The style of an element which isn't drawn itself, with what it inherits from
 * those around it */
void style_of(const Scene *s, uint32_t number, Style *style);
/* The style of an element inside of another one, or this one itself, whose
 * style is known */
void style_in(const Scene *s, uint32_t outer, const Style *given, uint32_t number, Style *style);

/* ---- Attributes ---- */

/* What percentages refer to: the width, the height, or the diagonal */
enum { ACROSS, DOWN, ALONG };
double length_in(const Place *p, Length l, int way);
/* A length in user space. Returns whether there was a valid one. */
int find_length(const Scene *s, const Place *p, const Node *n, int name, int way, double *v);
/* The same for something like gradientUnits="objectBoundingBox" if `box` is
 * set. A percentage is a part of the box then. */
int find_unit(const Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v);
int find_number(const Scene *s, const Node *n, int name, double *v);
/* The position of the value in a list of words, or `missing` */
int find_word(const Scene *s, const Node *n, int name, const char *words, int missing);
uint32_t find_link(const Scene *s, const Node *n);
int find_transform(const Scene *s, const Node *n, int name, Transform *m);

/* Gradients, patterns and filters can link to others, and take over what they
 * don't say themselves. This is the next one, or NULL. */
enum { MOST_LINKS = 32 };
const Node *next_owner(const Scene *s, const Node *n);
/* A length from the first of them that has a valid one. Coordinates of a
 * gradient are only from the same kind. */
void take_unit(const Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v);
int take_word(const Scene *s, const Node *n, int name, const char *words, int missing);

int find_view_box(const Scene *s, const Node *n, Box *box);
/* How the content of a view box gets into an area with this size */
Transform fit_view_box(const Scene *s, const Node *n, const Box *box, double width, double height);
/* From a box with a size of 1 to this one */
Transform box_transform(const Box *b);
/* Returns whether there is an inverse. */
int invert(const Transform *m, Transform *inverse);
static inline double
scale_across(const Transform *m)
{
	return hypot(m->a, m->b);
}
static inline double
scale_down(const Transform *m)
{
	return hypot(m->c, m->d);
}

/* ---- Paint ---- */

/* Prepare the ink for an element with this box around its shapes. Returns
 * whether there is something to paint with. Free it with close_ink(). */
int open_ink(Scene *s, const Paint *p, const Place *here, const Box *object, double opacity, Ink *ink);
void close_ink(Ink *ink);

/* ---- Shapes ---- */

static inline int
is_shape(int kind)
{
	return kind == E_RECT || kind == E_CIRCLE || kind == E_ELLIPSE || kind == E_LINE || kind == E_POLYLINE || kind == E_POLYGON ||
		kind == E_PATH;
}
/* Add the outline of a shape. Returns whether there is one. */
int outline_shape(const Scene *s, const Node *n, const Place *p, Outline *o);
/* The line of a style. `dashes` gets MOST_DASHES values. Returns whether it
 * can be seen. */
enum { MOST_DASHES = 256 };
int find_stroke(const Scene *s, const Place *p, Stroke *line, double *dashes);
/* Paint or measure an outline with everything that its style says. */
void draw_outline(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, const Node *shape);
void draw_markers(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, double width);
void draw_text(Scene *s, Target *t, uint32_t number, const Place *here);
void draw_image(Scene *s, Target *t, uint32_t number, const Place *here);
/* Fit the picture that an element links to into a box, if there is one. */
void draw_picture(Scene *s, Target *t, uint32_t number, const Place *here, const Box *view);

/* ---- Filters ---- */

typedef struct Step Step;
/* All filters of an element, one after another */
typedef struct {
	Step *steps;
	int count, most;
	Place place;                /* of the element. Its matrix only scales and moves. */
	Box object;                 /* around its shapes */
	Box region;                 /* what the filters can change, in user space */
	int failed;
} Filter;

enum { FILTER_NONE, FILTER_READY, FILTER_BROKEN };
/* Read what the style of an element says. All that it paints is in the box
 * `drawn`. It isn't drawn at all if its filter is broken. Call close_filter()
 * in any case. */
int open_filter(Scene *s, Filter *f, const Place *here, const Box *object, const Box *drawn);
void close_filter(Filter *f);
/* Which pixels of the element are needed for those in an area of the result.
 * All of them are in the box `drawn`. */
Area plan_filter(Scene *s, Filter *f, const Box *drawn, Area wanted);
/* Replace these pixels by the result. */
void run_filter(Scene *s, Filter *f, Canvas *layer);

/* ---- Clipping ---- */

/* Draw the children of an element, but only in a box of the space `around`. */
void draw_inside(Scene *s, Target *t, const Place *around, const Box *box, uint32_t number, const Place *place);

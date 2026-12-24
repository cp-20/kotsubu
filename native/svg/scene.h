/* What the parts of the SVG renderer share while it draws a document. */
#pragma once
#include <math.h>
#include "paint.h"
#include "picture.h"

enum { MOST_DEPTH = 64 };       /* of elements inside of each other, also through links */

/* Elements inside of each other are functions inside of each other, which share
 * a small stack. So large arrays belong into functions that draw nothing else,
 * and the compiler must not add those to the ones which do. */
#define APART __attribute__((noinline))

typedef struct {
	const Document *document;
	const Sheet *sheet;
	Brush brush;
	uint8_t *busy;              /* one for each node: whether it is being drawn */
	/* The rest changes while something is drawn. */
	uint8_t mark;               /* the bit of them that is used now */
	int depth;                  /* of those */
	Work work;                  /* how much is left of MOST_WORK */
	int status;                 /* an HTTP status, or 0 while everything goes well */
	uint32_t shown;             /* the last element with a picture, */
	Picture picture;            /* and this picture */
} Scene;

/* What a proof has to know about a scene to read its document, */
#define SOURCE(s) (object(s, sizeof(Scene)) && TREE((s)->document))
/* to enter elements, */
#define BUSY(s) (object((s)->busy, (s)->document->count) && (s)->depth >= 0 && (s)->depth <= MOST_DEPTH)
/* and to draw them. The brush belongs to needs_target(). The memory of the
 * picture is missing here and in DRAWS(): draw_picture() gives it back when it
 * loads another one. */
#define SCENE(s) (SOURCE(s) && TABLE((s)->document) && SHEET((s)->sheet) && BUSY(s))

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

/* What a proof has to know about a place and its context. Those further
 * outside aren't a part of it. */
#define PLACE(p) (object(p, sizeof(Place)) && object((p)->style, sizeof(Style)) && ((p)->context == NULL || CONTEXT((p)->context)))
#define CONTEXT(c) (object(c, sizeof(Context)) && object((c)->place.style, sizeof(Style)))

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

/* What a proof has to know about it. These are several conditions, because an
 * access through two pointers takes longer the more there is in front of it. */
#define needs_target(s, t) \
	needs(object(t, sizeof(Target)) && ((t)->canvas == NULL || object((t)->canvas, sizeof(Canvas)))) \
	needs((t)->canvas == NULL || AREA((t)->canvas->all)) \
	needs((t)->canvas == NULL || CANVAS_COUNT((t)->canvas)) \
	needs((t)->canvas == NULL || CANVAS_OPEN((t)->canvas)) \
	needs((t)->canvas == NULL || (CANVAS_MEMORY((t)->canvas) && BRUSH_MEMORY(&(s)->brush)))
/* What changes while something is drawn there. A canvas itself stays the same,
 * only its pixels change. In writes(), nothing can follow this. */
#define DRAWS(s, t) whole((s)->busy), bytes(&(s)->mark, sizeof(Scene) - offsetof(Scene, mark)), CURVES, heap, \
	bytes(&(t)->object, 2 * sizeof(Box)); (t)->canvas != NULL: whole((s)->brush.cells); \
	(t)->canvas != NULL: whole((s)->brush.row); (t)->canvas != NULL && (t)->canvas->pixels != NULL: whole((t)->canvas->pixels)

/* Begin with an element, unless it is being drawn already. Returns whether to
 * go on. Call leave() afterwards in this case. */
int enter(Scene *s, uint32_t number)
PROMISE(
	needs(SOURCE(s) && BUSY(s))
	writes(whole(s->busy), s->depth, s->work, s->status)
	gives(returned ? number < s->document->count && s->depth == before(s->depth) + 1 : s->depth == before(s->depth))
	gives(s->depth <= MOST_DEPTH)
);
void leave(Scene *s, uint32_t number)
PROMISE(
	needs(SOURCE(s) && BUSY(s) && number < s->document->count && s->depth > 0)
	writes(s->busy[number], s->depth)
	gives(s->depth == before(s->depth) - 1)
);
void fail(Scene *s, int status)
PROMISE(needs(object(s, sizeof(Scene))) writes(s->status));
/* Pay for something, see work.h. Returns whether to go on. */
static inline int
charge(Scene *s, uint64_t price)
PROMISE(needs(object(s, sizeof(Scene))) writes(s->work, s->status))
{
	if (!spend(&s->work, price))
		fail(s, 413);
	return !s->status;
}

/* Draw the children of an element, or an element with a style and a place of
 * its own, including its opacity, clip path, mask and filter. These promises
 * have no proof yet, since it would contain everything that can be drawn. Those
 * of draw_inside() and of markers rely on them. Proof: trusted */
void draw_children(Scene *s, Target *t, uint32_t number, const Place *place)
PROMISE(
	needs(SCENE(s) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
void draw_group(Scene *s, Target *t, uint32_t number, const Place *here)
PROMISE(
	needs(SCENE(s) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

void draw_element(Scene *s, Target *t, uint32_t number, const Place *outside);
/* Apply the transform of a style. */
void move_place(Place *p);
/* Whether everything is available that an element requires */
int applies(const Scene *s, const Node *n);
/* The style of an element inside of one with the style `parent` */
static inline void
style_inside(Scene *s, uint32_t number, const Style *parent, Style *style)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(parent, sizeof(Style)) && object(style, sizeof(Style)))
	writes(*style, s->work, s->status)
)
{
	find_style(s->sheet, s->document, number, parent, style, &s->work);
	charge(s, 0);
}
/* The style of an element which isn't drawn itself, with what it inherits from
 * those around it */
void style_of(Scene *s, uint32_t number, Style *style)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(style, sizeof(Style)))
	writes(*style, s->work, s->status)
);
/* The style of an element inside of another one, or this one itself, whose
 * style is known */
void style_in(Scene *s, uint32_t outer, const Style *given, uint32_t number, Style *style)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(given, sizeof(Style)) && object(style, sizeof(Style)))
	writes(*style, s->work, s->status)
);

/* ---- Attributes ---- */

/* What percentages refer to: the width, the height, or the diagonal */
enum { ACROSS, DOWN, ALONG };
double length_in(const Place *p, Length l, int way)
PROMISE(needs(object(p, sizeof(Place))) writes());
/* What a proof has to know about the attributes of a node, */
#define GIVEN(s, n) (SOURCE(s) && NODE((s)->document, n))
/* and about lengths in them */
#define MEASURED(s, p, n) (GIVEN(s, n) && object(p, sizeof(Place)) && object((p)->style, sizeof(Style)))
/* A length in user space. Returns whether there was a valid one. */
int find_length(const Scene *s, const Place *p, const Node *n, int name, int way, double *v)
PROMISE(needs(MEASURED(s, p, n) && object(v, sizeof(double))) writes(*v));
/* The same for something like gradientUnits="objectBoundingBox" if `box` is
 * set. A percentage is a part of the box then. */
int find_unit(const Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v)
PROMISE(needs(MEASURED(s, p, n) && object(v, sizeof(double))) writes(*v));
int find_number(const Scene *s, const Node *n, int name, double *v)
PROMISE(needs(GIVEN(s, n) && object(v, sizeof(double))) writes(*v));
/* The position of the value in a list of words with so many characters, or
 * `missing` */
int find_word_of(const Scene *s, const Node *n, int name, const char *words, size_t length, int missing)
PROMISE(
	needs(GIVEN(s, n) && length <= 512 && object(words, length))
	writes()
	gives(returned >= 0 && returned <= UINT8_MAX)
);
/* The same for a list which is a string */
#define find_word(s, n, name, words, missing) find_word_of(s, n, name, words, sizeof(words) - 1, missing)
uint32_t find_link(const Scene *s, const Node *n);
int find_transform(const Scene *s, const Node *n, int name, Transform *m);

/* Gradients, patterns and filters can link to others, and take over what they
 * don't say themselves. This is the next one, or NULL. */
enum { MOST_LINKS = 32 };
const Node *next_owner(Scene *s, const Node *n);
/* A length from the first of them that has a valid one. Coordinates of a
 * gradient are only from the same kind. */
void take_unit(Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v);
int take_word(Scene *s, const Node *n, int name, const char *words, int missing);

int find_view_box(const Scene *s, const Node *n, Box *box)
PROMISE(needs(GIVEN(s, n) && object(box, sizeof(Box))) writes(*box));
/* How the content of a view box gets into an area with this size */
Transform fit_view_box(const Scene *s, const Node *n, const Box *box, double width, double height)
PROMISE(needs(GIVEN(s, n) && object(box, sizeof(Box))) writes());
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

/* An empty layer. Returns whether to go on. */
int open_layer(Scene *s, Canvas *c, Area all);
/* Paint a shape on it. */
static inline void
paint_shape(Scene *s, Canvas *c, const Shape *shape, const Ink *ink)
{
	paint(c, &s->brush, shape, ink, &s->work);
	charge(s, 0);
}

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
int find_stroke(const Scene *s, const Place *p, Stroke *line, double *dashes);
/* How far this line reaches away from an outline, or 0 if it can't be seen */
double find_reach(const Scene *s, const Place *p);
/* Paint or measure an outline with everything that its style says. */
void draw_outline(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, const Node *shape);
void draw_markers(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, double width)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && object(object, sizeof(Box)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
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
void draw_inside(Scene *s, Target *t, const Transform *around, const Box *box, uint32_t number, const Place *place)
PROMISE(
	needs(SCENE(s) && object(around, sizeof(Transform)) && object(box, sizeof(Box)) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

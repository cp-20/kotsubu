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

/* What is in the memory for the last picture */
typedef struct {
	uint32_t node;              /* its element, or 0 */
	int across, down, area;     /* how many pixels there are, */
	int asked_across, asked_down;   /* and how many were useful then */
} Kept;

typedef struct {
	const Document *document;
	const Sheet *sheet;
	Brush brush;
	uint8_t *busy;              /* one for each node: whether it is being drawn */
	Pictures pictures;
	/* The rest changes while something is drawn. */
	int depth;                  /* how many nodes are busy */
	Work work;                  /* how much is left of MOST_WORK */
	int status;                 /* an HTTP status, or 0 while everything goes well */
	int contexts;               /* whether something can have the paint of what is around it, or -1 */
	int blends;                 /* whether something can be mixed with what is behind it, or -1 */
	Kept kept;
} Scene;

/* What a proof has to know about a scene to read its document, */
#define SOURCE(s) (object(s, sizeof(Scene)) && TREE((s)->document))
/* to enter elements, */
#define BUSY(s) (object((s)->busy, (s)->document->count) && (s)->depth >= 0 && (s)->depth <= MOST_DEPTH)
/* and to draw them. The brush belongs to needs_target(). */
#define SCENE(s) (SOURCE(s) && TABLE((s)->document) && SHEET((s)->sheet) && BUSY(s) && PICTURES(&(s)->pictures))
/* What changes while elements are drawn, besides the canvas for them */
#define WORKS(s) whole((s)->busy), CHANGES(s), CURVES, BRUSH_CHANGES(&(s)->brush), whole((s)->pictures.last)
#define CHANGES(s) bytes(&(s)->depth, sizeof(Scene) - offsetof(Scene, depth))

/* A paint, and what it depends on besides the box of what it fills */
typedef struct {
	Paint paint;
	Transform matrix;           /* from its user space to the picture */
	double width, height;       /* for percentages */
	Box object;                 /* around the shapes of its element */
} Origin;

/* What context-fill and context-stroke mean */
typedef struct {
	Origin fill, stroke;
} Context;

/* Where an element is, and what it takes over from those around it */
typedef struct {
	const Style *style;
	Transform matrix;           /* from its user space to the picture */
	double width, height;       /* of the closest svg or symbol, for percentages */
	double opacity;             /* It is only different from 1 for a single fill or line. */
	const Context *context;     /* or NULL if there is none */
} Place;

/* What a proof has to know about a place */
#define PLACE(p) (object(p, sizeof(Place)) && object((p)->style, sizeof(Style)) && \
	((p)->context == NULL || object((p)->context, sizeof(Context))))

/* What happens to an element: It is painted on a canvas, or measured. */
typedef struct {
	Canvas *canvas;             /* or NULL */
	int clip;                   /* Only the areas of its shapes matter. */
	int object_only;            /* No need to measure filters or markers. */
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
#define DRAWS(s, t) whole((s)->busy), CHANGES(s), CURVES, heap, \
	bytes(&(t)->object, 2 * sizeof(Box)); (t)->canvas != NULL: whole((s)->brush.cells); \
	(t)->canvas != NULL: whole((s)->brush.row); (t)->canvas != NULL: bytes(&(s)->brush.kept, sizeof(Edges)), (s)->brush.rows; (t)->canvas != NULL: whole((s)->pictures.last); \
	(t)->canvas != NULL && (t)->canvas->pixels != NULL: whole((t)->canvas->pixels)
/* The same for a function that draws on this canvas */
#define needs_canvas(s, c) needs(CANVAS(c)) needs(BRUSH_MEMORY(&(s)->brush))
#define PAINTS(s, c) WORKS(s); CANVAS_STATE(c)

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
PROMISE(needs(object(s, sizeof(Scene)) && status != 0) writes(s->status) gives(s->status != 0));
/* Pay for something, see work.h. Returns whether to go on. */
static inline int
charge(Scene *s, uint64_t price)
PROMISE(
	needs(object(s, sizeof(Scene)))
	writes(s->work, s->status)
	gives((returned != 0) == (s->status == 0) && (!returned || before(s->status) == 0))
)
{
	if (!spend(&s->work, price))
		fail(s, 413);
	return !s->status;
}

/* Pay for reading an attribute, if there is one. Elements with a style have paid for all of
 * theirs already. */
static inline int
charge_attribute(Scene *s, const Attribute *a)
PROMISE(
	needs(object(s, sizeof(Scene)) && (a == NULL || object(a, sizeof(Attribute))))
	writes(s->work, s->status)
	gives((returned != 0) == (s->status == 0) && (!returned || before(s->status) == 0))
)
{
	return charge(s, a ? (uint64_t) a->value.length * PRICE_CHARACTER : 0);
}

/* Draw the children of an element, or an element with a style and a place of
 * its own, including its opacity, clip path, mask and filter. */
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

void draw_element(Scene *s, Target *t, uint32_t number, const Place *outside)
PROMISE(
	needs(SCENE(s) && PLACE(outside))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
/* The first search leaves a yes or no. All other calls give the same answer. */
#define WORD_FOUND(place) (returned == (place) && (before(place) < 0 ? ((place) == 0 || (place) == 1) : (place) == before(place)))
/* Whether something can be mixed with what is behind it. Only style sheets and
 * style attributes can say that. */
int has_blends(Scene *s)
PROMISE(needs(SOURCE(s)) writes(s->blends) gives(WORD_FOUND(s->blends)));
/* Apply the transform of a style. */
void move_place(Place *p)
PROMISE(needs(object(p, sizeof(Place)) && object(p->style, sizeof(Style))) writes(p->matrix));
/* Whether everything is available that an element requires */
uint32_t choose_child(Scene *s, const Node *n)
PROMISE(needs(GIVEN(s, n)) writes(s->work, s->status));
int applies(Scene *s, const Node *n)
PROMISE(needs(SOURCE(s) && NODE(s->document, n)) writes(s->work, s->status));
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
uint32_t find_link(const Scene *s, const Node *n)
PROMISE(needs(GIVEN(s, n) && TABLE(s->document)) writes());

/* Gradients, patterns and filters can link to others, and take over what they
 * don't say themselves. This is the next one, or 0. */
enum { MOST_LINKS = 32 };
uint32_t next_owner(Scene *s, uint32_t number)
PROMISE(needs(SOURCE(s) && TABLE(s->document)) writes(s->work, s->status));
/* A length from the first of them that has a valid one. Coordinates of a
 * gradient are only from the same kind. */
void take_unit(Scene *s, const Place *p, uint32_t number, int name, int way, int box, double *v)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && object(p, sizeof(Place)) && object(p->style, sizeof(Style)) && object(v, sizeof(double)))
	writes(*v, s->work, s->status)
);
int take_word_of(Scene *s, uint32_t number, int name, const char *words, size_t length, int missing)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && length <= 512 && object(words, length))
	writes(s->work, s->status)
);
#define take_word(s, number, name, words, missing) take_word_of(s, number, name, words, sizeof(words) - 1, missing)

/* 1 for a box, 0 for no usable attribute, -1 for a zero side (don't draw). */
int find_view_box(const Scene *s, const Node *n, Box *box)
PROMISE(needs(GIVEN(s, n) && object(box, sizeof(Box))) writes(*box));
/* How the content of a view box gets into an area with this size */
Transform fit_view_box(const Scene *s, const Node *n, const Box *box, double width, double height)
PROMISE(needs(GIVEN(s, n) && object(box, sizeof(Box))) writes());
/* From a box with a size of 1 to this one */
Transform box_transform(const Box *b)
PROMISE(needs(object(b, sizeof(Box))) writes());
/* Returns whether there is an inverse. */
int invert(const Transform *m, Transform *inverse)
PROMISE(needs(object(m, sizeof(Transform)) && object(inverse, sizeof(Transform))) writes(*inverse));
static inline double
scale_across(const Transform *m)
PROMISE(needs(object(m, sizeof(Transform))) writes())
{
	return hypot(m->a, m->b);
}
static inline double
scale_down(const Transform *m)
PROMISE(needs(object(m, sizeof(Transform))) writes())
{
	return hypot(m->c, m->d);
}

/* ---- Paint ---- */

/* An empty layer. Returns whether to go on. */
int open_layer(Scene *s, Canvas *c, Area all)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(c, sizeof(Canvas)))
	writes(*c, s->work, s->status, heap)
	gives(CANVAS_PLACE(c) && CANVAS_MEMORY(c) && SAME_AREA(c->open, c->all))
	gives(!returned || (s->status == 0 && before(s->status) == 0))
	gives(!returned || (c->pixels && (SAME_AREA(c->all, all) || NO_AREA(all))))
);
/* Paint a shape on it. */
static inline void
paint_shape(Scene *s, Canvas *c, const Shape *shape, const Ink *ink)
PROMISE(
	needs(object(s, sizeof(Scene)) && SHAPE(shape) && INK(ink))
	needs_canvas(s, c)
	writes(s->work, s->status, BRUSH_CHANGES(&s->brush); CANVAS_STATE(c))
)
{
	paint(c, &s->brush, shape, ink, &s->work);
	charge(s, 0);
}

/* The context of what a `use` element or a marker draws, for an element with
 * this box around its shapes */
Context context_of(const Place *here, const Box *object)
PROMISE(needs(PLACE(here) && object(object, sizeof(Box))) writes());
/* Only one kind of an ink has memory of its own. */
#define INK_ONLY(i) (((i)->kind == INK_LINEAR || (i)->kind == INK_RADIAL || !(i)->shades) && ((i)->kind == INK_PICTURE || !(i)->pixels))
/* Prepare the ink for the inside or the line of an element with this box around
 * its shapes. Returns whether there is something to paint with. Free it with
 * close_ink(). */
int open_ink(Scene *s, const Place *here, const Box *object, int stroke, Ink *ink)
PROMISE(
	needs(SCENE(s) && PLACE(here) && object(object, sizeof(Box)) && object(ink, sizeof(Ink)))
	needs(BRUSH_MEMORY(&s->brush))
	writes(*ink, WORKS(s))
	gives(returned ? INK_MEMORY(ink) && INK_ONLY(ink) : !ink->shades && !ink->pixels)
	gives(s->depth == before(s->depth))
);
void close_ink(Ink *ink)
PROMISE(
	needs(object(ink, sizeof(Ink)) && BLOCK(ink->shades) && BLOCK(ink->pixels))
	writes(pointer(ink->shades), pointer(ink->pixels), heap)
	frees(ink->shades, ink->pixels)
	gives(!ink->shades && !ink->pixels)
);

/* ---- Shapes ---- */

static inline int
is_shape(int kind)
{
	return kind == E_RECT || kind == E_CIRCLE || kind == E_ELLIPSE || kind == E_LINE || kind == E_POLYLINE || kind == E_POLYGON ||
		kind == E_PATH;
}
/* Add the outline of a shape. Returns whether there is one. */
int outline_shape(const Scene *s, const Node *n, const Place *p, Outline *o)
PROMISE(
	needs(MEASURED(s, p, n) && NEW_OUTLINE(o))
	writes(*o, heap)
	gives(OUTLINE_MEMORY(o))
);
/* The line of a style. `dashes` gets MOST_DASHES values. Returns whether it
 * can be seen. */
int find_stroke(const Scene *s, const Place *p, Stroke *line, double *dashes)
PROMISE(
	needs(SOURCE(s) && object(p, sizeof(Place)) && object(p->style, sizeof(Style)))
	needs(object(line, sizeof(Stroke)) && object(dashes, sizeof(double) * MOST_DASHES))
	writes(*line, whole(dashes))
	gives(points(line->dashes, dashes) && line->count >= 0 && line->count <= MOST_DASHES)
);
/* How far this line reaches away from an outline, or 0 if it can't be seen */
double find_reach(const Scene *s, const Place *p)
PROMISE(needs(SOURCE(s) && object(p, sizeof(Place)) && object(p->style, sizeof(Style))) writes());
/* Paint or measure an outline with everything that its style says. */
void draw_outline(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, const Node *shape)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && PLACE(here) && object(object, sizeof(Box)) && (shape == NULL || NODE(s->document, shape)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
void draw_markers(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, double width)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && PLACE(here) && object(object, sizeof(Box)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
void draw_text(Scene *s, Target *t, uint32_t number, const Place *here)
PROMISE(
	needs(SCENE(s) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
void draw_image(Scene *s, Target *t, uint32_t number, const Place *here)
PROMISE(
	needs(SCENE(s) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);
/* Fit the picture that an element links to into a box, if there is one. */
void draw_picture(Scene *s, Target *t, uint32_t number, const Place *here, const Box *view)
PROMISE(
	needs(SCENE(s) && PLACE(here) && object(view, sizeof(Box)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

/* Draw an SVG file that is a part of this one: `fit` leads from the box `all` around it to the place `here`, where it covers `shown`. This is in svg.c. */
void draw_drawing(Scene *s, Target *t, const Embedded *e, const Place *here, const Transform *fit, const Box *all, const Box *shown)
PROMISE(
	needs(SCENE(s) && object(e, sizeof(Embedded)) && PLACE(here) && object(fit, sizeof(Transform)) && object(all, sizeof(Box)) && object(shown, sizeof(Box)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

/* ---- Clipping ---- */

/* Draw the children of an element, but only in a box of the space `around`. */
void draw_inside(Scene *s, Target *t, const Transform *around, const Box *box, uint32_t number, const Place *place)
PROMISE(
	needs(SCENE(s) && object(around, sizeof(Transform)) && object(box, sizeof(Box)) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

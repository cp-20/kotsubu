/* The filters of an element: a list of steps, and the pixels of them */
#pragma once
#include "scene.h"

enum { MOST_STEPS = 1 << 10 };
/* Steps which don't belong to an element. All others have its kind. */
enum { STEP_SOURCE = E_DOCUMENT, STEP_ALPHA = E_WORDS };

typedef struct {
	int kind;
	int reads[2];               /* the numbers of the earlier steps, or -1 */
	uint32_t node;              /* its element, or 0 */
	Range name;                 /* of the result, if it has one */
	int named;
	int linear;                 /* Its colors are in linear RGB, at this moment of the plan. */
	int black;                  /* Its only color is black. */
	int plain;                  /* It only reads alpha. */
	Box region;                 /* in user space */
	Area cell;                  /* the pixels of it, */
	Area limits;                /* and those which the filter can change */
	Area needed;                /* by later steps */
	Area area;                  /* the ones that are computed */
	int uses;                   /* how many steps still read it */
	int used;                   /* It is computed. */
	/* Its pixels are in the same memory as those of other steps, except for the
	 * first step and the last one. Those that aren't needed any more make room
	 * for later ones. */
	int size;                   /* how many pixels it has */
	int live;                   /* They are still needed. */
	int at;                     /* where they are, or -1 */
	int other;                  /* the same in the other color space, or -1 */
	uint8_t takes[2];           /* what it does with the pixels that it reads */
	uint8_t wants[2];           /* and whether it wants them in linear RGB */
	double x, y;                /* a deviation, a distance or a radius in pixels */
	int mode;                   /* one of BLEND_*, JOIN_* or EDGE_*, or whether pixels spread */
	int width, height;          /* of a matrix */
	int left, top;              /* the place of a pixel in it */
	uint32_t lamp;              /* the element with a light */
	float matrix[20];
	uint32_t color;             /* multiplied with alpha */
} Step;

/* The pixels as they are, or those in the other color space. The latter can
 * replace the former if nobody else reads them. */
enum { TAKE_SAME, TAKE_OTHER, TAKE_COPY, TAKE_CHANGED };

/* All pixels between the first step and the last one, at the same time */
enum { MOST_ROOM = 1 << 27 };


/* All filters of an element, one after another */
typedef struct {
	Step *steps;
	int most;                   /* There is memory for so many steps, */
	int count;                  /* and this is how many there are. */
	uint32_t *pixels;           /* of all steps between the first one and the last one, */
	int room;                   /* and how many there are */
	int failed;
	Transform matrix;           /* of the element. It only scales and moves. */
	double width, height;       /* for percentages */
	Box object;                 /* around the shapes of the element */
	Box region;                 /* what the filters can change, in user space */
} Filter;

/* What a proof has to know about it: while it is read, */
#define STEPS(f) ((f)->most >= 1 && (f)->most <= MOST_STEPS && (f)->count >= 0 && (f)->count <= (f)->most && object((f)->steps, sizeof(Step) * (size_t) (f)->most))
/* and when its pixels are computed */
#define PLANNED(f) ((f)->count >= 1 && STEPS(f) && (f)->room >= 0 && (f)->room <= MOST_ROOM && PIXELS((f)->pixels, (f)->room))

enum { FILTER_NONE, FILTER_READY, FILTER_BROKEN };
/* Read what the style of an element says. All that it paints is in the box
 * `drawn`. It isn't drawn at all if its filter is broken. Call close_filter()
 * in any case. */
int open_filter(Scene *s, Filter *f, const Place *here, const Box *object, const Box *drawn)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && PLACE(here) && object(object, sizeof(Box)) && object(drawn, sizeof(Box)))
	writes(*f, s->work, s->status, heap)
	gives(f->pixels == NULL && (returned != FILTER_READY || f->count >= 1))
	gives(f->steps == NULL ? f->count == 0 : STEPS(f))
);
void close_filter(Filter *f)
PROMISE(
	needs(object(f, sizeof(Filter)) && BLOCK(f->steps) && BLOCK(f->pixels))
	writes(*f, heap)
	frees(f->steps, f->pixels)
	gives(!f->steps && !f->pixels && !f->count)
);
/* Which pixels of the element are needed for those in an area of the result.
 * All of them are in the box `drawn`. */
Area plan_filter(Scene *s, Filter *f, const Box *drawn, Area wanted)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && f->count >= 1 && STEPS(f) && object(drawn, sizeof(Box)))
	writes(whole(f->steps), pointer(f->pixels), f->room, s->work, s->status, heap)
	gives(f->pixels == NULL ? s->status != 0 : f->room >= 0 && f->room <= MOST_ROOM && PIXELS(f->pixels, f->room))
);
/* Replace these pixels by the result. */
void run_filter(Scene *s, Filter *f, Canvas *layer)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && PLANNED(f) && CANVAS(layer))
	needs(layer->pixels != NULL && BRUSH_MEMORY(&s->brush))
	writes(*layer, WORKS(s); f->room >= 0: whole(f->pixels); CANVAS_STATE(layer))
	frees(layer->pixels)
	gives(CANVAS_PLACE(layer) && CANVAS_MEMORY(layer))
	gives(s->depth == before(s->depth))
);

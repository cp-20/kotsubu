/* What the properties of an element are after it has inherited those of its
 * parent. */
#pragma once
#include "sheet.h"

typedef struct {
	double value;               /* in the units of the element, or a part of 1 */
	int relative;               /* to the size of the closest svg or symbol */
} Length;

/* What an area is filled with */
enum { PAINT_NONE, PAINT_COLOR, PAINT_CURRENT, PAINT_CONTEXT_FILL, PAINT_CONTEXT_STROKE, PAINT_LINK };
typedef struct {
	uint8_t kind;
	uint8_t other;              /* the kind that replaces PAINT_LINK if there is no such element */
	uint32_t color;             /* a pixel with straight alpha, for PAINT_COLOR */
	uint32_t link;              /* the number of a node */
} Paint;

enum { CAP_BUTT, CAP_ROUND, CAP_SQUARE };
enum { JOIN_MITER, JOIN_CLIP, JOIN_ROUND, JOIN_BEVEL };
enum { ORDER_FILL, ORDER_STROKE, ORDER_MARKERS };
enum { ANCHOR_START, ANCHOR_MIDDLE, ANCHOR_END };
enum {
	BLEND_NORMAL, BLEND_MULTIPLY, BLEND_SCREEN, BLEND_OVERLAY, BLEND_DARKEN, BLEND_LIGHTEN, BLEND_DODGE, BLEND_BURN,
	BLEND_HARD_LIGHT, BLEND_SOFT_LIGHT, BLEND_DIFFERENCE, BLEND_EXCLUSION,
	BLEND_HUE, BLEND_SATURATION, BLEND_COLOR, BLEND_LUMINOSITY, BLEND_PLUS,
};
enum { UNDERLINE = 1, OVERLINE = 2, LINE_THROUGH = 4 };
/* Of a text, or of one next to another */
enum {
	BASELINE_AUTO, BASELINE_IDEOGRAPHIC, BASELINE_ALPHABETIC, BASELINE_HANGING, BASELINE_MATHEMATICAL, BASELINE_CENTRAL,
	BASELINE_MIDDLE, BASELINE_TEXT_AFTER, BASELINE_TEXT_BEFORE, BASELINE_AFTER, BASELINE_BEFORE, BASELINE_NORMAL,
};

typedef struct {
	/* Inherited from the parent */
	struct {
		double size;            /* of the font */
		uint32_t color;
		Paint fill, stroke;
		double fill_opacity, stroke_opacity;
		uint8_t fill_even_odd, clip_even_odd;
		uint8_t cap, join, order[3];
		uint8_t visible, crisp, crisp_text, sharp;  /* without smooth edges and images */
		uint8_t linear, linear_filter;      /* Colors are mixed in linear RGB. */
		double miter_limit;
		Length width, dash_offset;
		Range dashes;
		double dash_size;       /* the size of the font for them */
		uint32_t markers[3];    /* nodes for the start, the middle and the end */
		Length letter_spacing, word_spacing;
		uint8_t anchor, baseline, vertical, kerning;
		uint8_t decorated;      /* the lines along a text that this element or those around it have */
	} all;
	/* Only for the element itself */
	double opacity;
	uint32_t clip, mask;        /* nodes */
	Range filter;
	uint8_t hidden, flat;       /* It isn't drawn, or its transform leaves nothing of it. */
	uint8_t overflows, isolated, blend, by_alpha;
	uint8_t decoration, alignment;
	Range shift;                /* of the baseline */
	uint32_t stop, flood, light, background;    /* colors */
	double stop_opacity, flood_opacity;
	Transform transform;
	Length origin[2];
	uint8_t has_origin;
} Style;

extern const Style initial_style;

/* Find out the style of an element inside of one with the style `parent`. Its
 * numbers of nodes and its ranges can be anything, so node_at() and text_of()
 * check them. It takes some of the work that is `left`. */
void find_style(const Sheet *s, const Document *d, uint32_t number, const Style *parent, Style *style, Work *left)
PROMISE(
	needs(SHEET(s) && DOCUMENT(d) && object(parent, sizeof(Style)) && object(style, sizeof(Style)) && object(left, sizeof(Work)))
	writes(*style, *left)
);

/* One of the functions that `filter` can have, like blur(5px) */
enum {
	EFFECT_BLUR, EFFECT_SHADOW, EFFECT_TURN, EFFECT_BRIGHTNESS, EFFECT_CONTRAST, EFFECT_GRAY, EFFECT_INVERT, EFFECT_OPACITY,
	EFFECT_SATURATE, EFFECT_SEPIA,
};
typedef struct {
	int kind;
	double values[3];           /* A shadow has two distances and a deviation. */
	uint32_t color;             /* a pixel with straight alpha, for a shadow */
} Effect;
/* Returns whether there is a valid one. `s` is the style of the element. */
int read_effect(Text *t, const Style *s, Effect *e)
PROMISE(
	needs(TEXT(t) && object(s, sizeof(Style)) && object(e, sizeof(Effect)))
	writes(t->at, *e)
	gives(FINDS(t))
	gives(!returned || (e->kind >= EFFECT_BLUR && e->kind <= EFFECT_SEPIA))
);

/* The name in such a value, at the start of a text. Returns whether there is
 * one. */
int read_link(Text *t, Range *name)
PROMISE(
	needs(TEXT(t) && object(name, sizeof(Range)))
	writes(t->at, *name)
	gives(FINDS(t))
);
/* A number with a unit. `size` is the one of the font. */
int read_length(Text *t, double size, Length *l)
PROMISE(
	needs(TEXT(t) && object(l, sizeof(Length)))
	writes(t->at, *l)
	gives(FINDS(t))
);
/* Set *which to the position of a value in such a list as "butt round square",
 * if it is there. Returns whether it is. The list has n characters. */
int choose_from(const Document *d, Range value, const char *words, size_t n, uint8_t *which)
PROMISE(
	needs(TREE(d) && n <= 512 && object(words, n) && object(which, 1))
	writes(*which)
);
/* The same for a list which is a string or an array */
#define choose(d, value, words, which) choose_from(d, value, words, sizeof(words) - 1, which)
/* A number or a percentage as a part of 1. Returns whether it is valid. */
int read_part(const Document *d, Range value, double *part)
PROMISE(
	needs(TREE(d) && object(part, sizeof(double)))
	writes(*part)
);

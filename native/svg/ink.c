/* Colors, gradients and patterns as inks. */
#include "scene.h"
#include <stdlib.h>

enum { FALLBACK = -1 };

/* ---- Links to others of the same kind ---- */

static int
is_gradient(int kind)
{
	return kind == E_LINEAR_GRADIENT || kind == E_RADIAL_GRADIENT;
}

uint32_t
next_owner(Scene *s, uint32_t number)
{
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	const uint32_t link = find_link(s, n);
	const Node *next = node_at(d, link);
	charge(s, PRICE_LINK + (uint64_t) next->count * PRICE_NODE);
	return (is_gradient(n->kind) && is_gradient(next->kind)) || ((n->kind == E_PATTERN || n->kind == E_FILTER) && next->kind == n->kind) ? link : 0;
}

/* Go through an element and those that it links to. */
#define FOR_OWNERS(i, number, ...) for (int i = 0; number && i < MOST_LINKS; i++, number = next_owner(s, number)) \
	LOOP(writes(i, number, s->work, s->status, ##__VA_ARGS__) keeps(i >= 0 && i <= MOST_LINKS) lessens(MOST_LINKS - i))

void
take_unit(Scene *s, const Place *p, uint32_t number, int name, int way, int box, double *v)
{
	const int kind = node_at(s->document, number)->kind;
	FOR_OWNERS(i, number, *v) {
		const Node *n = node_at(s->document, number);
		if (n->kind == kind && find_unit(s, p, n, name, way, box, v))
			return;
	}
}

int
take_word_of(Scene *s, uint32_t number, int name, const char *words, size_t length, int missing)
{
	FOR_OWNERS(i, number) {
		const int word = find_word_of(s, node_at(s->document, number), name, words, length, UINT8_MAX);
		if (word != UINT8_MAX)
			return word;
	}
	return missing;
}

/* ---- Colors ---- */

void
close_ink(Ink *ink)
{
	free(ink->shades);
	free(ink->pixels);
	ink->shades = NULL;
	ink->pixels = NULL;
}

static int
fill_ink(Ink *ink, uint32_t color, double opacity)
{
	ink->kind = INK_COLOR;
	ink->color = with_opacity(color, opacity);
	return ink->color != 0;
}

/* Apply a transform to m. It turns around the origin that belongs to the same
 * element. */
static void
take_transform(Scene *s, const Place *p, uint32_t number, int name, Transform *m)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(p, sizeof(Place)) && object(m, sizeof(Transform)))
	writes(*m, s->work, s->status)
)
{
	TransformList own;
	Transform inverse;
	Style style;
	FOR_OWNERS(i, number, *m, own, inverse, style) {
		const Attribute *a = find_attribute(s->document, node_at(s->document, number), name);
		if (!a)
			continue;
		style_of(s, number, &style);
		Text t = text_of(s->document, a->value);
		if (!read_transform(&t, style.all.size, &own))
			continue;
		if (!invert(&own.matrix, &inverse))
			return;
		Place place = *p;
		place.style = &style;
		place.matrix = *m;
		style.transform = own;
		move_place(&place);
		*m = place.matrix;
		return;
	}
}

/* The one that has this attribute, or the first one */
static uint32_t
owner_of(Scene *s, uint32_t number, int name)
PROMISE(needs(SOURCE(s) && TABLE(s->document)) writes(s->work, s->status))
{
	const uint32_t first = number;
	FOR_OWNERS(i, number)
		if (find_attribute(s->document, node_at(s->document, number), name))
			return number;
	return first;
}

static int
take_view_box(Scene *s, uint32_t number, Box *view)
PROMISE(needs(SOURCE(s) && TABLE(s->document) && object(view, sizeof(Box))) writes(*view, s->work, s->status))
{
	FOR_OWNERS(i, number, *view) {
		const int found = find_view_box(s, node_at(s->document, number), view);
		if (found)
			return found;
	}
	return 0;
}

/* The same for elements inside of them: stops, or all of them if kind is 0.
 * Returns the number of the element which has some, or 0. */
static uint32_t
parent_of(Scene *s, uint32_t number, int kind)
PROMISE(needs(SOURCE(s) && TABLE(s->document)) writes(s->work, s->status))
{
	const Document *d = s->document;
	const int gradient = is_gradient(node_at(d, number)->kind);
	for (int i = 0; i < MOST_LINKS && number; i++)
	COUNTS(i, MOST_LINKS, number, s->work, s->status)
	{
		const Node *n = node_at(d, number);
		if (gradient ? !is_gradient(n->kind) : n->kind != E_PATTERN)
			break;
		for (uint32_t k = n->child; k && charge(s, PRICE_NODE); k = next_node(d, k))
		LOOP(writes(k, s->work, s->status) keeps(1) lessens(NODES_LEFT(k)))
			if (kind ? node_at(d, k)->kind == kind : node_at(d, k)->kind != E_WORDS)
				return number;
		number = find_link(s, n);
	}
	return 0;
}

/* Read the stops of a gradient. All of them are at the end if they are joined.
 * Returns NULL if there isn't enough memory. */
static Stop *
read_stops(Scene *s, uint32_t parent, int joined, int *count)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(count, sizeof(int)))
	writes(*count, s->work, s->status, heap)
	gives(*count >= 0 && *count <= MOST_STOPS && (returned == NULL ? *count == 0 : object(returned, sizeof(Stop) * *count)))
)
{
	const Document *d = s->document;
	Style outer, style;
	style_of(s, parent, &outer);
	int most = 0;
	*count = 0;
	for (uint32_t i = node_at(d, parent)->child; i && most < MOST_STOPS && charge(s, 2 * PRICE_NODE); i = next_node(d, i))
	LOOP(writes(i, most, s->work, s->status) keeps(most >= 0 && most <= MOST_STOPS) lessens(NODES_LEFT(i)))
		most += node_at(d, i)->kind == E_STOP;
	Stop *stops = malloc(sizeof(Stop) * (size_t) (most ? most : 1));
	if (!stops)
		return NULL;
	int used = 0;
	double last = 0;
	for (uint32_t i = node_at(d, parent)->child; i && used < most && !s->status; i = next_node(d, i))
	LOOP(writes(i, used, last, style, whole(stops), s->work, s->status) keeps(used >= 0 && used <= most) lessens(NODES_LEFT(i)))
	{
		if (node_at(d, i)->kind != E_STOP)
			continue;
		charge(s, PRICE_STOP);
		style_inside(s, i, &outer, &style);
		const Attribute *a = find_attribute(d, node_at(d, i), A_OFFSET);
		double offset = last;
		if (a)
			read_part(d, a->value, &offset);
		last = offset > last ? offset < 1 ? offset : 1 : last;
		stops[used++] = (Stop) { joined ? 1 : last, style.stop, style.stop_opacity };
	}
	*count = used;
	return stops;
}

/* Where a gradient begins and ends: the transform from its user space to a line
 * from 0 to 1, or to a circle around the origin. Returns whether there is one. */
static int
gradient_ends(Scene *s, const Place *place, uint32_t number, int box, Ink *ink, Transform *norm)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && object(place, sizeof(Place)) && object(place->style, sizeof(Style)))
	needs(object(ink, sizeof(Ink)) && object(norm, sizeof(Transform)))
	writes(ink->kind, ink->focus, ink->radius, *norm, s->work, s->status)
	gives(ink->kind == INK_LINEAR || ink->kind == INK_RADIAL)
)
{
	const double wide = box ? 1 : place->width, high = box ? 1 : place->height;
#define FIND(name, way, v) take_unit(s, place, number, name, way, box, v)
	if (node_at(s->document, number)->kind == E_LINEAR_GRADIENT) {
		double x1 = 0, y1 = 0, x2 = wide, y2 = 0;
		FIND(A_X1, ACROSS, &x1);
		FIND(A_Y1, DOWN, &y1);
		FIND(A_X2, ACROSS, &x2);
		FIND(A_Y2, DOWN, &y2);
		const double x = x2 - x1, y = y2 - y1, square = x * x + y * y;
		*norm = (Transform) { x / square, 0, y / square, 0, -(x1 * x + y1 * y) / square, 0 };
		ink->kind = INK_LINEAR;
		return square > 0;
	}
	double x = wide / 2, y = high / 2, r = (box ? 1 : length_in(place, (Length) { 1, 1 }, ALONG)) / 2, start = 0;
	FIND(A_CX, ACROSS, &x);
	FIND(A_CY, DOWN, &y);
	FIND(A_R, ALONG, &r);
	FIND(A_FR, ALONG, &start);
	Point focus = { x, y };
	FIND(A_FX, ACROSS, &focus.x);
	FIND(A_FY, DOWN, &focus.y);
	*norm = (Transform) { 1 / r, 0, 0, 1 / r, -x / r, -y / r };
	ink->focus = apply(norm, focus);
	ink->radius = start > 0 ? start / r : 0;
	ink->kind = INK_RADIAL;
	return r > 0;
#undef FIND
}

/* Mix the colors between the stops. Returns whether there is enough memory. */
static int
open_shades(Scene *s, const Stop *stops, int count, int linear, double opacity, Ink *ink)
PROMISE(
	needs(object(s, sizeof(Scene)) && count >= 1 && count <= MOST_STOPS && object(stops, sizeof(Stop) * count) && object(ink, sizeof(Ink)))
	writes(pointer(ink->shades), ink->count, s->status, CURVES, heap)
	gives(returned >= 0 && returned <= 1)
	gives(!returned || (ink->count >= 1 && ink->count <= MOST_SHADES * MOST_STOPS))
	gives(returned ? object(ink->shades, sizeof(Shade) * ink->count) : ink->shades == NULL)
)
{
	ink->shades = malloc(sizeof(Shade) * MOST_SHADES * (size_t) (count + 1));
	if (!ink->shades) {
		fail(s, 413);
		return 0;
	}
	ink->count = make_shades(ink->shades, stops, count, linear, opacity);
	return 1;
}

/* Prepare the ink from its stops. `norm` leads from the user space of the
 * gradient to its ends, or is NULL if there are none. */
static int
mix_stops(Scene *s, uint32_t number, const Transform *matrix, const Transform *norm, const Stop *stops, int count, int linear, double opacity, Ink *ink)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && object(matrix, sizeof(Transform)) && (norm == NULL || object(norm, sizeof(Transform))))
	needs(count >= 1 && count <= MOST_STOPS && object(stops, sizeof(Stop) * count) && object(ink, sizeof(Ink)))
	needs((ink->kind == INK_LINEAR || ink->kind == INK_RADIAL) && ink->shades == NULL && ink->pixels == NULL)
	writes(*ink, s->work, s->status, CURVES, heap)
	gives(returned >= 0 && returned <= 1 && (returned > 0 ? INK_MEMORY(ink) && INK_ONLY(ink) : !ink->shades && !ink->pixels))
)
{
	/* CBMC fails for a string which is only here and not in a variable. */
	static const char spreads[] = "pad reflect repeat";
	Transform inverse;
	if (count == 1 || !norm)
		return fill_ink(ink, stops[count - 1].color, stops[count - 1].opacity * opacity);
	if (!invert(matrix, &inverse))
		return 0;
	ink->place = combine(norm, &inverse);
	ink->spread = take_word(s, number, A_SPREAD_METHOD, spreads, SPREAD_PAD);
	return open_shades(s, stops, count, linear, opacity, ink);
}

/* Prepare the ink from the stops in `parent`. `box` is set if places are parts
 * of the box around what gets painted. */
static int
mix_gradient(Scene *s, uint32_t number, uint32_t parent, const Origin *from, int box, double opacity, Ink *ink)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(from, sizeof(Origin)))
	needs(object(ink, sizeof(Ink)) && ink->shades == NULL && ink->pixels == NULL)
	writes(*ink, s->work, s->status, CURVES, heap)
	gives(returned >= 0 && returned <= 1 && (returned > 0 ? INK_MEMORY(ink) && INK_ONLY(ink) : !ink->shades && !ink->pixels))
)
{
	Style style;
	style_of(s, number, &style);
	const Place place = { .style = &style, .matrix = from->matrix, .width = from->width, .height = from->height, .opacity = 1 };
	Transform norm, m = from->matrix;
	const int good = gradient_ends(s, &place, number, box, ink, &norm);
	if (box) {
		const Transform to_box = box_transform(&from->object);
		m = combine(&m, &to_box);
	}
	take_transform(s, &place, number, A_GRADIENT_TRANSFORM, &m);
	/* If it begins and ends with the same circle, all colors change there. */
	const int joined = ink->kind == INK_RADIAL && good && fabs(ink->radius - 1) < 1e-6 && hypot(ink->focus.x, ink->focus.y) < 1e-6;
	if (joined)
		ink->radius = 0;
	int count, found = 0;
	Stop *stops = read_stops(s, parent, joined, &count);
	if (count)
		found = mix_stops(s, number, &m, good ? &norm : NULL, stops, count, style.all.linear, opacity, ink);
	else
		fail(s, 413);
	free(stops);
	return found;
}

static int
open_gradient(Scene *s, uint32_t number, const Origin *from, double opacity, Ink *ink)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(from, sizeof(Origin)))
	needs(object(ink, sizeof(Ink)) && ink->shades == NULL && ink->pixels == NULL)
	writes(*ink, s->work, s->status, CURVES, heap)
	gives(returned >= FALLBACK && returned <= 1 && (returned > 0 ? INK_MEMORY(ink) && INK_ONLY(ink) : !ink->shades && !ink->pixels))
)
{
	static const char units[] = "objectBoundingBox userSpaceOnUse";
	const Box *object = &from->object;
	const uint32_t parent = parent_of(s, number, E_STOP);
	/* A gradient without stops is the same as none. */
	if (!parent)
		return 0;
	const int box = !take_word(s, number, A_GRADIENT_UNITS, units, 0);
	if (box && !(object->right > object->left && object->bottom > object->top))
		return FALLBACK;
	return mix_gradient(s, number, parent, from, box, opacity, ink);
}

static int
open_pattern(Scene *s, uint32_t number, const Origin *from, double opacity, Ink *ink)
PROMISE(
	needs(SCENE(s) && object(from, sizeof(Origin)) && object(ink, sizeof(Ink)) && ink->shades == NULL && ink->pixels == NULL)
	needs(BRUSH_MEMORY(&s->brush))
	writes(*ink, WORKS(s))
	gives(returned >= FALLBACK && returned <= 1 && (returned > 0 ? INK_MEMORY(ink) && INK_ONLY(ink) : !ink->shades && !ink->pixels))
	gives(s->depth == before(s->depth))
)
{
	const Box *object = &from->object;
	const uint32_t parent = parent_of(s, number, 0);
	if (!parent)
		return FALLBACK;
	const int box = !take_word(s, number, A_PATTERN_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	const int scaled = take_word(s, number, A_PATTERN_CONTENT_UNITS, "userSpaceOnUse objectBoundingBox", 0);
	const double wide = object->right - object->left, high = object->bottom - object->top;
	if ((box || scaled) && !(wide > 0 && high > 0))
		return FALLBACK;
	Style style;
	style_of(s, number, &style);
	Place place = { .style = &style, .matrix = from->matrix, .width = from->width, .height = from->height, .opacity = 1 };
	double x = 0, y = 0, w = 0, h = 0;
	take_unit(s, &place, number, A_X, ACROSS, box, &x);
	take_unit(s, &place, number, A_Y, DOWN, box, &y);
	take_unit(s, &place, number, A_WIDTH, ACROSS, box, &w);
	take_unit(s, &place, number, A_HEIGHT, DOWN, box, &h);
	if (box) {
		x = object->left + x * wide;
		y = object->top + y * high;
		w *= wide;
		h *= high;
	}
	if (!(w > 0 && h > 0))
		return FALLBACK;
	Box view;
	const int found = take_view_box(s, number, &view);
	if (found < 0)
		return 0;
	Transform m = from->matrix;
	take_transform(s, &place, number, A_PATTERN_TRANSFORM, &m);
	/* The tile gets about as many pixels as it covers. */
	double across = w * scale_across(&m), down = h * scale_down(&m);
	const double large = across * down / MOST_LAYER;
	if (large > 1) {
		across /= sqrt(large);
		down /= sqrt(large);
	}
	const int columns = limited(across + 0.5, MOST_SIDE), rows = limited(down + 0.5, MOST_SIDE);
	const Area all = { 0, 0, columns > 0 ? columns : 1, rows > 0 ? rows : 1 };
	const Transform moved = { w / all.right, 0, 0, h / all.bottom, x, y }, back = combine(&m, &moved);
	Canvas tile = { 0 };
	if (!invert(&back, &ink->place) || !open_layer(s, &tile, all)) {
		close_canvas(&tile);
		return 0;
	}
	place.matrix = (Transform) { all.right / w, 0, 0, all.bottom / h, 0, 0 };
	if (found) {
		const Transform fit = fit_view_box(s, node_at(s->document, owner_of(s, number, A_PRESERVE_ASPECT_RATIO)), &view, w, h);
		place.matrix = combine(&place.matrix, &fit);
		place.width = view.right - view.left;
		place.height = view.bottom - view.top;
	} else if (scaled) {
		place.matrix = combine(&place.matrix, &(Transform) { wide, 0, 0, high, 0, 0 });
	}
	style_of(s, parent, &style);
	Target t = { .canvas = &tile };
	draw_children(s, &t, parent, &place);
	ink->kind = INK_PICTURE;
	ink->pixels = tile.pixels;
	ink->width = all.right;
	ink->height = all.bottom;
	ink->area = tile.count;
	ink->smooth = SMOOTH_CUBIC;
	ink->repeats = 1;
	ink->opacity = opacity;
	return 1;
}

/* Where a paint of an element comes from. Nothing in it depends on the style
 * of the element, or on its context. */
static Origin
origin_of(const Paint *p, const Place *here, const Box *object)
{
	const Context *c = here->context;
	if (p->kind == PAINT_CONTEXT_FILL || p->kind == PAINT_CONTEXT_STROKE)
		return !c ? (Origin) { .paint.kind = PAINT_NONE } : p->kind == PAINT_CONTEXT_FILL ? c->fill : c->stroke;
	Origin from = { .paint = *p, .matrix = here->matrix, .width = here->width, .height = here->height, .object = *object };
	if (p->kind == PAINT_CURRENT || p->other == PAINT_CURRENT)
		from.paint.color = here->style->all.color;
	if (p->kind == PAINT_CURRENT)
		from.paint.kind = PAINT_COLOR;
	return from;
}

Context
context_of(const Place *here, const Box *object)
{
	const Style *style = here->style;
	return (Context) { origin_of(&style->all.fill, here, object), origin_of(&style->all.stroke, here, object) };
}

int
open_ink(Scene *s, const Place *here, const Box *object, int stroke, Ink *ink)
{
	const Style *style = here->style;
	const Paint *p = stroke ? &style->all.stroke : &style->all.fill;
	const double opacity = (stroke ? style->all.stroke_opacity : style->all.fill_opacity) * here->opacity;
	*ink = (Ink) { .opacity = opacity };
	if (p->kind == PAINT_COLOR)
		return fill_ink(ink, p->color, opacity);
	const Origin from = origin_of(p, here, object);
	const Paint *paint = &from.paint;
	int found = FALLBACK;
	if (paint->kind == PAINT_LINK && paint->link) {
		const int kind = node_at(s->document, paint->link)->kind;
		if ((is_gradient(kind) || kind == E_PATTERN) && enter(s, paint->link)) {
			found = is_gradient(kind) ? open_gradient(s, paint->link, &from, opacity, ink) : open_pattern(s, paint->link, &from, opacity, ink);
			leave(s, paint->link);
		}
	}
	if (found != FALLBACK)
		return found;
	/* The color for when there is no such element, or that isn't one */
	const int kind = paint->kind == PAINT_LINK ? paint->other : paint->kind;
	return (kind == PAINT_COLOR || kind == PAINT_CURRENT) && fill_ink(ink, paint->color, opacity);
}

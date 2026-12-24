/* Colors, gradients and patterns as inks. */
#include "scene.h"
#include <stdlib.h>

enum { MOST_LINKS = 32, FALLBACK = -1 };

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

static int
is_gradient(int kind)
{
	return kind == E_LINEAR_GRADIENT || kind == E_RADIAL_GRADIENT;
}

/* Gradients and patterns can link to others, and take over what they don't say
 * themselves. Returns the next one, or NULL. */
static const Node *
next_owner(const Scene *s, const Node *n)
{
	const Node *next = node_at(s->document, find_link(s, n));
	return (is_gradient(n->kind) && is_gradient(next->kind)) || (n->kind == E_PATTERN && next->kind == E_PATTERN) ? next : NULL;
}

/* A length from the first of them that has a valid one. Coordinates of a
 * gradient are only from the same kind. */
static void
take_unit(const Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v)
{
	const int kind = n->kind;
	for (int i = 0; n && i < MOST_LINKS; i++, n = next_owner(s, n))
		if (n->kind == kind && find_unit(s, p, n, name, way, box, v))
			return;
}

static int
take_word(const Scene *s, const Node *n, int name, const char *words, int missing)
{
	for (int i = 0; n && i < MOST_LINKS; i++, n = next_owner(s, n)) {
		const int word = find_word(s, n, name, words, UINT8_MAX);
		if (word != UINT8_MAX)
			return word;
	}
	return missing;
}

/* Apply a transform to m. It turns around the origin that belongs to the same
 * element. */
static void
take_transform(const Scene *s, const Place *p, const Node *n, int name, Transform *m)
{
	for (int i = 0; n && i < MOST_LINKS; i++, n = next_owner(s, n)) {
		Transform own, inverse;
		if (!find_transform(s, n, name, &own))
			continue;
		if (!invert(&own, &inverse))
			return;
		Style style;
		style_of(s, (uint32_t) (n - s->document->nodes), &style);
		Place place = *p;
		place.style = &style;
		place.matrix = *m;
		style.transform = own;
		move_place(&place);
		*m = place.matrix;
		return;
	}
}

static const Node *
owner_of(const Scene *s, const Node *n, int name)
{
	const Node *now = n;
	for (int i = 0; now && i < MOST_LINKS; i++, now = next_owner(s, now))
		if (find_attribute(s->document, now, name))
			return now;
	return n;
}

static int
take_view_box(const Scene *s, const Node *n, Box *view)
{
	for (int i = 0; n && i < MOST_LINKS; i++, n = next_owner(s, n))
		if (find_view_box(s, n, view))
			return 1;
	return 0;
}

/* The same for elements inside of them: stops, or all of them if kind is 0.
 * Returns the number of the element which has some, or 0. */
static uint32_t
parent_of(const Scene *s, uint32_t number, int kind)
{
	const Document *d = s->document;
	const int gradient = is_gradient(node_at(d, number)->kind);
	for (int i = 0; i < MOST_LINKS && number; i++) {
		const Node *n = node_at(d, number);
		if (gradient ? !is_gradient(n->kind) : n->kind != E_PATTERN)
			break;
		for (uint32_t k = n->child; k; k = node_at(d, k)->next)
			if (kind ? node_at(d, k)->kind == kind : node_at(d, k)->kind != E_WORDS)
				return number;
		number = find_link(s, n);
	}
	return 0;
}

/* Read the stops of a gradient. Returns how many there are, or -1 if there
 * isn't enough memory. */
static int
read_stops(Scene *s, uint32_t parent, Stop **stops)
{
	const Document *d = s->document;
	Style outer, style;
	style_of(s, parent, &outer);
	int count = 0;
	for (uint32_t i = node_at(d, parent)->child; i; i = node_at(d, i)->next)
		count += node_at(d, i)->kind == E_STOP;
	*stops = malloc(sizeof(Stop) * (size_t) (count ? count : 1));
	if (!*stops)
		return -1;
	int used = 0;
	double last = 0;
	for (uint32_t i = node_at(d, parent)->child; i && used < count; i = node_at(d, i)->next) {
		if (node_at(d, i)->kind != E_STOP)
			continue;
		find_style(s->sheet, d, i, &outer, &style);
		const Attribute *a = find_attribute(d, node_at(d, i), A_OFFSET);
		double offset = last;
		if (a)
			read_part(d, a->value, &offset);
		last = offset > last ? offset < 1 ? offset : 1 : last;
		(*stops)[used++] = (Stop) { last, style.stop, style.stop_opacity };
	}
	return used;
}

static int
open_gradient(Scene *s, uint32_t number, const Place *here, const Box *object, double opacity, Ink *ink)
{
	const Node *n = node_at(s->document, number);
	const uint32_t parent = parent_of(s, number, E_STOP);
	if (!parent)
		return FALLBACK;
	const int box = !take_word(s, n, A_GRADIENT_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	const double w = object->right - object->left, h = object->bottom - object->top;
	if (box && !(w > 0 && h > 0))
		return FALLBACK;
	Stop *stops;
	const int count = read_stops(s, parent, &stops);
	if (count < 0) {
		fail(s, 413);
		return 0;
	}
	Style style;
	style_of(s, number, &style);
	Place place = *here;
	place.style = &style;
	const double wide = box ? 1 : place.width, high = box ? 1 : place.height, diagonal = length_in(&place, (Length) { 1, 1 }, ALONG);
#define FIND(name, way, v) take_unit(s, &place, n, name, way, box, v)
	/* From the gradient to a line from 0 to 1, or a circle around the origin */
	Transform norm;
	int flat;
	if (n->kind == E_LINEAR_GRADIENT) {
		double x1 = 0, y1 = 0, x2 = wide, y2 = 0;
		FIND(A_X1, ACROSS, &x1);
		FIND(A_Y1, DOWN, &y1);
		FIND(A_X2, ACROSS, &x2);
		FIND(A_Y2, DOWN, &y2);
		const double x = x2 - x1, y = y2 - y1, square = x * x + y * y;
		flat = !(square > 0);
		norm = (Transform) { x / square, 0, y / square, 0, -(x1 * x + y1 * y) / square, 0 };
		ink->kind = INK_LINEAR;
	} else {
		double x = wide / 2, y = high / 2, r = (box ? 1 : diagonal) / 2, start = 0;
		FIND(A_CX, ACROSS, &x);
		FIND(A_CY, DOWN, &y);
		FIND(A_R, ALONG, &r);
		FIND(A_FR, ALONG, &start);
		ink->focus = (Point) { x, y };
		FIND(A_FX, ACROSS, &ink->focus.x);
		FIND(A_FY, DOWN, &ink->focus.y);
		flat = !(r > 0);
		norm = (Transform) { 1 / r, 0, 0, 1 / r, -x / r, -y / r };
		ink->focus = apply(&norm, ink->focus);
		ink->radius = start > 0 ? start / r : 0;
		ink->kind = INK_RADIAL;
	}
#undef FIND
	Transform m = here->matrix, inverse;
	if (box) {
		const Transform to_box = box_transform(object);
		m = combine(&m, &to_box);
	}
	take_transform(s, &place, n, A_GRADIENT_TRANSFORM, &m);
	if (n->kind == E_RADIAL_GRADIENT && !flat && fabs(ink->radius - 1) < 1e-6 && hypot(ink->focus.x, ink->focus.y) < 1e-6) {
		/* The colors change at once on the way out. */
		for (int i = 0; i < count; i++)
			stops[i].offset = 1;
		ink->radius = 0;
	}
	int found = 0;
	if (count == 1 || flat) {
		found = fill_ink(ink, stops[count - 1].color, stops[count - 1].opacity * opacity);
	} else if (invert(&m, &inverse)) {
		ink->place = combine(&norm, &inverse);
		ink->spread = take_word(s, n, A_SPREAD_METHOD, "pad reflect repeat", SPREAD_PAD);
		ink->shades = malloc(sizeof(Shade) * MOST_SHADES * (size_t) (count + 1));
		if (ink->shades) {
			ink->count = make_shades(ink->shades, stops, count, style.all.linear, opacity);
			found = 1;
		} else {
			fail(s, 413);
		}
	}
	free(stops);
	return found;
}

static int
open_pattern(Scene *s, uint32_t number, const Place *here, const Box *object, double opacity, Ink *ink)
{
	const Node *n = node_at(s->document, number);
	const uint32_t parent = parent_of(s, number, 0);
	if (!parent)
		return FALLBACK;
	const int box = !take_word(s, n, A_PATTERN_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	const int scaled = take_word(s, n, A_PATTERN_CONTENT_UNITS, "userSpaceOnUse objectBoundingBox", 0);
	const double wide = object->right - object->left, high = object->bottom - object->top;
	if ((box || scaled) && !(wide > 0 && high > 0))
		return FALLBACK;
	Style style;
	style_of(s, number, &style);
	Place place = *here;
	place.style = &style;
	place.opacity = 1;
	place.context = NULL;
	double x = 0, y = 0, w = 0, h = 0;
	take_unit(s, &place, n, A_X, ACROSS, box, &x);
	take_unit(s, &place, n, A_Y, DOWN, box, &y);
	take_unit(s, &place, n, A_WIDTH, ACROSS, box, &w);
	take_unit(s, &place, n, A_HEIGHT, DOWN, box, &h);
	if (box) {
		x = object->left + x * wide;
		y = object->top + y * high;
		w *= wide;
		h *= high;
	}
	if (!(w > 0 && h > 0))
		return FALLBACK;
	Transform m = here->matrix;
	take_transform(s, &place, n, A_PATTERN_TRANSFORM, &m);
	/* The tile gets about as many pixels as it covers. */
	double across = w * scale_across(&m), down = h * scale_down(&m);
	const double large = across * down / MOST_CANVAS;
	if (large > 1) {
		across /= sqrt(large);
		down /= sqrt(large);
	}
	const int columns = limited(across + 0.5, MOST_SIDE), rows = limited(down + 0.5, MOST_SIDE);
	const Area all = { 0, 0, columns > 0 ? columns : 1, rows > 0 ? rows : 1 };
	const Transform moved = { w / all.right, 0, 0, h / all.bottom, x, y }, back = combine(&m, &moved);
	Canvas tile = { 0 };
	if (!invert(&back, &ink->place) || !open_canvas(&tile, all)) {
		close_canvas(&tile);
		return 0;
	}
	Box view;
	place.matrix = (Transform) { all.right / w, 0, 0, all.bottom / h, 0, 0 };
	if (take_view_box(s, n, &view)) {
		const Transform fit = fit_view_box(s, owner_of(s, n, A_PRESERVE_ASPECT_RATIO), &view, w, h);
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
	ink->smooth = SMOOTH_CUBIC;
	ink->repeats = 1;
	ink->opacity = opacity;
	return 1;
}

int
open_ink(Scene *s, const Paint *p, const Place *here, const Box *object, double opacity, Ink *ink)
{
	*ink = (Ink) { .opacity = opacity };
	switch (p->kind) {
	case PAINT_COLOR:
		return fill_ink(ink, p->color, opacity);
	case PAINT_CURRENT:
		return fill_ink(ink, here->style->all.color, opacity);
	case PAINT_CONTEXT_FILL:
	case PAINT_CONTEXT_STROKE: {
		const Context *c = here->context;
		if (!c)
			return 0;
		const Paint *paint = p->kind == PAINT_CONTEXT_FILL ? &c->place.style->all.fill : &c->place.style->all.stroke;
		const Box box = paint->kind == PAINT_LINK ? context_box(s, c) : nowhere;
		return open_ink(s, paint, &c->place, &box, opacity, ink);
	}
	case PAINT_LINK: {
		const int kind = node_at(s->document, p->link)->kind;
		int found = FALLBACK;
		if (p->link && !is_gradient(kind) && kind != E_PATTERN)
			return 0;
		if (p->link && enter(s, p->link)) {
			found = is_gradient(kind) ? open_gradient(s, p->link, here, object, opacity, ink) :
				open_pattern(s, p->link, here, object, opacity, ink);
			leave(s, p->link);
		}
		if (found != FALLBACK)
			return found;
		const Paint other = { .kind = p->other, .color = p->color };
		return other.kind != PAINT_LINK && open_ink(s, &other, here, object, opacity, ink);
	}
	default:
		return 0;
	}
}

#include <stdlib.h>
#include <string.h>
#include "../options.h"
#include "scene.h"
#define DRAWING_VARIABLES , CURVES
#include "svg.h"

enum { MOST_PIXELS = 2 << 20 };

/* A length of the root element, or `missing`. Percentages are of `whole`. */
static double
size_of(const Scene *s, const Node *root, const Style *style, int name, double whole, int *given)
PROMISE(needs(GIVEN(s, root) && object(style, sizeof(Style)) && object(given, sizeof(int))) writes(*given))
{
	const Attribute *a = find_attribute(s->document, root, name);
	Length l;
	*given = 0;
	if (a) {
		Text t = text_of(s->document, a->value);
		*given = read_length(&t, style->all.size, &l) && at_end(&t);
	}
	if (!*given)
		return whole;
	/* 2 means a percentage. */
	*given += l.relative != 0;
	return l.relative ? l.value * whole : l.value;
}

/* Scale a picture to a box. Returns whether its size is allowed. */
static int
fit_size(Drawing *g, double w, double h, int x, int y, int scalable)
PROMISE(
	needs(object(g, sizeof(Drawing)))
	writes(g->width, g->height)
	gives(!returned || (g->width >= 1 && g->width <= MOST_SIDE && g->height >= 1 && g->height <= MOST_SIDE))
)
{
	double scale = scalable && (x || y) ? HUGE_VAL : 1;
	if (x)
		scale = fmin(scale, x / w);
	if (y)
		scale = fmin(scale, y / h);
	const int width = limited(w * scale + 1e-8, MOST_SIDE + 1), height = limited(h * scale + 1e-8, MOST_SIDE + 1);
	g->width = width > 0 ? width : 1;
	g->height = height > 0 ? height : 1;
	if (g->width <= MOST_SIDE && g->height <= MOST_SIDE)
		return 1;
	g->width = g->height = 0;
	return 0;
}

/* The same if the picture has to fill a box of x × y: then it's only the part with that shape, see ../cut.h. Afterwards, *w and *h are the sides of that
 * part, and *left and *top say where it begins. */
static int
fit_part(Drawing *g, double *w, double *h, double *left, double *top, int x, int y, int scalable)
{
	const double across = BOUND_IN(x), down = BOUND_IN(y), part_w = fmin(*w, *h * across / down), part_h = fmin(*h, *w * down / across);
	*left = (*w - part_w) * (POINT_IN(x) - 1) / 65536;
	*top = (*h - part_h) * (POINT_IN(y) - 1) / 65536;
	*w = part_w;
	*h = part_h;
	const double scale = scalable ? across / part_w : fmin(1, across / part_w);
	const int width = limited(part_w * scale + 0.5, MOST_SIDE), height = limited(part_h * scale + 0.5, MOST_SIDE);
	g->width = width > 0 ? width : 1;
	g->height = height > 0 ? height : 1;
	return 1;
}

/* Draw everything, or measure it, if nothing went wrong before. */
static void
draw_all(Scene *s, Target *t, uint32_t root, const Place *place)
PROMISE(
	needs(SCENE(s) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	if (enter(s, root)) {
		draw_group(s, t, root, place);
		leave(s, root);
	}
}

/* Get the pixels of the picture. The place leads to them, and `view` is what
 * the picture shows. */
static void
paint_root(Scene *s, Drawing *g, uint32_t root, const Place *place, const Box *view, int visible)
PROMISE(
	needs(SCENE(s) && object(g, sizeof(Drawing)) && g->width >= 1 && g->width <= MOST_SIDE && g->height >= 1 && g->height <= MOST_SIDE)
	needs(PLACE(place) && object(view, sizeof(Box)) && g->pixels == NULL)
	writes(pointer(g->pixels), g->status, g->rows, s->brush, whole(s->busy), CHANGES(s), CURVES, heap, whole(s->pictures.last))
	gives(DRAWN(g))
)
{
	Canvas canvas = { 0 };
	const uint32_t background = place->style->background;
	g->status = 413;
	/* The pixel budget limits painting. Measuring the same box needs no canvas. */
	if (g->width * g->height > MOST_PIXELS)
		return;
	if (open_brush(&s->brush, g->width, g->height) && open_canvas(&canvas, (Area) { 0, 0, g->width, g->height })) {
		Target t = { .canvas = &canvas };
		if (background && visible) {
			Outline edge = { 0 };
			outline_box(&edge, view->left, view->top, view->right - view->left, view->bottom - view->top, 0, 0);
			paint_shape(s, &canvas, &(Shape) { .outline = &edge, .place = place->matrix },
				&(Ink) { .kind = INK_COLOR, .color = with_opacity(background, 1) });
			close_outline(&edge);
		}
		if (visible)
			draw_all(s, &t, root, place);
		g->status = s->status;
	}
	/* A canvas always has these sides, but its proofs only know the number of pixels. */
	if (g->status || (uint32_t) canvas.count != product(g->width, g->height)) {
		close_canvas(&canvas);
	} else {
		make_straight(canvas.pixels, (size_t) canvas.count);
		g->pixels = canvas.pixels;
	}
	g->rows = s->brush.rows;
	close_brush(&s->brush);
}

/* Where the content of the root element is, in an area with this size */
static Place
place_root(Scene *s, const Node *n, Style *style, const Box *view, double w, double h)
PROMISE(needs(GIVEN(s, n) && object(style, sizeof(Style)) && object(view, sizeof(Box))) writes(*style))
{
	Place place = { .style = style, .width = w, .height = h, .opacity = 1, .matrix = unchanged };
	/* The root element turns around its middle. */
	if (!style->has_origin) {
		style->origin[0] = style->origin[1] = (Length) { 0.5, 1 };
		style->has_origin = 1;
	}
	move_place(&place);
	const Transform fit = fit_view_box(s, n, view, w, h);
	place.matrix = combine(&place.matrix, &fit);
	place.width = view->right - view->left;
	place.height = view->bottom - view->top;
	return place;
}

/* ---- SVG files inside of this one ---- */

/* One that is open. Nothing in it knows the document around it: neither ids nor styles. */
typedef struct {
	Document document;
	Sheet sheet;
	Scene scene;
	Style style;                /* of its root element */
} Inner;

static void
close_inner(Inner *in)
{
	if (!in)
		return;
	close_pictures(&in->scene.pictures);
	free(in->scene.busy);
	close_sheet(&in->sheet);
	close_document(&in->document);
	free(in);
}

/* Returns NULL if it can't be drawn. `status` says why. Close it with close_inner(). */
static Inner *
open_inner(const uint8_t *file, size_t length, Work *left, int *status)
{
	*status = 413;
	Inner *const in = spend(left, PRICE_DRAWING + length * PRICE_CHARACTER) ? calloc(1, sizeof(*in)) : NULL;
	char *const text = in ? malloc(length ? length : 1) : NULL;
	if (!text) {
		free(in);
		return NULL;
	}
	memcpy(text, file, length);
	*status = open_document(&in->document, text, length);
	if (*status) {
		free(in);
		return NULL;
	}
	in->scene = (Scene) { .document = &in->document, .sheet = &in->sheet, .busy = calloc(in->document.count, 1), .work = *left, .contexts = -1, .blends = -1 };
	if (open_sheet(&in->sheet, &in->document) && in->scene.busy)
		style_inside(&in->scene, node_at(&in->document, 0)->child, &initial_style, &in->style);
	else
		in->scene.status = 413;
	*left = in->scene.work;
	*status = in->scene.status;
	if (*status) {
		close_inner(in);
		return NULL;
	}
	return in;
}

int
drawing_size(const uint8_t *file, size_t length, double *wide, double *high, Work *left)
{
	int status, across, down;
	Inner *const in = open_inner(file, length, left, &status);
	if (!in)
		return 0;
	const Node *const n = node_at(&in->document, node_at(&in->document, 0)->child);
	Box view;
	const int has_view = find_view_box(&in->scene, n, &view) > 0;
	double w = size_of(&in->scene, n, &in->style, A_WIDTH, 0, &across), h = size_of(&in->scene, n, &in->style, A_HEIGHT, 0, &down);
	/* A percentage is the same as no size. The other side then follows from the shape. */
	const double ratio = has_view ? (view.right - view.left) / (view.bottom - view.top) : 0;
	w = across == 1 ? w : 0;
	h = down == 1 ? h : 0;
	if (has_view && across != 1)
		w = down == 1 ? h * ratio : view.right - view.left;
	if (has_view && down != 1)
		h = w / ratio;
	close_inner(in);
	*wide = w;
	*high = h;
	return (across != 1 || w > 0) && (down != 1 || h > 0) && w < 1e30 && h < 1e30;
}

APART void
draw_drawing(Scene *s, Target *t, const Embedded *e, const Place *here, const Transform *fit, const Box *all, const Box *shown)
{
	int status = 413;
	Inner *const in = e->at <= s->pictures.length && e->length <= s->pictures.length - e->at ? open_inner(s->pictures.files + e->at, e->length, &s->work, &status) : NULL;
	charge(s, 0);
	if (!in) {
		if (status == 413)
			fail(s, 413);
		return;
	}
	Scene *const inner = &in->scene;
	const uint32_t root = node_at(&in->document, 0)->child;
	const Node *const n = node_at(&in->document, root);
	Box view;
	const int found = find_view_box(inner, n, &view);
	if (!found)
		view = *all;
	if (found >= 0 && !in->style.hidden && !in->style.flat && applies(inner, n) && open_pictures(&inner->pictures, &in->document, &inner->work)) {
		Place place = place_root(inner, n, &in->style, &view, all->right, all->bottom);
		const Transform around = combine(&here->matrix, fit);
		place.matrix = combine(&around, &place.matrix);
		/* It can't be mixed with what is behind it. */
		in->style.isolated |= has_blends(inner);
		inner->depth = s->depth;
		inner->brush = s->brush;
		if (enter(inner, root)) {
			draw_inside(inner, t, &here->matrix, shown, root, &place);
			leave(inner, root);
		}
		s->brush = inner->brush;
	}
	s->work = inner->work;
	if (inner->status)
		fail(s, inner->status);
	close_inner(in);
}

/* ---- Text in HTML ---- */

/* Whether an element with such text is hidden itself. Browsers show nothing without a size, unless the text may leave its box. A size can also be in a style. */
static int
hides_html(Scene *s, const Node *n, const Style *style)
PROMISE(needs(GIVEN(s, n) && object(style, sizeof(Style))) writes())
{
	int wide, high;
	const double w = size_of(s, n, style, A_WIDTH, 1, &wide), h = size_of(s, n, style, A_HEIGHT, 1, &high);
	const Attribute *const needs = find_attribute(s->document, n, A_REQUIRED_EXTENSIONS);
	return (!style->overflows && !(w > 0 && h > 0)) || (needs && !range_is(s->document, needs->value, "http://www.w3.org/1999/xhtml"));
}

/* Whether the text in this element is visible. That depends on everything around it. */
static int
is_shown(Scene *s, uint32_t number)
PROMISE(needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet)) writes(s->work, s->status))
{
	const Document *const d = s->document;
	const int foreign = node_at(d, number)->kind == E_FOREIGN_OBJECT;
	uint32_t path[MOST_DEPTH];
	int count = 0;
	for (uint32_t i = number, inside = 0; i; inside = i, i = outer_node(d, i))
	LOOP(writes(i, inside, count, whole(path), s->work, s->status) keeps(count >= 0 && count <= MOST_DEPTH) lessens(i))
	{
		const Node *const n = node_at(d, i);
		if (count == MOST_DEPTH || !charge(s, PRICE_NODE))
			return 1;
		path[count++] = i;
		if (!inside)
			continue;
		if (n->kind == E_SWITCH) {
			/* Another text can take its place. */
			const uint32_t chosen = choose_child(s, n);
			if (chosen ? chosen != inside : node_at(d, inside)->kind != E_FOREIGN_OBJECT)
				return 0;
		} else if (foreign && n->kind != E_G && n->kind != E_A && n->kind != E_SVG) {
			/* Browsers don't draw it through links. */
			return 0;
		}
	}
	Style outside = initial_style;
	while (count > 0)
	LOOP(writes(count, outside, s->work, s->status) keeps(count >= 0 && count <= MOST_DEPTH) lessens(count))
	{
		const uint32_t i = path[--count];
		const Node *const n = node_at(d, i);
		Style style;
		style_inside(s, i, &outside, &style);
		if (style.hidden || style.opacity == 0 || (i == number && !style.all.visible) || (i == number && foreign ? hides_html(s, n, &style) : !applies(s, n)))
			return 0;
		outside = style;
	}
	return 1;
}

int
shows_html(const Document *d, Work *left)
{
	Sheet sheet = { 0 };
	Scene s = { .document = d, .sheet = &sheet, .work = *left, .contexts = -1, .blends = -1 };
	int shown = open_sheet(&sheet, d) ? 0 : -1;
	for (uint32_t i = 1; i < d->count && !shown && !s.status; i++)
	LOOP(writes(i, shown, s.work, s.status) keeps(i >= 1 && i <= d->count) lessens(d->count - i))
		if (node_at(d, i)->html)
			shown = is_shown(&s, i);
	close_sheet(&sheet);
	*left = s.work;
	return s.status ? -1 : shown;
}

/* ---- The whole file ---- */

static void
draw_root(Scene *s, Drawing *g, int x, int y, int needed)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && BUSY(s) && object(g, sizeof(Drawing)) && g->pixels == NULL)
	needs(!s->pictures.all && !s->pictures.files && !s->pictures.last)
	writes(pointer(g->pixels), g->status, g->rows, g->width, g->height, g->original_width, g->original_height, s->brush, s->pictures, whole(s->busy), CHANGES(s), CURVES, heap)
	gives(DRAWN(g))
)
{
	const Document *d = s->document;
	const uint32_t root = node_at(d, 0)->child;
	const Node *n = node_at(d, root);
	Style style;
	style_inside(s, root, &initial_style, &style);
	Box view;
	const int found = find_view_box(s, n, &view), has_view = found > 0;
	int wide, high;
	double w = size_of(s, n, &style, A_WIDTH, has_view ? view.right - view.left : 100, &wide);
	double h = size_of(s, n, &style, A_HEIGHT, has_view ? view.bottom - view.top : 100, &high);
	if (has_view && wide && !high)
		h = (view.bottom - view.top) * w / (view.right - view.left);
	if (has_view && high && !wide)
		w = (view.right - view.left) * h / (view.bottom - view.top);
	g->status = 415;
	if (!(w > 0 && h > 0 && w < 1e30 && h < 1e30))
		return;
	if (!has_view)
		view = (Box) { 0, 0, w, h };
	const int visible = found >= 0 && !style.hidden && !style.flat && applies(s, n);
	Place place = place_root(s, n, &style, &view, w, h);
	/* The size can be the one of the content. */
	const int measured = !has_view && (wide != 1 || high != 1) && visible;
	const int opened = !(measured || needed & DRAW_PIXELS) || open_pictures(&s->pictures, d, &s->work);
	g->status = 413;
	if (opened && measured) {
		Target size = { .object_only = 1, .object = nowhere, .drawn = nowhere };
		draw_all(s, &size, root, &place);
		if (size.object.right > 0 && size.object.bottom > 0) {
			w = size.object.right;
			h = size.object.bottom;
		}
	}
	w = (float) w;
	h = (float) h;
	const int scalable = has_view && !find_attribute(d, n, A_WIDTH) && !find_attribute(d, n, A_HEIGHT);
	if (opened) {
		g->original_width = limited(w + 0.5, 1 << 30);
		g->original_height = limited(h + 0.5, 1 << 30);
		g->original_width += !g->original_width;
		g->original_height += !g->original_height;
		double left = 0, top = 0;
		if (POINT_IN(x) ? fit_part(g, &w, &h, &left, &top, x, y, scalable) : fit_size(g, w, h, x, y, scalable)) {
			g->status = 0;
			if (needed & DRAW_PIXELS) {
				const Transform scale = { g->width / w, 0, 0, g->height / h, -left * g->width / w, -top * g->height / h };
				place.matrix = combine(&scale, &place.matrix);
				paint_root(s, g, root, &place, &view, visible);
				if (!g->pixels)
					g->width = g->height = 0;
			}
		}
	}
	close_pictures(&s->pictures);
}

int
open_drawing(Drawing *g, char *text, size_t length, int x, int y, int needed)
{
	*g = (Drawing) { 0 };
	/* The document changes the text. */
	char *source = needed & DRAW_VECTOR ? malloc(length ? length : 1) : NULL;
	if (source)
		memcpy(source, text, length);
	Document d;
	int status = open_document(&d, text, length);
	Work work = MOST_WORK;
	if (!status) {
		status = clean_drawings(&d, &work);
		/* The size alone is right in any case. */
		const int html = !status && needed && d.html ? shows_html(&d, &work) : 0;
		if (html) {
			g->html = html > 0;
			g->safe = g->html && !d.harmful;
			status = html > 0 ? 415 : 413;
		}
		if (status)
			close_document(&d);
	}
	if (!status && needed & DRAW_VECTOR) {
		g->vector = source ? write_document(&d, &g->length) : NULL;
		if (g->vector)
			g->safe = g->length == length && !memcmp(g->vector, source, length);
		else
			status = 413;
	}
	free(source);
	if (!status && needed != DRAW_VECTOR) {
		Sheet sheet = { 0 };
		Scene s = { .document = &d, .sheet = &sheet, .busy = calloc(d.count, 1), .work = work, .contexts = -1, .blends = -1 };
		g->status = 413;
		if (open_sheet(&sheet, &d) && s.busy)
			draw_root(&s, g, x, y, needed);
		g->work = MOST_WORK - s.work;
		free(s.busy);
		close_sheet(&sheet);
	}
	close_document(&d);
	return status;
}

void
close_drawing(Drawing *g)
{
	free(g->pixels);
	free(g->vector);
	*g = (Drawing) { 0 };
}

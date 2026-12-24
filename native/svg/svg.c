#include "svg.h"
#include <stdlib.h>
#include "scene.h"

enum { MOST_PIXELS = 2 << 20 };

/* A length of the root element, or `missing`. Percentages are of `whole`. */
static double
size_of(const Scene *s, const Node *root, const Style *style, int name, double whole, int *given)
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
	*given += l.relative;
	return l.relative ? l.value * whole : l.value;
}

/* Scale a picture to a box. Returns whether its size is allowed. */
static int
fit_size(Drawing *g, double w, double h, int x, int y, int scalable)
{
	double scale = scalable && (x || y) ? HUGE_VAL : 1;
	if (x)
		scale = fmin(scale, x / w);
	if (y)
		scale = fmin(scale, y / h);
	const int width = limited(w * scale + 1e-8, MOST_SIDE + 1), height = limited(h * scale + 1e-8, MOST_SIDE + 1);
	g->width = width > 0 ? width : 1;
	g->height = height > 0 ? height : 1;
	if (g->width <= MOST_SIDE && g->height <= MOST_SIDE && g->width * g->height <= MOST_PIXELS)
		return 1;
	g->width = g->height = 0;
	return 0;
}

static void
draw_root(Scene *s, Drawing *g, int x, int y, int needed)
{
	const Document *d = s->document;
	const uint32_t root = node_at(d, 0)->child;
	const Node *n = node_at(d, root);
	Style style;
	style_inside(s, root, &initial_style, &style);
	Box view;
	const int has_view = find_view_box(s, n, &view);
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
	const int visible = !style.hidden && !style.flat && applies(s, n);
	Place place = { .style = &style, .width = w, .height = h, .opacity = 1, .matrix = unchanged };
	/* The root element turns around its middle. */
	if (!style.has_origin) {
		style.origin[0] = style.origin[1] = (Length) { 0.5, 1 };
		style.has_origin = 1;
	}
	move_place(&place);
	const Transform fit = fit_view_box(s, n, &view, w, h);
	place.matrix = combine(&place.matrix, &fit);
	place.width = view.right - view.left;
	place.height = view.bottom - view.top;
	if (!has_view && (wide != 1 || high != 1) && visible) {
		/* The size is the one of the content. */
		Target size = { .object = nowhere, .drawn = nowhere };
		if (enter(s, root)) {
			draw_group(s, &size, root, &place);
			leave(s, root);
		}
		if (size.object.right > 0 && size.object.bottom > 0) {
			w = size.object.right;
			h = size.object.bottom;
		}
	}
	w = (float) w;
	h = (float) h;
	g->original_width = limited(w + 0.5, 1 << 30);
	g->original_height = limited(h + 0.5, 1 << 30);
	g->original_width += !g->original_width;
	g->original_height += !g->original_height;
	g->status = 413;
	const int scalable = has_view && !find_attribute(d, n, A_WIDTH) && !find_attribute(d, n, A_HEIGHT);
	if (!fit_size(g, w, h, x, y, scalable))
		return;
	if (!(needed & DRAW_PIXELS)) {
		g->status = 0;
		return;
	}
	Canvas canvas;
	if (open_brush(&s->brush, g->width, g->height) && open_canvas(&canvas, (Area) { 0, 0, g->width, g->height })) {
		const Transform scale = { g->width / w, 0, 0, g->height / h, 0, 0 };
		place.matrix = combine(&scale, &place.matrix);
		Target t = { .canvas = &canvas };
		if (style.background && visible) {
			Outline edge = { 0 };
			outline_box(&edge, view.left, view.top, view.right - view.left, view.bottom - view.top, 0, 0);
			paint_shape(s, &canvas, &(Shape) { .outline = &edge, .place = place.matrix },
				&(Ink) { .kind = INK_COLOR, .color = with_opacity(style.background, 1) });
			close_outline(&edge);
		}
		if (visible && enter(s, root)) {
			draw_group(s, &t, root, &place);
			leave(s, root);
		}
		g->status = s->status;
		if (!g->status) {
			make_straight(canvas.pixels, (size_t) canvas.count);
			g->pixels = canvas.pixels;
			canvas = (Canvas) { 0 };
		}
		close_canvas(&canvas);
	}
	close_brush(&s->brush);
	if (!g->pixels)
		g->width = g->height = 0;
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
		Scene s = { .document = &d, .sheet = &sheet, .busy = calloc(d.count, 1), .mark = 1, .work = MOST_WORK };
		g->status = 413;
		if (open_sheet(&sheet, &d) && s.busy)
			draw_root(&s, g, x, y, needed);
		g->work = MOST_WORK - s.work;
		free(s.busy);
		close_picture(&s.picture);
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

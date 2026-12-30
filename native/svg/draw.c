/* Walk through the elements of a document, and draw them. */
#include "filter.h"
#include "../simd.h"
#include <stdlib.h>

/* ---- Attributes ---- */

double
length_in(const Place *p, Length l, int way)
{
	const double w = p->width, h = p->height;
	return l.relative ? l.value * (way == ACROSS ? w : way == DOWN ? h : sqrt((w * w + h * h) / 2)) : l.value;
}

int
find_unit(const Scene *s, const Place *p, const Node *n, int name, int way, int box, double *v)
{
	const Attribute *a = find_attribute(s->document, n, name);
	if (!a)
		return 0;
	Text t = text_of(s->document, a->value);
	Length l;
	if (!read_length(&t, p->style->all.size, &l) || !at_end(&t) || !(fabs(l.value) < 1e30))
		return 0;
	*v = box ? l.value : length_in(p, l, way);
	return 1;
}

int
find_length(const Scene *s, const Place *p, const Node *n, int name, int way, double *v)
{
	return find_unit(s, p, n, name, way, 0, v);
}

int
find_number(const Scene *s, const Node *n, int name, double *v)
{
	const Attribute *a = find_attribute(s->document, n, name);
	if (!a)
		return 0;
	Text t = text_of(s->document, a->value);
	double number;
	if (!read_number(&t, &number) || !at_end(&t) || !(fabs(number) < 1e30))
		return 0;
	*v = number;
	return 1;
}

int
find_word_of(const Scene *s, const Node *n, int name, const char *words, size_t length, int missing)
{
	const Attribute *a = find_attribute(s->document, n, name);
	uint8_t which = (uint8_t) missing;
	if (a)
		choose_from(s->document, a->value, words, length, 0, &which);
	return which;
}

uint32_t
find_link(const Scene *s, const Node *n)
{
	const Attribute *a = find_attribute(s->document, n, A_HREF);
	if (!a)
		return 0;
	Text t = text_of(s->document, a->value);
	skip_spaces(&t);
	if (!skip(&t, '#'))
		return 0;
	size_t end = t.length;
	while (end > t.at && is_space((uint8_t) t.data[end - 1]))
	LOOP(writes(end) keeps(end >= t.at && end <= t.length) lessens(end))
		end--;
	return node_named(s->document, (Range) { (uint32_t) t.at, (uint32_t) (end - t.at) });
}

int
find_view_box(const Scene *s, const Node *n, Box *box)
{
	const Attribute *a = find_attribute(s->document, n, A_VIEW_BOX);
	if (!a)
		return 0;
	Text t = text_of(s->document, a->value);
	double x, y, w, h;
	if (!read_item(&t, &x) || !read_item(&t, &y) || !read_item(&t, &w) || !read_item(&t, &h) || !(w >= 0 && h >= 0))
		return 0;
	if (!w || !h)
		return -1;
	*box = (Box) { x, y, x + w, y + h };
	return box->right > x && box->bottom > y && box->right < 1e30 && box->bottom < 1e30;
}

/* The place of an alignment like xMidYMin in one direction: 0, 1 or 2 */
static int
read_alignment(Text *t)
{
	const int first = SKIP_WORD(t, "Min"), last = !first && SKIP_WORD(t, "Max");
	if (!first && !last)
		SKIP_WORD(t, "Mid");
	return first ? 0 : last ? 2 : 1;
}

Transform
fit_view_box(const Scene *s, const Node *n, const Box *box, double width, double height)
{
	const double w = box->right - box->left, h = box->bottom - box->top, across = width / w, down = height / h;
	const Attribute *a = find_attribute(s->document, n, A_PRESERVE_ASPECT_RATIO);
	int x = 1, y = 1, slice = 0;
	if (a) {
		Text t = text_of(s->document, a->value);
		skip_spaces(&t);
		if (SKIP_WORD(&t, "defer"))
			skip_spaces(&t);
		if (SKIP_WORD(&t, "none"))
			return (Transform) { across, 0, 0, down, -box->left * across, -box->top * down };
		if (skip(&t, 'x'))
			x = read_alignment(&t);
		if (skip(&t, 'Y'))
			y = read_alignment(&t);
		skip_spaces(&t);
		slice = SKIP_WORD(&t, "slice");
	}
	const double scale = slice ? fmax(across, down) : fmin(across, down);
	return (Transform) {
		scale, 0, 0, scale, (width - w * scale) * x / 2 - box->left * scale, (height - h * scale) * y / 2 - box->top * scale,
	};
}

Transform
box_transform(const Box *b)
{
	return (Transform) { b->right - b->left, 0, 0, b->bottom - b->top, b->left, b->top };
}

int
invert(const Transform *m, Transform *inverse)
{
	const double area = m->a * m->d - m->b * m->c;
	if (!(fabs(area) > 1e-300 && fabs(area) < 1e300))
		return 0;
	const double a = m->d / area, b = -m->b / area, c = -m->c / area, d = m->a / area;
	*inverse = (Transform) { a, b, c, d, -(a * m->e + c * m->f), -(b * m->e + d * m->f) };
	return 1;
}

int
applies(Scene *s, const Node *n)
{
	const Document *d = s->document;
	/* Those in a switch have no style yet. */
	charge(s, PRICE_NODE);
	if (find_attribute(d, n, A_REQUIRED_EXTENSIONS))
		return 0;
	const Attribute *features = find_attribute(d, n, A_REQUIRED_FEATURES), *const languages = find_attribute(d, n, A_SYSTEM_LANGUAGE);
	if (!charge_attribute(s, features) || !charge_attribute(s, languages))
		return 0;
	if (features) {
		Text t = text_of(d, features->value);
		uint8_t which;
		while (!at_end(&t))
		LOOP(writes(t.at, which) keeps(READING(&t)) lessens(REST(&t)))
		{
			static const char known[] = "SVGDOM-static SVG-static CoreAttribute Structure BasicStructure ContainerAttribute "
				"ConditionalProcessing Image Style Shape Text BasicText PaintAttribute BasicPaintAttribute OpacityAttribute "
				"GraphicsAttribute BasicGraphicsAttribute Marker Gradient Pattern Clip BasicClip Mask Filter BasicFilter "
				"XlinkAttribute";
			if (!SKIP_WORD(&t, "http://www.w3.org/TR/SVG11/feature#"))
				return 0;
			const size_t from = t.at;
			while (next_of(&t) >= 0 && !is_space(next_of(&t)))
			LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
				t.at++;
			if (!choose_from(d, (Range) { (uint32_t) from, (uint32_t) (t.at - from) }, known, sizeof(known) - 1, 0, &which))
				return 0;
		}
	}
	if (!languages)
		return 1;
	Text t = text_of(d, languages->value);
	while (!at_end(&t) && next_of(&t) >= 0)
	LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
	{
		if (SKIP_LETTERS(&t, "en") && (next_of(&t) == '-' || at_end(&t) || next_of(&t) == ','))
			return 1;
		while (next_of(&t) >= 0 && !skip(&t, ','))
		LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
			t.at++;
	}
	return 0;
}

/* ---- The walk ---- */

void
fail(Scene *s, int status)
{
	if (!s->status)
		s->status = status;
}

int
enter(Scene *s, uint32_t number)
{
	if (s->status || number >= s->document->count || s->busy[number])
		return 0;
	if (s->depth == MOST_DEPTH || !charge(s, PRICE_ELEMENT)) {
		fail(s, 413);
		return 0;
	}
	s->busy[number] = 1;
	s->depth++;
	return 1;
}

void
leave(Scene *s, uint32_t number)
{
	s->busy[number] = 0;
	s->depth--;
}

void
style_in(Scene *s, uint32_t outer, const Style *given, uint32_t number, Style *style)
{
	uint32_t between[MOST_OPEN];
	int depth = 0;
	for (uint32_t i = number; i && i != outer && depth < MOST_OPEN; i = node_at(s->document, i)->parent)
	COUNTS(depth, MOST_OPEN, i, whole(between))
		between[depth++] = i;
	Style parent = *given;
	*style = parent;
	while (depth)
	LOOP(writes(depth, parent, *style, s->work, s->status) keeps(depth >= 0 && depth <= MOST_OPEN) lessens(depth))
	{
		style_inside(s, between[--depth], &parent, style);
		parent = *style;
	}
}

void
style_of(Scene *s, uint32_t number, Style *style)
{
	style_in(s, 0, &initial_style, number, style);
}

void
move_place(Place *p)
{
	const Style *style = p->style;
	Transform m = transform_in(&style->transform, p->width, p->height);
	if (style->has_origin) {
		const double x = length_in(p, style->origin[0], ACROSS), y = length_in(p, style->origin[1], DOWN);
		m.e += x - (m.a * x + m.c * y);
		m.f += y - (m.b * x + m.d * y);
	}
	p->matrix = combine(&p->matrix, &m);
}

static void
move_by(Place *p, double x, double y)
PROMISE(needs(object(p, sizeof(Place))) writes(p->matrix))
{
	const Transform m = { 1, 0, 0, 1, x, y };
	p->matrix = combine(&p->matrix, &m);
}

/* ---- Clipping ---- */

/* The area of a box, if its edges are between pixels. Edges outside of `all`
 * don't matter. */
static int
is_area(const Transform *m, const Box *box, Area all, Area *area)
PROMISE(
	needs(object(m, sizeof(Transform)) && object(box, sizeof(Box)) && object(area, sizeof(Area)))
	writes(*area)
	gives(!returned || NO_AREA(*area) || PART_OF(*area, all))
)
{
	if (no_area(all)) {
		*area = (Area) { 0, 0, 0, 0 };
		return 1;
	}
	if ((m->b || m->c) && (m->a || m->d))
		return 0;
	const Box b = move_box(m, box);
	const double low[2] = { b.left, b.top }, high[2] = { b.right, b.bottom };
	const int first[2] = { all.left, all.top }, last[2] = { all.right, all.bottom };
	int from[2], to[2];
	for (int i = 0; i < 2; i++) {
		const double start = floor(low[i] + 0.5), end = floor(high[i] + 0.5);
		if (!(low[i] < last[i] && high[i] > first[i])) {
			*area = (Area) { 0, 0, 0, 0 };
			return 1;
		}
		from[i] = limited_between(first[i], start, last[i]);
		to[i] = limited_between(first[i], end, last[i]);
		if ((low[i] > first[i] && fabs(low[i] - start) > 1 / 256.) || (high[i] < last[i] && fabs(high[i] - end) > 1 / 256.))
			return 0;
	}
	*area = (Area) { from[0], from[1], to[0], to[1] };
	return 1;
}

/* Whether this word of small letters is anywhere in the text of the document. Proof: values; separate */
static int
is_mentioned(const Document *d, const char *word, size_t n)
PROMISE(
	needs(TREE(d) && n >= 3 && n <= 64 && object(word, n))
	writes(SVG_WROTE)
	gives(returned == 0 || returned == 1)
	SVG_REPORT(d, word, n)
)
{
	const char *const text = d->text;
	const size_t length = d->length;
	const v128_t small = wasm_i8x16_splat(32);
	size_t i = 0;
	/* Files can be large, and most of it is numbers. So look for the first
	 * three letters in 16 places at once. */
	for (; i + 18 <= length; i += 16)
	LOOP(writes(i SVG_ANSWER) keeps(i % 16 == 0 && i <= length) SVG_SEARCH(i) lessens(length - i))
	{
		v128_t same = wasm_i8x16_splat(-1);
		for (int k = 0; k < 3; k++)
		LOOP(writes(k, same) keeps(k >= 0 && k <= 3) SVG_SIXTEEN(i) lessens(3 - k))
			same = wasm_v128_and(same, wasm_i8x16_eq(wasm_v128_or(wasm_v128_load(text + i + k), small), wasm_i8x16_splat(word[k])));
		for (uint32_t places = wasm_i8x16_bitmask(same); places; places &= places - 1)
		LOOP(writes(places SVG_ANSWER) keeps(places <= 0xffff) SVG_MORE(i) lessens(places))
		{
			const size_t at = i + (size_t) __builtin_ctz(places);
			if (at + n <= length && same_letters(text + at, word, n)) {
				only_proof(SVG_THERE(at))
				return 1;
			}
		}
	}
	for (; i + n <= length; i++)
	LOOP(writes(i SVG_ANSWER) keeps(i <= length) SVG_SEARCH(i) lessens(length - i))
		if (same_letters(text + i, word, n)) {
			only_proof(SVG_THERE(i))
			return 1;
		}
	return 0;
}

/* The first search leaves a yes or no. All other calls give the same answer. */
#define WORD_FOUND(place) (returned == (place) && (before(place) < 0 ? ((place) == 0 || (place) == 1) : (place) == before(place)))

/* Whether something can be mixed with what is behind it. Only style sheets and
 * style attributes can say that. Proof: values; separate */
static int
has_blends(Scene *s)
PROMISE(
	needs(SOURCE(s))
	writes(s->blends SVG_ANSWER)
	gives(WORD_FOUND(s->blends))
	SVG_FIRST(s->document, s->blends, "mix-blend-mode")
)
{
	static const char name[] = "mix-blend-mode";
	if (s->blends < 0)
		s->blends = is_mentioned(s->document, name, sizeof(name) - 1);
	return s->blends;
}

static void
draw_viewport(Scene *s, Target *t, uint32_t number, const Place *place)
PROMISE(
	needs(SCENE(s) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const int kind = node_at(s->document, number)->kind;
	if (kind == E_SVG || kind == E_SYMBOL)
		draw_group(s, t, number, place);
	else
		draw_children(s, t, number, place);
}

void
draw_inside(Scene *s, Target *t, const Transform *around, const Box *box, uint32_t number, const Place *place)
{
	if (!t->canvas) {
		Target inner = { .object_only = t->object_only, .object = nowhere, .drawn = nowhere };
		draw_viewport(s, &inner, number, place);
		const Box limits = move_box(around, box);
		add_box(&t->object, &inner.object);
		inner.drawn.left = fmax(inner.drawn.left, limits.left);
		inner.drawn.top = fmax(inner.drawn.top, limits.top);
		inner.drawn.right = fmin(inner.drawn.right, limits.right);
		inner.drawn.bottom = fmin(inner.drawn.bottom, limits.bottom);
		add_box(&t->drawn, &inner.drawn);
		return;
	}
	const Area all = t->canvas->open;
	Area area;
	if (is_area(around, box, all, &area)) {
		if (no_area(area))
			return;
		Canvas part = *t->canvas;
		part.open = area;
		draw_viewport(s, &(Target) { .canvas = &part, .clip = t->clip }, number, place);
		return;
	}
	const Box moved = move_box(around, box);
	area = common_area(area_of(&moved), all);
	if (no_area(area))
		return;
	Canvas layer, shape = { 0 };
	Outline edge = { 0 };
	outline_box(&edge, box->left, box->top, box->right - box->left, box->bottom - box->top, 0, 0);
	/* This edge only cuts. Unlike a clip path, it doesn't make a group, so
	 * what is inside can be mixed with what is behind. */
	const int blends = !t->clip && has_blends(s);
	if (open_layer(s, &layer, area) && open_layer(s, &shape, area) && !edge.failed) {
		Target inner = { .canvas = &layer, .clip = t->clip };
		if (blends)
			add_canvas(&layer, t->canvas, 255, BLEND_NORMAL);
		draw_viewport(s, &inner, number, place);
		const Ink black = { .kind = INK_COLOR, .color = 255u << 24 };
		paint_shape(s, &shape, &(Shape) { .outline = &edge, .place = *around }, &black);
		if (blends) {
			replace_canvas(t->canvas, &layer, &shape);
		} else {
			clip_canvas(&layer, &shape);
			add_canvas(t->canvas, &layer, 255, BLEND_NORMAL);
		}
	} else {
		fail(s, 413);
	}
	close_outline(&edge);
	close_canvas(&shape);
	close_canvas(&layer);
}

int
open_layer(Scene *s, Canvas *c, Area all)
{
	const int opened = open_canvas(c, all);
	if (!opened)
		fail(s, 413);
	return charge(s, PRICE_CANVAS + (uint64_t) c->count * PRICE_LAYER) && opened;
}

static void
clear_canvas(Canvas *c)
PROMISE(needs(CANVAS(c)) writes(CANVAS_STATE(c)))
{
	if (c->pixels)
		memset(c->pixels, 0, sizeof(uint32_t) * (size_t) c->count);
}

static int
object_clip(const Scene *s, uint32_t clip)
PROMISE(needs(SOURCE(s)) writes())
{
	return find_word(s, node_at(s->document, clip), A_CLIP_PATH_UNITS, "userSpaceOnUse objectBoundingBox", 0);
}

/* Get into the space of a clip path. Returns whether there is one. */
static int
place_clip(Scene *s, uint32_t clip, Place *place, const Box *object)
PROMISE(
	needs(SOURCE(s) && object(place, sizeof(Place)) && object(place->style, sizeof(Style)) && object(object, sizeof(Box)))
	writes(place->matrix)
)
{
	if (place->style->flat)
		return 0;
	move_place(place);
	if (object_clip(s, clip)) {
		if (!(object->right > object->left && object->bottom > object->top))
			return 0;
		const Transform m = box_transform(object);
		place->matrix = combine(&place->matrix, &m);
	}
	return 1;
}

/* Leave only the pixels that are inside of a clip path. */
static void
clip_layer(Scene *s, Canvas *layer, uint32_t clip, const Place *here, const Box *object)
PROMISE(
	needs(SCENE(s) && PLACE(here) && object(object, sizeof(Box)))
	needs_canvas(s, layer)
	writes(PAINTS(s, layer))
	gives(s->depth == before(s->depth))
)
{
	if (!enter(s, clip))
		return;
	Style style;
	style_of(s, clip, &style);
	Place place = *here;
	place.style = &style;
	place.opacity = 1;
	if (place_clip(s, clip, &place, object)) {
		Canvas shape;
		if (open_layer(s, &shape, layer->all)) {
			Target t = { .canvas = &shape, .clip = 1 };
			draw_children(s, &t, clip, &place);
			if (node_at(s->document, style.clip)->kind == E_CLIP_PATH)
				clip_layer(s, &shape, style.clip, here, object);
			clip_canvas(layer, &shape);
		} else {
			fail(s, 413);
		}
		close_canvas(&shape);
	} else {
		clear_canvas(layer);
	}
	leave(s, clip);
}

/* Whether this clip path paints every pixel of the area, so that it changes
 * nothing. Only a single rectangle without rounded corners is checked. */
static int
clip_fills(Scene *s, uint32_t clip, const Place *here, Area open)
{
	const Document *d = s->document;
	const Node *n = node_at(d, clip);
	if (n->kind != E_CLIP_PATH || object_clip(s, clip))
		return 0;
	Style style;
	style_of(s, clip, &style);
	if (style.hidden || style.flat || style.clip || !style.all.visible)
		return 0;
	Place place = *here;
	place.style = &style;
	place.opacity = 1;
	move_place(&place);
	const uint32_t child = n->child;
	if (!child || next_node(d, child))
		return 0;
	const Node *shape = node_at(d, child);
	if (shape->kind != E_RECT || !applies(s, shape))
		return 0;
	Style own;
	style_inside(s, child, &style, &own);
	if (own.hidden || own.flat || own.clip || !own.all.visible)
		return 0;
	place.style = &own;
	move_place(&place);
	if (place.matrix.b != 0 || place.matrix.c != 0)
		return 0;
	double x = 0, y = 0, w = 0, h = 0, rx = 0, ry = 0;
	find_length(s, &place, shape, A_X, ACROSS, &x);
	find_length(s, &place, shape, A_Y, DOWN, &y);
	find_length(s, &place, shape, A_WIDTH, ACROSS, &w);
	find_length(s, &place, shape, A_HEIGHT, DOWN, &h);
	if ((find_length(s, &place, shape, A_RX, ACROSS, &rx) && rx > 0) ||
		(find_length(s, &place, shape, A_RY, DOWN, &ry) && ry > 0))
		return 0;
	if (!(w > 0 && h > 0))
		return 0;
	const double across = place.matrix.a, down = place.matrix.d;
	const double x0 = across * x + place.matrix.e, x1 = across * (x + w) + place.matrix.e;
	const double y0 = down * y + place.matrix.f, y1 = down * (y + h) + place.matrix.f;
	const double left = fmin(x0, x1), right = fmax(x0, x1), top = fmin(y0, y1), bottom = fmax(y0, y1);
	return left <= open.left && top <= open.top && right >= open.right && bottom >= open.bottom;
}

/* Multiply a layer by the brightness or the alpha of a mask. */
static void
mask_layer(Scene *s, Canvas *layer, uint32_t mask, const Place *here, const Box *object)
PROMISE(
	needs(SCENE(s) && PLACE(here) && object(object, sizeof(Box)))
	needs_canvas(s, layer)
	writes(PAINTS(s, layer))
	gives(s->depth == before(s->depth))
)
{
	const Node *n = node_at(s->document, mask);
	if (n->kind != E_MASK) {
		clear_canvas(layer);
		return;
	}
	if (!enter(s, mask))
		return;
	Style style;
	style_of(s, mask, &style);
	Place place = *here;
	place.style = &style;
	place.opacity = 1;
	const int box = !find_word(s, n, A_MASK_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	const int scaled = find_word(s, n, A_MASK_CONTENT_UNITS, "userSpaceOnUse objectBoundingBox", 0);
	const double w = object->right - object->left, h = object->bottom - object->top;
	const double wide = box ? 1 : place.width, high = box ? 1 : place.height;
	double x = -0.1 * wide, y = -0.1 * high, width = 1.2 * wide, height = 1.2 * high;
	find_unit(s, &place, n, A_X, ACROSS, box, &x);
	find_unit(s, &place, n, A_Y, DOWN, box, &y);
	find_unit(s, &place, n, A_WIDTH, ACROSS, box, &width);
	find_unit(s, &place, n, A_HEIGHT, DOWN, box, &height);
	Canvas shape = { 0 };
	if (width > 0 && height > 0 && ((!box && !scaled) || (w > 0 && h > 0))) {
		Box region = { x, y, x + width, y + height };
		if (box)
			region = (Box) { object->left + x * w, object->top + y * h, object->left + (x + width) * w, object->top + (y + height) * h };
		if (scaled) {
			const Transform m = box_transform(object);
			place.matrix = combine(&place.matrix, &m);
		}
		const Box moved = move_box(&here->matrix, &region);
		if (open_layer(s, &shape, common_area(area_of(&moved), layer->all))) {
			Target t = { .canvas = &shape };
			draw_inside(s, &t, &here->matrix, &region, mask, &place);
			charge(s, (uint64_t) shape.count * PRICE_FILTER);
			if (!style.by_alpha)
				make_mask(&shape, style.all.linear);
			if (style.mask)
				mask_layer(s, &shape, style.mask, here, object);
			clip_canvas(layer, &shape);
		} else {
			fail(s, 413);
		}
	} else {
		clear_canvas(layer);
	}
	close_canvas(&shape);
	leave(s, mask);
}

/* ---- Elements ---- */

int
outline_shape(const Scene *s, const Node *n, const Place *p, Outline *o)
{
	double x = 0, y = 0, w = 0, h = 0, rx = -1, ry = -1;
	switch (n->kind) {
	case E_PATH: {
		const Attribute *a = find_attribute(s->document, n, A_D);
		if (a)
			outline_path(o, text_of(s->document, a->value));
		break;
	}
	case E_RECT:
		find_length(s, p, n, A_X, ACROSS, &x);
		find_length(s, p, n, A_Y, DOWN, &y);
		find_length(s, p, n, A_WIDTH, ACROSS, &w);
		find_length(s, p, n, A_HEIGHT, DOWN, &h);
		find_length(s, p, n, A_RX, ACROSS, &rx);
		find_length(s, p, n, A_RY, DOWN, &ry);
		if (w > 0 && h > 0)
			outline_box(o, x, y, w, h, rx < 0 ? fmax(ry, 0) : rx, ry < 0 ? fmax(rx, 0) : ry);
		break;
	case E_CIRCLE:
	case E_ELLIPSE:
		find_length(s, p, n, A_CX, ACROSS, &x);
		find_length(s, p, n, A_CY, DOWN, &y);
		if (n->kind == E_CIRCLE) {
			find_length(s, p, n, A_R, ALONG, &rx);
		} else {
			find_length(s, p, n, A_RX, ACROSS, &rx);
			find_length(s, p, n, A_RY, DOWN, &ry);
		}
		rx = rx < 0 ? ry : rx;
		ry = ry < 0 ? rx : ry;
		if (rx > 0 && ry > 0)
			outline_ellipse(o, (Point) { x, y }, rx, ry);
		break;
	case E_LINE:
		find_length(s, p, n, A_X1, ACROSS, &x);
		find_length(s, p, n, A_Y1, DOWN, &y);
		find_length(s, p, n, A_X2, ACROSS, &w);
		find_length(s, p, n, A_Y2, DOWN, &h);
		open_outline(o, 2);
		outline_step(o, PATH_MOVE, &(Point) { x, y });
		outline_step(o, PATH_LINE, &(Point) { w, h });
		break;
	default: {
		const Attribute *a = find_attribute(s->document, n, A_POINTS);
		if (a)
			outline_points(o, text_of(s->document, a->value), n->kind == E_POLYGON);
	}
	}
	return o->count > 1;
}

int
find_stroke(const Scene *s, const Place *p, Stroke *line, double *dashes)
{
	const Style *style = p->style;
	*line = (Stroke) {
		.radius = length_in(p, style->all.width, ALONG) / 2, .cap = style->all.cap, .join = style->all.join,
		.miter_limit = fmax(style->all.miter_limit, 1), .dashes = dashes, .offset = length_in(p, style->all.dash_offset, ALONG),
	};
	if (!(line->radius > 0 && line->radius < 1e30))
		return 0;
	Text t = text_of(s->document, style->all.dashes);
	double sum = 0;
	Length l;
	int count = 0;
	while (count < MOST_DASHES / 2 && read_length(&t, style->all.dash_size, &l))
	LOOP(writes(count, t.at, l, sum, whole(dashes)) keeps(count >= 0 && count <= MOST_DASHES / 2 && READING(&t)) lessens(MOST_DASHES / 2 - count))
	{
		const double v = length_in(p, l, ALONG);
		if (!(v >= 0 && v < 1e30))
			return 1;
		dashes[count++] = v;
		sum += v;
		skip_spaces(&t);
		skip(&t, ',');
	}
	if (!at_end(&t) || !(sum > 0))
		return 1;
	/* An odd number of them is repeated. */
	if (count & 1) {
		memcpy(dashes + count, dashes, sizeof(double) * (size_t) count);
		count *= 2;
	}
	line->count = count;
	return 1;
}

/* Adapt dashes to the length that the author gives for a path. */
static void
fit_dashes(Scene *s, const Outline *o, const Node *n, double precision, Stroke *line, double *dashes)
PROMISE(
	needs(object(s, sizeof(Scene)) && TREE(s->document) && OUTLINE(o) && NODE(s->document, n) && object(line, sizeof(Stroke)))
	needs(line->count >= 0 && line->count <= MOST_DASHES && object(dashes, sizeof(double) * MOST_DASHES))
	writes(line->count, line->offset, whole(dashes), s->work, s->status)
	gives(line->count >= 0 && line->count <= MOST_DASHES)
)
{
	double given;
	if (!line->count || !find_number(s, n, A_PATH_LENGTH, &given) || given < 0)
		return;
	const double length = outline_length(o, precision, &s->work);
	if (given > 0) {
		for (int i = 0; i < line->count; i++)
		COUNTS(i, line->count, whole(dashes))
			dashes[i] *= length / given;
		line->offset *= length / given;
		return;
	}
	/* All dashes and gaps are endless, so only the first one matters. */
	int first = 0;
	while (first < line->count - 1 && !(dashes[first] > 0))
	COUNTS(first, line->count - 1)
		first++;
	line->offset = 0;
	line->count = first & 1 ? 2 : 0;
	dashes[0] = 0;
	dashes[1] = length + 1;
}

static int
has_markers(const Style *style, const Node *shape)
{
	return shape && (style->all.markers[0] || style->all.markers[1] || style->all.markers[2]);
}

APART double
find_reach(const Scene *s, const Place *p)
{
	double dashes[MOST_DASHES];
	Stroke line;
	return find_stroke(s, p, &line, dashes) ? stroke_reach(&line) : 0;
}

/* Paint the line along an outline. */
static APART void
paint_line(Scene *s, Canvas *c, const Outline *o, const Place *here, const Node *shape, const Ink *ink, const Box *object)
PROMISE(
	needs(SOURCE(s) && OUTLINE(o) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && INK(ink) && object(object, sizeof(Box)))
	needs(shape == NULL || NODE(s->document, shape))
	needs_canvas(s, c)
	writes(s->work, s->status, BRUSH_CHANGES(&s->brush); CANVAS_STATE(c))
)
{
	double dashes[MOST_DASHES];
	Stroke line;
	if (!find_stroke(s, here, &line, dashes))
		return;
	if (shape)
		fit_dashes(s, o, shape, 1 / fmax(scale_across(&here->matrix), scale_down(&here->matrix)), &line, dashes);
	paint_shape(s, c, &(Shape) { .outline = o, .line = &line, .place = here->matrix, .crisp = here->style->all.crisp, .bounds = object }, ink);
}

/* Add the areas of an outline and of its line, which has this width and reaches
 * so far. */
static void
measure_outline(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, const Node *shape, double width, double reach)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && PLACE(here) && object(object, sizeof(Box)) && (shape == NULL || NODE(s->document, shape)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	Box box = outline_bounds(o, &here->matrix);
	add_box(&t->object, &box);
	if (reach > 0 && !is_empty(&box)) {
		const double x = reach * hypot(here->matrix.a, here->matrix.c), y = reach * hypot(here->matrix.b, here->matrix.d);
		box = (Box) { box.left - x, box.top - y, box.right + x, box.bottom + y };
	}
	add_box(&t->drawn, &box);
	if (has_markers(here->style, shape) && !t->clip && !t->object_only)
		draw_markers(s, t, o, here, object, width);
}

/* Paint the inside of an outline with what the style says. */
static void
paint_inside(Scene *s, Canvas *c, const Shape *area, const Place *here, const Box *object)
PROMISE(
	needs(SCENE(s) && SHAPE(area) && area->bounds != NULL && points(object, area->bounds) && PLACE(here))
	needs_canvas(s, c)
	writes(PAINTS(s, c))
	gives(s->depth == before(s->depth))
)
{
	Ink ink;
	if (here->style->all.fill.kind == PAINT_NONE || !(object->right > object->left && object->bottom > object->top))
		return;
	if (open_ink(s, here, object, 0, &ink))
		paint_shape(s, c, area, &ink);
	close_ink(&ink);
}

void
draw_outline(Scene *s, Target *t, const Outline *o, const Place *here, const Box *object, const Node *shape)
{
	const Style *style = here->style;
	const double reach = !t->clip && style->all.stroke.kind != PAINT_NONE ? find_reach(s, here) : 0;
	const double width = length_in(here, style->all.width, ALONG);
	if (!t->canvas) {
		measure_outline(s, t, o, here, object, shape, width, reach);
		return;
	}
	if (!style->all.visible)
		return;
	Shape area = { .outline = o, .place = here->matrix, .crisp = style->all.crisp, .bounds = object };
	if (t->clip) {
		area.even_odd = style->all.clip_even_odd;
		paint_shape(s, t->canvas, &area, &(Ink) { .kind = INK_COLOR, .color = 255u << 24 });
		return;
	}
	for (int i = 0; i < 3; i++)
	LOOP(writes(i, area.even_odd, DRAWS(s, t)) keeps(i >= 0 && i <= 3 && s->depth == entered(s->depth)) lessens(3 - i))
	{
		Ink ink;
		switch (style->all.order[i]) {
		case ORDER_FILL:
			area.even_odd = style->all.fill_even_odd;
			paint_inside(s, t->canvas, &area, here, object);
			break;
		case ORDER_STROKE:
			if (!(reach > 0))
				break;
			if (open_ink(s, here, object, 1, &ink))
				paint_line(s, t->canvas, o, here, shape, &ink, object);
			close_ink(&ink);
			break;
		default:
			if (has_markers(style, shape))
				draw_markers(s, t, o, here, object, width);
		}
	}
}

static void
draw_shape(Scene *s, Target *t, const Node *n, const Place *here)
PROMISE(
	needs(SCENE(s) && NODE(s->document, n) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	Outline o = { 0 };
	if (outline_shape(s, n, here, &o)) {
		const Box object = outline_bounds(&o, &unchanged);
		draw_outline(s, t, &o, here, &object, n);
	}
	if (o.failed)
		fail(s, 413);
	close_outline(&o);
}

/* An svg or a symbol, which `use` can give another size */
static void
draw_svg(Scene *s, Target *t, uint32_t number, const Place *here, const Node *use)
PROMISE(
	needs(SCENE(s) && PLACE(here) && (use == NULL || NODE(s->document, use)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const Node *n = node_at(s->document, number);
	double x = 0, y = 0, w = here->width, h = here->height;
	find_length(s, here, n, A_X, ACROSS, &x);
	find_length(s, here, n, A_Y, DOWN, &y);
	find_length(s, here, n, A_WIDTH, ACROSS, &w);
	find_length(s, here, n, A_HEIGHT, DOWN, &h);
	if (use) {
		find_length(s, here, use, A_WIDTH, ACROSS, &w);
		find_length(s, here, use, A_HEIGHT, DOWN, &h);
	}
	if (!(w > 0 && h > 0))
		return;
	Place inside = *here;
	inside.width = w;
	inside.height = h;
	move_by(&inside, x, y);
	Box view;
	const int found = find_view_box(s, n, &view);
	if (found < 0)
		return;
	if (found) {
		const Transform m = fit_view_box(s, n, &view, w, h);
		inside.matrix = combine(&inside.matrix, &m);
		inside.width = view.right - view.left;
		inside.height = view.bottom - view.top;
	}
	if (here->style->overflows)
		draw_group(s, t, number, &inside);
	else
		draw_inside(s, t, &here->matrix, &(Box) { x, y, x + w, y + h }, number, &inside);
}

/* Whether something can have the paint of what is around it Proof: values; separate */
static int
has_contexts(Scene *s)
PROMISE(
	needs(SOURCE(s))
	writes(s->contexts SVG_ANSWER)
	gives(WORD_FOUND(s->contexts))
	SVG_FIRST(s->document, s->contexts, "context-")
)
{
	static const char name[] = "context-";
	if (s->contexts < 0)
		s->contexts = is_mentioned(s->document, name, sizeof(name) - 1);
	return s->contexts;
}

static void
draw_use(Scene *s, Target *t, uint32_t number, const Place *here)
PROMISE(
	needs(SCENE(s) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const Document *d = s->document;
	const Node *use = node_at(d, number);
	const uint32_t link = find_link(s, use);
	const Node *n = node_at(d, link);
	const Style *own = here->style;
	Target size = { .object_only = 1, .object = nowhere, .drawn = nowhere };
	/* Gradients and patterns can depend on the box around all of it. */
	if (t->canvas && !t->clip && (own->all.fill.kind == PAINT_LINK || own->all.stroke.kind == PAINT_LINK) && has_contexts(s)) {
		Place alone = *here;
		alone.matrix = unchanged;
		draw_use(s, &size, number, &alone);
	}
	const Context context = context_of(here, &size.object);
	Place place = *here;
	place.context = &context;
	if (n->kind != E_SVG && n->kind != E_SYMBOL) {
		draw_element(s, t, link, &place);
		return;
	}
	if (t->clip || !enter(s, link))
		return;
	Style style;
	style_inside(s, link, here->style, &style);
	/* As in SVG 1.1, a symbol has no transform of its own. */
	const int moves = n->kind == E_SVG;
	if (!style.hidden && !(moves && style.flat) && applies(s, n)) {
		place.style = &style;
		if (moves)
			move_place(&place);
		draw_svg(s, t, link, &place, use);
	}
	leave(s, link);
}

static void
draw_from(Scene *s, Target *t, uint32_t first, const Place *place)
PROMISE(
	needs(SCENE(s) && PLACE(place))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const Document *d = s->document;
	for (uint32_t i = first; i && !s->status; i = next_node(d, i))
	LOOP(writes(i, DRAWS(s, t)) keeps(s->depth == entered(s->depth)) lessens(NODES_LEFT(i)))
		draw_element(s, t, i, place);
}

void
draw_children(Scene *s, Target *t, uint32_t number, const Place *place)
{
	draw_from(s, t, node_at(s->document, number)->child, place);
}

/* An element without its effects as a whole */
static void
draw_content(Scene *s, Target *t, uint32_t number, const Place *here)
PROMISE(
	needs(SCENE(s) && PLACE(here))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	if (is_shape(n->kind)) {
		draw_shape(s, t, n, here);
	} else if (n->kind == E_USE) {
		draw_use(s, t, number, here);
	} else if (n->kind == E_SWITCH) {
		uint32_t i = n->child;
		while (i && (node_at(d, i)->kind == E_WORDS || !applies(s, node_at(d, i))))
		LOOP(writes(i, s->work, s->status) keeps(1) lessens(NODES_LEFT(i)))
			i = next_node(d, i);
		if (i)
			draw_element(s, t, i, here);
	} else if (n->kind == E_TEXT) {
		draw_text(s, t, number, here);
	} else if (n->kind == E_IMAGE) {
		draw_image(s, t, number, here);
	} else {
		draw_children(s, t, number, here);
	}
}

/* Whether an element is drawn with only one fill or line, or as a picture */
static int
is_single(const Style *style, const Node *n)
{
	return n->kind == E_IMAGE ||
		(is_shape(n->kind) && !has_markers(style, n) && (style->all.fill.kind == PAINT_NONE) != (style->all.stroke.kind == PAINT_NONE));
}

/* Take a transform apart: `straight` only scales and moves, and `rest` comes
 * after it. Returns whether that is possible. */
static int
split_matrix(const Transform *m, Transform *straight, Transform *rest)
PROMISE(
	needs(object(m, sizeof(Transform)) && object(straight, sizeof(Transform)) && object(rest, sizeof(Transform)))
	writes(*straight, *rest)
)
{
	*straight = *m;
	*rest = unchanged;
	if (!m->b && !m->c && m->a > 0 && m->d > 0)
		return 1;
	const double across = scale_across(m), down = scale_down(m);
	Transform inverse;
	*rest = (Transform) { m->a / across, m->b / across, m->c / down, m->d / down, 0, 0 };
	if (!(across > 0 && down > 0) || !invert(rest, &inverse))
		return 0;
	*straight = combine(&inverse, m);
	straight->a = across;
	straight->d = down;
	straight->b = straight->c = 0;
	return 1;
}

/* Put a layer on a canvas, after a transform. */
static void
add_layer(Scene *s, Canvas *c, const Canvas *layer, const Transform *m, uint32_t alpha, int mode)
PROMISE(
	needs(object(s, sizeof(Scene)) && CANVAS(layer) && object(m, sizeof(Transform)) && alpha <= 255)
	needs_canvas(s, c)
	writes(s->work, s->status, BRUSH_CHANGES(&s->brush); CANVAS_STATE(c))
)
{
	if (mode != BLEND_NORMAL)
		charge(s, (uint64_t) layer->count * PRICE_BLEND);
	if (!memcmp(m, &unchanged, sizeof(*m))) {
		add_canvas(c, layer, alpha, mode);
		return;
	}
	const Area a = layer->all;
	const Transform place = { 1, 0, 0, 1, a.left, a.top }, all = combine(m, &place);
	const Box box = { 0, 0, a.right - a.left, a.bottom - a.top }, moved = move_box(&all, &box);
	Ink ink = {
		.kind = INK_PICTURE, .opacity = 1, .smooth = SMOOTH_LINEAR,
		.pixels = layer->pixels, .width = a.right - a.left, .height = a.bottom - a.top, .area = layer->count,
	};
	Canvas turned;
	Outline edge = { 0 };
	outline_box(&edge, 0, 0, box.right, box.bottom, 0, 0);
	if (no_area(a) || !invert(&all, &ink.place)) {
		close_outline(&edge);
		return;
	}
	if (open_layer(s, &turned, common_area(area_of(&moved), c->open)) && !edge.failed) {
		paint_shape(s, &turned, &(Shape) { .outline = &edge, .place = all }, &ink);
		add_canvas(c, &turned, alpha, mode);
	} else {
		fail(s, 413);
	}
	close_canvas(&turned);
	close_outline(&edge);
}

/* Read the filters of an element. `place` and `rest` are the two parts of its
 * matrix then. Returns 0 if the element isn't drawn at all. */
static int
prepare_filter(Scene *s, Filter *f, const Transform *matrix, Place *place, Transform *rest, const Box *object, const Box *drawn)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && object(matrix, sizeof(Transform)) && PLACE(place) && object(rest, sizeof(Transform)))
	needs(object(object, sizeof(Box)) && object(drawn, sizeof(Box)) && f->steps == NULL && f->pixels == NULL && f->count == 0)
	writes(*f, place->matrix, *rest, s->work, s->status, heap)
	gives(f->pixels == NULL && (f->steps == NULL ? f->count == 0 : STEPS(f)))
)
{
	if (!split_matrix(matrix, &place->matrix, rest))
		return 0;
	const int found = open_filter(s, f, place, object, drawn);
	if (found == FILTER_NONE) {
		place->matrix = *matrix;
		*rest = unchanged;
	}
	return found != FILTER_BROKEN;
}

/* If the background already fills the canvas, nothing else can make the
 * layer larger. Only an effect in object coordinates still needs the box. */
static int
fills_layer(Scene *s, const Box *drawn, const Transform *m, Area open, uint32_t clip)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(drawn, sizeof(Box)) && object(m, sizeof(Transform)))
	writes(s->work, s->status)
)
{
	const Box box = move_box(m, drawn);
	const Area part = common_area(area_of(&box), open);
	if (!SAME_AREA(part, open))
		return 0;
	if (!clip)
		return 1;
	/* A clip on the clip can also use objectBoundingBox. */
	Style style;
	style_of(s, clip, &style);
	return !style.clip && !object_clip(s, clip);
}

void
draw_group(Scene *s, Target *t, uint32_t number, const Place *here)
{
	const Style *style = here->style;
	const Node *n = node_at(s->document, number);
	uint32_t clip = node_at(s->document, style->clip)->kind == E_CLIP_PATH ? style->clip : 0;
	const int filtered = !t->clip && style->filter.length;
	/* A clip path makes a group even if it cuts nothing off. */
	if (t->canvas && clip && clip_fills(s, clip, here, t->canvas->open) && (t->clip || !has_blends(s)))
		clip = 0;
	/* Measure the shapes in the requested coordinates. Turning a box
	 * around them can make it too large. Only filters need a local box. */
	if (!t->canvas && (!filtered || t->object_only)) {
		draw_content(s, t, number, here);
		return;
	}
	Place place = *here;
	double opacity = t->clip ? 1 : style->opacity;
	if (t->canvas && opacity == 0)
		return;
	if (opacity < 1 && t->canvas && !style->mask && !filtered && !style->blend && is_single(style, n)) {
		place.opacity = opacity;
		opacity = 1;
	}
	if (!clip && (t->clip || (opacity >= 1 && !style->mask && !filtered && !style->blend && !style->isolated))) {
		draw_content(s, t, number, &place);
		return;
	}
	Target size = { .clip = t->clip, .object = nowhere, .drawn = nowhere };
	Place alone = place;
	alone.matrix = unchanged;
	if (t->canvas && n->kind == E_G && n->child && !filtered && !style->mask) {
		draw_element(s, &size, n->child, &alone);
		const uint32_t next = next_node(s->document, n->child);
		if (next && !fills_layer(s, &size.drawn, &place.matrix, t->canvas->open, clip))
			draw_from(s, &size, next, &alone);
	} else {
		draw_content(s, &size, number, &alone);
	}

	/* Filters work on a layer that isn't turned. */
	Filter filter = { 0 };
	Transform rest = unchanged;
	if (filtered && !prepare_filter(s, &filter, &here->matrix, &place, &rest, &size.object, &size.drawn)) {
		close_filter(&filter);
		return;
	}
	const Box *drawn = filter.count ? &filter.region : &size.drawn;
	if (!t->canvas) {
		const Box all = move_box(&here->matrix, drawn);
		add_box(&t->drawn, &all);
		close_filter(&filter);
		if (here->matrix.b || here->matrix.c) {
			/* This pass ignores filters, also inside other filters. */
			size = (Target) { .object_only = 1, .object = nowhere, .drawn = nowhere };
			draw_content(s, &size, number, here);
		} else {
			size.object = move_box(&here->matrix, &size.object);
		}
		add_box(&t->object, &size.object);
		return;
	}
	const Box moved = move_box(&place.matrix, drawn);
	Area open = t->canvas->open;
	Transform back;
	if (memcmp(&rest, &unchanged, sizeof(rest)) && invert(&rest, &back)) {
		const Box all = move_box(&back, &(Box) { open.left - 1., open.top - 1., open.right + 1., open.bottom + 1. });
		open = area_of(&all);
	}
	Area area = common_area(area_of(&moved), open);
	const int visible = !no_area(area) && opacity > 0 && !s->status;
	if (visible && filter.count)
		area = plan_filter(s, &filter, &size.drawn, area);
	Canvas layer = { 0 };
	if (visible && open_layer(s, &layer, area)) {
		Target inner = { .canvas = &layer, .clip = t->clip };
		if (!no_area(area))
			draw_content(s, &inner, number, &place);
		if (filter.count)
			run_filter(s, &filter, &layer);
		if (clip)
			clip_layer(s, &layer, clip, &place, &size.object);
		if (style->mask && !t->clip)
			mask_layer(s, &layer, style->mask, &place, &size.object);
		if (!s->status)
			add_layer(s, t->canvas, &layer, &rest, (uint32_t) limited(opacity * 255 + 0.5, 255), t->clip ? BLEND_NORMAL : style->blend);
	} else if (visible) {
		fail(s, 413);
	}
	close_canvas(&layer);
	close_filter(&filter);
}

void
draw_element(Scene *s, Target *t, uint32_t number, const Place *outside)
{
	const Node *n = node_at(s->document, number);
	const int kind = n->kind, simple = is_shape(kind) || kind == E_TEXT || kind == E_USE;
	charge(s, PRICE_NODE);
	if (!(simple || (!t->clip && (kind == E_G || kind == E_A || kind == E_SVG || kind == E_SWITCH || kind == E_IMAGE))) || !enter(s, number))
		return;
	Style style;
	style_inside(s, number, outside->style, &style);
	if (!style.hidden && !style.flat && applies(s, n)) {
		Place here = *outside;
		here.style = &style;
		here.opacity = 1;
		move_place(&here);
		if (kind == E_USE) {
			double x = 0, y = 0;
			find_length(s, &here, n, A_X, ACROSS, &x);
			find_length(s, &here, n, A_Y, DOWN, &y);
			move_by(&here, x, y);
		}
		if (kind == E_SVG)
			draw_svg(s, t, number, &here, NULL);
		else
			draw_group(s, t, number, &here);
	}
	leave(s, number);
}

/* Draw icons like the stamps of Twemoji: a few shapes on a square, each in one
 * color. This doesn't build a document. Everything else is left to the general
 * renderer. */
#include "stamp.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <wasm_simd128.h>
#include "cover.h"
#include "path.h"

enum {
	SIDE = 36,                  /* of all such icons, in their own units */
	MOST_DEPTH = 8,
	LEVELS = 8,                 /* of coverage. Fewer colors make smaller files. */
};

/* Attributes and elements that it knows */
enum {
	FILL, FILL_OPACITY, FILL_RULE, CLIP_RULE, OPACITY, TRANSFORM, ID, SPACE, XLINK, XMLNS, VIEW_BOX,
	D, CX, CY, R, RX, RY, X, Y, WIDTH, HEIGHT, ATTRIBUTES,
};
static const Word attributes[ATTRIBUTES] = {
	WORD("fill"), WORD("fill-opacity"), WORD("fill-rule"), WORD("clip-rule"), WORD("opacity"), WORD("transform"), WORD("id"),
	WORD("xml:space"), WORD("xmlns:xlink"), WORD("xmlns"), WORD("viewBox"), WORD("d"), WORD("cx"), WORD("cy"), WORD("r"),
	WORD("rx"), WORD("ry"), WORD("x"), WORD("y"), WORD("width"), WORD("height"),
};
/* Those from PATH on are shapes. */
enum { SVG, G, PATH, RECT, CIRCLE, ELLIPSE, ELEMENTS, KINDS = 8 };
static const Word elements[KINDS] = { WORD("svg"), WORD("g"), WORD("path"), WORD("rect"), WORD("circle"), WORD("ellipse") };

#define BIT(i) (1u << (i))
enum {
	ANYWHERE = BIT(FILL) | BIT(FILL_OPACITY) | BIT(FILL_RULE) | BIT(CLIP_RULE) | BIT(ID) | BIT(SPACE) | BIT(XLINK),
	MOVABLE = ANYWHERE | BIT(TRANSFORM), SHAPE = MOVABLE | BIT(OPACITY),
};
static const unsigned allowed[KINDS] = {
	ANYWHERE | BIT(XMLNS) | BIT(VIEW_BOX), MOVABLE, SHAPE | BIT(D),
	SHAPE | BIT(X) | BIT(Y) | BIT(WIDTH) | BIT(HEIGHT) | BIT(RX) | BIT(RY),
	SHAPE | BIT(CX) | BIT(CY) | BIT(R), SHAPE | BIT(CX) | BIT(CY) | BIT(RX) | BIT(RY),
};

typedef struct {
	unsigned kind : 3;          /* These bits are enough for each table. */
	unsigned empty : 1;
	unsigned given;             /* one bit per attribute */
	struct {
		size_t at, length;      /* in the whole text */
	} values[ATTRIBUTES];
} Element;

/* What a shape takes over from the elements around it */
typedef struct {
	unsigned kind : 3;          /* of the element which these are from */
	int visible, even_odd;
	uint32_t color;             /* BGRA */
	double opacity;
	Transform place;
} Paint;

/* Skip one of these names. Returns its index, or count if there is none. */
static int
skip_name(Text *t, const Word *names, int count)
PROMISE(
	needs(TEXT(t) && count >= 0 && count <= ATTRIBUTES && object(names, sizeof(Word) * count))
	writes(t->at)
	gives(MOVES_ON(t) && returned >= 0 && returned <= count)
)
{
	const size_t start = t->at;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, t->at)
		keeps(i >= 0 && i <= count && t->at == start)
		lessens(count - i)
	)
	{
		if (skip_word(t, names[i].text, names[i].length)) {
			const int c = next_of(t);
			if (is_space(c) || c == '=' || c == '/' || c == '>')
				return i;
		}
		t->at = start;
	}
	return count;
}

/* Read a start tag behind its first character. */
static int
read_element(Text *t, Element *e)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)))
	writes(t->at, *e)
	gives(MOVES_ON(t))
)
{
	e->kind = skip_name(t, elements, ELEMENTS);
	e->given = 0;
	if (e->kind == ELEMENTS)
		return 0;
	for (;;)
	LOOP(writes(t->at, *e) keeps(READING(t)) lessens(REST(t)))
	{
		const int separate = is_space(next_of(t));
		skip_spaces(t);
		e->empty = skip(t, '/');
		if (skip(t, '>'))
			return 1;
		if (e->empty || !separate)
			return 0;
		const int name = skip_name(t, attributes, ATTRIBUTES);
		if (!(allowed[e->kind] & ~e->given & BIT(name)))
			return 0;
		skip_spaces(t);
		if (!skip(t, '='))
			return 0;
		skip_spaces(t);
		const int quote = next_of(t);
		if (quote != '"' && quote != '\'')
			return 0;
		e->values[name].at = ++t->at;
		while (next_of(t) != quote)
		LOOP(writes(t->at) keeps(READING(t)) lessens(REST(t)))
		{
			/* Entities could stand for anything. Not all bytes are valid. */
			const int c = next_of(t);
			if (c == '<' || c == '&' || c >= 127 || (c < ' ' && !is_space(c)))
				return 0;
			t->at++;
		}
		e->values[name].length = t->at;
		e->given |= BIT(name);
		t->at++;
	}
}

/* The value of an attribute, as a part of the text that the element is from.
 * It never reaches further than the text. */
static inline Text
value_of(const Text *t, const Element *e, int name)
{
	const size_t length = e->values[name].length < t->length ? e->values[name].length : t->length;
	return (Text) { t->data, e->values[name].at < length ? e->values[name].at : length, length };
}

static int
is(const Text *t, const Element *e, int name, const char *value, size_t n)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)) && name >= 0 && name < ATTRIBUTES && n <= 64 && object(value, n))
	writes()
)
{
	Text v = value_of(t, e, name);
	return skip_word(&v, value, n) && v.at == v.length;
}
#define IS(t, e, name, value) is(t, e, name, value, sizeof(value) - 1)

/* A number without a unit, or this value if there is none. NAN if it is
 * something else. */
static double
number(const Text *t, const Element *e, int name, double missing)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)) && name >= 0 && name < ATTRIBUTES)
	writes()
)
{
	if (!(e->given & BIT(name)))
		return missing;
	Text v = value_of(t, e, name);
	double n;
	return read_number(&v, &n) && at_end(&v) ? n : NAN;
}

static int
read_opacity(const Text *t, const Element *e, int name, double *opacity)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)) && name >= 0 && name < ATTRIBUTES && object(opacity, sizeof(double)))
	writes(*opacity)
)
{
	const double v = number(t, e, name, 1);
	*opacity = v > 0 ? v < 1 ? v : 1 : 0;
	return !isnan(v);
}

static int
read_paint(const Text *t, const Element *e, Paint *p)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)) && object(p, sizeof(Paint)))
	writes(*p)
)
{
	p->kind = e->kind;
	if (e->given & BIT(FILL)) {
		p->visible = !IS(t, e, FILL, "none");
		if (p->visible) {
			uint8_t c[4];
			Text v = value_of(t, e, FILL);
			if (!read_color(&v, c) || !at_end(&v) || c[3] != 255)
				return 0;
			p->color = c[2] | c[1] << 8 | (uint32_t) c[0] << 16 | 255u << 24;
		}
	}
	if (e->given & BIT(FILL_OPACITY) && !read_opacity(t, e, FILL_OPACITY, &p->opacity))
		return 0;
	if (e->given & BIT(FILL_RULE)) {
		p->even_odd = IS(t, e, FILL_RULE, "evenodd");
		if (!p->even_odd && !IS(t, e, FILL_RULE, "nonzero"))
			return 0;
	}
	if (e->given & BIT(TRANSFORM)) {
		Text v = value_of(t, e, TRANSFORM);
		Transform m;
		if (!read_transform(&v, &m))
			return 0;
		p->place = combine(&p->place, &m);
	}
	/* The clip rule has no effect outside of a clipPath. */
	return !(e->given & BIT(CLIP_RULE) && !IS(t, e, CLIP_RULE, "evenodd") && !IS(t, e, CLIP_RULE, "nonzero")) &&
		!(e->given & BIT(SPACE) && !IS(t, e, SPACE, "preserve")) &&
		!(e->given & BIT(XLINK) && !IS(t, e, XLINK, "http://www.w3.org/1999/xlink"));
}

/* A rectangle with round corners, or an ellipse if these are large enough */
static int
draw_box(Cover *cover, const Transform *m, double x, double y, double w, double h, double rx, double ry)
PROMISE(
	needs(COVER(cover) && INSIDE(cover) && object(m, sizeof(Transform)))
	writes(COVER_STATE(cover))
	gives(INSIDE(cover))
)
{
	if (isnan(x) || isnan(y) || !(w >= 0 && h >= 0 && rx >= 0 && ry >= 0))
		return 0;
	if (w == 0 || h == 0)
		return 1;
	rx = fmin(rx, w / 2);
	ry = fmin(ry, h / 2);
	if (rx == 0 || ry == 0)
		rx = ry = 0;
	/* The controls of a quarter of a circle are this far away from its ends. */
	const double kx = rx * 0.55228475, ky = ry * 0.55228475;
	const double r = x + w, b = y + h;
	const Point corners[4][4] = {
		{ { r - rx, y }, { r - rx + kx, y }, { r, y + ry - ky }, { r, y + ry } },
		{ { r, b - ry }, { r, b - ry + ky }, { r - rx + kx, b }, { r - rx, b } },
		{ { x + rx, b }, { x + rx - kx, b }, { x, b - ry + ky }, { x, b - ry } },
		{ { x, y + ry }, { x, y + ry - ky }, { x + rx - kx, y }, { x + rx, y } },
	};
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, COVER_STATE(cover)) keeps(i >= 0 && i <= 4 && INSIDE(cover)) lessens(4 - i))
	{
		Point p[4];
		for (int k = 0; k < 4; k++)
		COUNTS(k, 4, whole(p))
			p[k] = apply(m, corners[i][k]);
		if (i)
			cover_line(cover, p[0]);
		else
			cover_move(cover, p[0]);
		if (rx > 0)
			cover_cubic(cover, p[1], p[2], p[3]);
	}
	return 1;
}

static int
draw_path(Cover *cover, const Transform *m, const Text *d)
PROMISE(
	needs(COVER(cover) && INSIDE(cover) && object(m, sizeof(Transform)) && TEXT(d))
	writes(COVER_STATE(cover))
	gives(INSIDE(cover))
)
{
	Path path = { .text = *d };
	for (;;)
	LOOP(
		writes(PATH_STATE(&path), COVER_STATE(cover))
		keeps(READING(&path.text) && path.pieces >= 0 && path.pieces <= 8 && INSIDE(cover))
		/* Each step takes a character, or one piece of an arc. */
		lessens(REST(&path.text) * 9 + path.pieces)
	)
	{
		Point p[3] = { 0 };
		const int kind = path_step(&path, p);
		if (kind <= PATH_END)
			return kind == PATH_END;
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, whole(p))
			p[i] = apply(m, p[i]);
		switch (kind) {
		case PATH_MOVE:
			cover_move(cover, p[0]);
			break;
		case PATH_LINE:
			cover_line(cover, p[0]);
			break;
		case PATH_QUAD:
			cover_quad(cover, p[0], p[1]);
			break;
		case PATH_CUBIC:
			cover_cubic(cover, p[0], p[1], p[2]);
			break;
		case PATH_CLOSE:
			cover_close(cover);
			break;
		}
	}
}

static int
draw_shape(Cover *cover, const Text *t, const Element *e, const Transform *m)
PROMISE(
	needs(COVER(cover) && INSIDE(cover) && TEXT(t) && object(e, sizeof(Element)) && object(m, sizeof(Transform)))
	writes(COVER_STATE(cover))
	gives(INSIDE(cover))
)
{
	if (e->kind == PATH) {
		const Text d = value_of(t, e, D);
		return e->given & BIT(D) && draw_path(cover, m, &d);
	}
	if (e->kind == RECT) {
		const double rx = number(t, e, RX, number(t, e, RY, 0));
		return draw_box(cover, m, number(t, e, X, 0), number(t, e, Y, 0), number(t, e, WIDTH, 0), number(t, e, HEIGHT, 0),
			rx, number(t, e, RY, rx));
	}
	const int circle = e->kind == CIRCLE;
	const double rx = number(t, e, circle ? R : RX, NAN), ry = circle ? rx : number(t, e, RY, NAN);
	return draw_box(cover, m, number(t, e, CX, 0) - rx, number(t, e, CY, 0) - ry, 2 * rx, 2 * ry, rx, ry);
}

/* Color over what is there, with premultiplied alpha */
static uint32_t
over(uint32_t under, uint32_t color, unsigned alpha)
{
	uint32_t sum = 0;
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, sum)
		sum |= ((color >> 8 * i & 255) * alpha + (under >> 8 * i & 255) * (255 - alpha) + 127) / 255 << 8 * i;
	return sum;
}

/* Fill the pixels from `left` to `right` of a row, and clear their cells. */
static inline void
fill_row(uint32_t *cells, uint32_t *row, int left, int right, uint32_t color, int even_odd, const uint8_t alpha[LEVELS + 1])
PROMISE(
	needs(left >= 0 && left <= right && right <= MOST_STAMP && object(alpha, LEVELS + 1))
	needs(object(cells, sizeof(uint32_t) * right) && object(row, sizeof(uint32_t) * right))
	writes(whole(cells), whole(row))
)
{
	const v128_t four = wasm_u32x4_splat(color);
	uint32_t sum = 0;
	unsigned a = 0;
	int x = left;
	while (x < right)
	LOOP(writes(x, sum, a, whole(cells), whole(row)) keeps(x >= left && x <= right) lessens(right - x))
	{
		/* Most pixels are covered as much as the one on their left. */
		if (x + 4 <= right && !wasm_v128_any_true(wasm_v128_load(&cells[x]))) {
			if (a == 255)
				wasm_v128_store(&row[x], four);
			else if (a)
				for (int k = 0; k < 4; k++)
				COUNTS(k, 4, whole(row))
					row[x + k] = over(row[x + k], color, a);
			x += 4;
			continue;
		}
		if (cells[x]) {
			sum += cells[x];
			cells[x] = 0;
			/* A multiple of FULL is a complete turn of the outline. */
			uint32_t covered = sum >> 31 ? -sum : sum;
			if (even_odd) {
				covered &= 2 * FULL - 1;
				if (covered > FULL)
					covered = 2 * FULL - covered;
			} else if (covered > FULL) {
				covered = FULL;
			}
			a = alpha[(covered + FULL / LEVELS / 2) / (FULL / LEVELS)];
		}
		if (a == 255)
			row[x] = color;
		else if (a)
			row[x] = over(row[x], color, a);
		x++;
	}
}

/* Fill what the outline covers. This clears all cells. */
static void
fill(const Cover *c, const Paint *paint, double opacity, uint32_t *pixels)
PROMISE(
	needs(COVER(c) && INSIDE(c) && c->width <= MOST_STAMP && c->height <= MOST_STAMP)
	needs(object(paint, sizeof(Paint)) && object(pixels, sizeof(uint32_t) * c->width * c->height))
	writes(whole(c->cells), whole(pixels))
)
{
	uint8_t alpha[LEVELS + 1];
	for (int i = 0; i <= LEVELS; i++)
	COUNTS(i, LEVELS + 1, whole(alpha))
		alpha[i] = limited((i * 255 + LEVELS / 2) / LEVELS * (paint->visible ? opacity : 0) + 0.5, 255);
	for (int y = c->top; y < c->bottom && c->left < c->right; y++)
	COUNTS(y, c->bottom > c->top ? c->bottom : c->top, whole(c->cells), whole(pixels))
		fill_row(c->cells + y * (c->width + 2), pixels + y * c->width, c->left, c->right, paint->color, paint->even_odd, alpha);
}

/* Draw one shape. The opacity of an element blends it as a whole. For a single
 * shape, this is the same as an opacity of its color. */
static int
draw_element(const Text *t, const Element *e, const Paint *paint, Cover *cover, uint32_t *pixels)
PROMISE(
	needs(TEXT(t) && object(e, sizeof(Element)) && object(paint, sizeof(Paint)))
	needs(COVER(cover) && INSIDE(cover) && cover->width <= MOST_STAMP && cover->height <= MOST_STAMP)
	needs(object(pixels, sizeof(uint32_t) * cover->width * cover->height))
	writes(COVER_STATE(cover), whole(pixels))
	gives(INSIDE(cover))
)
{
	double opacity;
	if (!read_opacity(t, e, OPACITY, &opacity) || !draw_shape(cover, t, e, &paint->place))
		return 0;
	cover_close(cover);
	fill(cover, paint, paint->opacity * opacity, pixels);
	cover_begin(cover);
	return 1;
}

static int
draw(Text *t, Cover *cover, uint32_t *pixels)
PROMISE(
	needs(TEXT(t) && COVER(cover) && INSIDE(cover) && cover->width <= MOST_STAMP && cover->height <= MOST_STAMP)
	needs(object(pixels, sizeof(uint32_t) * cover->width * cover->height))
	writes(t->at, COVER_STATE(cover), whole(pixels))
	gives(MOVES_ON(t))
)
{
	/* open[0] is what the svg element starts with. The others are from the
	 * elements which are open. */
	const double scale = (double) cover->width / SIDE;
	Paint open[MOST_DEPTH + 1] = { { .visible = 1, .color = 255u << 24, .opacity = 1, .place = { scale, 0, 0, scale, 0, 0 } } };
	int depth = 0, seen = 0;
	while (!at_end(t))
	LOOP(
		writes(t->at, depth, seen, whole(open), COVER_STATE(cover), whole(pixels))
		keeps(READING(t) && depth >= 0 && depth <= MOST_DEPTH && INSIDE(cover))
		lessens(REST(t))
	)
	{
		if (!skip(t, '<'))
			return 0;
		if (skip(t, '/')) {
			if (!depth)
				return 0;
			const Word *name = &elements[open[depth--].kind];
			if (!skip_word(t, name->text, name->length))
				return 0;
			skip_spaces(t);
			if (!skip(t, '>'))
				return 0;
			continue;
		}
		Element e;
		if (!read_element(t, &e))
			return 0;
		Paint paint = open[depth];
		/* One svg element around everything, and nothing inside of shapes */
		if ((e.kind == SVG) == seen || (seen && (!depth || paint.kind > G)) || !read_paint(t, &e, &paint))
			return 0;
		if (e.kind == SVG && !(e.given & BIT(XMLNS) && IS(t, &e, XMLNS, "http://www.w3.org/2000/svg") &&
			e.given & BIT(VIEW_BOX) && IS(t, &e, VIEW_BOX, "0 0 36 36")))
			return 0;
		seen = 1;
		if (e.kind > G && !draw_element(t, &e, &paint, cover, pixels))
			return 0;
		if (!e.empty) {
			if (depth == MOST_DEPTH)
				return 0;
			open[++depth] = paint;
		}
	}
	return seen && !depth;
}

/* A color without the alpha that it is multiplied with */
static inline uint32_t
straight(uint32_t v, uint32_t a)
{
	v = (v * 255 + a / 2) / a;
	return v < 255 ? v : 255;
}

static void
make_straight(uint32_t *pixels, int count)
PROMISE(
	needs(count >= 0 && count <= MOST_STAMP * MOST_STAMP && object(pixels, sizeof(uint32_t) * count))
	writes(whole(pixels))
)
{
	int i = 0;
	while (i < count)
	LOOP(writes(i, whole(pixels)) keeps(i >= 0 && i <= count) lessens(count - i))
	{
		/* Skip those with an opacity of 0 or 255. */
		if (i + 4 <= count && !wasm_v128_any_true(wasm_v128_and(
			wasm_i32x4_add(wasm_v128_load(&pixels[i]), wasm_u32x4_const_splat(1 << 24)), wasm_u32x4_const_splat(254u << 24)))) {
			i += 4;
			continue;
		}
		const uint32_t v = pixels[i], a = v >> 24;
		if (a > 0 && a < 255)
			pixels[i] = straight(v & 255, a) | straight(v >> 8 & 255, a) << 8 | straight(v >> 16 & 255, a) << 16 | a << 24;
		i++;
	}
}

int
draw_stamp(const uint8_t *data, size_t length, uint32_t *pixels, int edge)
{
	if (length > MOST_STAMP_BYTES)
		return 415;
	Cover cover = { .cells = calloc((edge + 2) * edge, sizeof(uint32_t)), .width = edge, .height = edge };
	if (!cover.cells)
		return 413;
	memset(pixels, 0, sizeof(uint32_t) * edge * edge);
	cover_begin(&cover);
	Text t = { (const char *) data, 0, length };
	const int complete = draw(&t, &cover, pixels);
	free(cover.cells);
	if (!complete)
		return 415;
	make_straight(pixels, edge * edge);
	return 0;
}

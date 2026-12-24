#include "style.h"
#include <math.h>
#include <string.h>

enum { BLACK = 0xff000000 };

const Style initial_style = {
	.all = {
		.size = 12, .color = BLACK, .fill = { .kind = PAINT_COLOR, .color = BLACK }, .fill_opacity = 1, .stroke_opacity = 1,
		.order = { ORDER_FILL, ORDER_STROKE, ORDER_MARKERS }, .visible = 1, .linear_filter = 1, .miter_limit = 4, .width = { 1, 0 },
		.kerning = 1,
	},
	.opacity = 1, .overflows = 1, .stop = BLACK, .flood = BLACK, .light = 0xffffffff, .stop_opacity = 1, .flood_opacity = 1,
	.transform = { 1, 0, 0, 1, 0, 0 },
};

/* ---- Values ---- */

int
read_length(Text *t, double size, Length *l)
{
	double v;
	if (!read_number(t, &v))
		return 0;
	l->relative = 0;
	if (skip(t, '%')) {
		v /= 100;
		l->relative = 1;
	} else if (SKIP_WORD(t, "em")) {
		v *= size;
	} else if (SKIP_WORD(t, "ex")) {
		v *= size / 2;
	} else if (SKIP_WORD(t, "in")) {
		v *= 96;
	} else if (SKIP_WORD(t, "cm")) {
		v *= 96 / 2.54;
	} else if (SKIP_WORD(t, "mm")) {
		v *= 96 / 25.4;
	} else if (SKIP_WORD(t, "pt")) {
		v *= 96. / 72;
	} else if (SKIP_WORD(t, "pc")) {
		v *= 96. / 6;
	} else {
		SKIP_WORD(t, "px");
	}
	l->value = v;
	return isfinite(v);
}

/* A length and nothing else */
static int
set_length(const Document *d, Range value, double size, Length *l)
{
	Text t = text_of(d, value);
	Length found;
	if (!read_length(&t, size, &found) || !at_end(&t))
		return 0;
	*l = found;
	return 1;
}

int
read_part(const Document *d, Range value, double *part)
{
	Text t = text_of(d, value);
	double v;
	if (!read_number(&t, &v))
		return 0;
	if (skip(&t, '%'))
		v /= 100;
	if (!at_end(&t))
		return 0;
	*part = fmin(fmax(v, 0), 1);
	return 1;
}

static int
set_number(const Document *d, Range value, double *number)
{
	Text t = text_of(d, value);
	double v;
	if (!read_number(&t, &v) || !at_end(&t))
		return 0;
	*number = v;
	return 1;
}

int
choose(const Document *d, Range value, const char *words, uint8_t *which)
{
	const Text v = text_of(d, value);
	const size_t n = v.length - v.at;
	for (int i = 0; *words; i++) {
		const size_t length = strcspn(words, " ");
		if (length == n && !memcmp(words, v.data + v.at, n)) {
			*which = i;
			return 1;
		}
		words += length + (words[length] == ' ');
	}
	return 0;
}

/* The same for a list in which every second word means yes */
static int
decide(const Document *d, Range value, const char *words, uint8_t *yes)
{
	uint8_t which;
	if (!choose(d, value, words, &which))
		return 0;
	*yes = which & 1;
	return 1;
}

static int
set_spacing(const Document *d, Range value, double size, Length *l)
{
	if (range_is(d, value, "normal")) {
		*l = (Length) { 0, 0 };
		return 1;
	}
	return set_length(d, value, size, l);
}

int
read_link(Text *t, Range *name)
{
	skip_spaces(t);
	if (!SKIP_WORD(t, "url("))
		return 0;
	skip_spaces(t);
	const int quote = next_of(t) == '"' || next_of(t) == '\'' ? next_of(t) : ')';
	if (quote != ')') {
		t->at++;
		skip_spaces(t);
	}
	if (!skip(t, '#'))
		return 0;
	const size_t at = t->at;
	while (next_of(t) >= 0 && next_of(t) != quote)
		t->at++;
	size_t end = t->at;
	while (end > at && is_space(t->data[end - 1]))
		end--;
	*name = (Range) { at, end - at };
	if (!skip(t, quote))
		return 0;
	skip_spaces(t);
	return quote == ')' || skip(t, ')');
}

static int
set_link(const Document *d, Range value, uint32_t *node)
{
	Text t = text_of(d, value);
	Range name;
	if (read_link(&t, &name) && at_end(&t)) {
		*node = node_named(d, name);
		return 1;
	}
	/* Links to other files lead to nothing. */
	t = text_of(d, value);
	if (!range_is(d, value, "none") && !SKIP_WORD(&t, "url("))
		return 0;
	*node = 0;
	return 1;
}

static int
set_color(const Document *d, Range value, uint32_t current, uint32_t *color)
{
	if (range_is(d, value, "currentColor") || range_is(d, value, "currentcolor")) {
		*color = current;
		return 1;
	}
	Text t = text_of(d, value);
	uint8_t c[4];
	if (!read_color(&t, c) || !at_end(&t))
		return 0;
	*color = c[0] | c[1] << 8 | c[2] << 16 | (uint32_t) c[3] << 24;
	return 1;
}

/* A paint which isn't a link */
static int
set_plain_paint(const Document *d, Range value, Paint *p)
{
	Paint found = { PAINT_NONE, PAINT_NONE, 0, 0 };
	if (range_is(d, value, "context-fill")) {
		found.kind = PAINT_CONTEXT_FILL;
	} else if (range_is(d, value, "context-stroke")) {
		found.kind = PAINT_CONTEXT_STROKE;
	} else if (range_is(d, value, "currentColor") || range_is(d, value, "currentcolor")) {
		found.kind = PAINT_CURRENT;
	} else if (!range_is(d, value, "none")) {
		found.kind = PAINT_COLOR;
		if (!set_color(d, value, 0, &found.color))
			return 0;
	}
	*p = found;
	return 1;
}

/* A link can have another paint behind it, for when there is no such element.
 * With more links between them nothing is drawn then. */
static int
set_paint(const Document *d, Range value, Paint *p)
{
	Paint found = { PAINT_NONE, PAINT_NONE, 0, 0 };
	Text t = text_of(d, value), rest = t;
	Range name, first = { 0, 0 };
	int links = 0;
	while (read_link(&rest, &name)) {
		if (!links)
			first = name;
		links += links < 2;
		skip_spaces(&rest);
		t.at = rest.at;
	}
	if ((!links || t.at < t.length) && !set_plain_paint(d, (Range) { t.at, t.length - t.at }, &found))
		return 0;
	if (links) {
		found.other = links == 1 ? found.kind : PAINT_LINK;
		found.kind = PAINT_LINK;
		found.link = node_named(d, first);
	}
	*p = found;
	return 1;
}

static int
set_size(const Document *d, Range value, double parent, double *size)
{
	/* Each step is a factor of 1.2. */
	static const char names[] = "xx-small x-small small medium large x-large xx-large smaller larger";
	static const int8_t steps[] = { -3, -2, -1, 0, 1, 2, 3, -1, 1 };
	uint8_t which;
	Length l;
	if (choose(d, value, names, &which))
		*size = parent * pow(1.2, steps[which]);
	else if (set_length(d, value, parent, &l))
		*size = l.relative ? l.value * parent : l.value;
	else
		return 0;
	return 1;
}

static int
set_transform(const Document *d, Range value, Style *s)
{
	Text t = text_of(d, value);
	Transform m = unchanged;
	if (!range_is(d, value, "none") && !read_transform(&t, &m))
		return 0;
	const double x = hypot(m.a, m.b), y = hypot(m.c, m.d);
	s->flat = !(x > 1e-7 && y > 1e-7 && isfinite(x) && isfinite(y) && isfinite(m.e) && isfinite(m.f));
	s->transform = s->flat ? unchanged : m;
	return 1;
}

/* One or two of: a length, or a word for a side */
static int
set_origin(const Document *d, Range value, double size, Style *s)
{
	static const Word words[5] = { WORD("left"), WORD("right"), WORD("top"), WORD("bottom"), WORD("center") };
	Text t = text_of(d, value);
	Length found[3] = { { 0.5, 1 }, { 0.5, 1 }, { 0, 0 } };
	int which[3] = { 4, 4, 4 }, count = 0;
	for (; count < 3 && !at_end(&t); count++) {
		int i = 0;
		while (i < 5 && !skip_word(&t, words[i].text, words[i].length))
			i++;
		which[count] = i;
		if (i < 5)
			found[count] = (Length) { i == 4 ? 0.5 : i & 1, 1 };
		else if (!read_length(&t, size, &found[count]))
			return 0;
		skip(&t, ',');
	}
	if (!count || !at_end(&t))
		return 0;
	/* Words can be in any order. */
	const int swapped = which[0] == 2 || which[0] == 3 || (count > 1 && which[1] < 2);
	if (swapped && (which[0] < 2 || (which[0] == 5 && count > 1) || (count > 1 && (which[1] == 2 || which[1] == 3 || which[1] == 5))))
		return 0;
	s->origin[0] = found[swapped];
	s->origin[1] = found[!swapped];
	s->has_origin = 1;
	return 1;
}

static int
set_order(const Document *d, Range value, uint8_t order[3])
{
	Text t = text_of(d, value);
	uint8_t found[3] = { ORDER_FILL, ORDER_STROKE, ORDER_MARKERS };
	int count = range_is(d, value, "normal") && skip_word(&t, "normal", 6) ? 3 : 0;
	while (count < 3 && !at_end(&t)) {
		const int kind = SKIP_WORD(&t, "fill") ? ORDER_FILL : SKIP_WORD(&t, "stroke") ? ORDER_STROKE :
			SKIP_WORD(&t, "markers") ? ORDER_MARKERS : 3;
		/* It is still among the rest, unless it is there twice. */
		int i = count;
		while (i < 3 && found[i] != kind)
			i++;
		if (i == 3)
			return 0;
		for (; i > count; i--)
			found[i] = found[i - 1];
		found[count++] = kind;
	}
	if (!at_end(&t))
		return 0;
	memcpy(order, found, sizeof(found));
	return 1;
}

static int
set_display(const Document *d, Range value, uint8_t *hidden)
{
	uint8_t which;
	if (!choose(d, value, "none inline block inline-block list-item run-in compact marker contents flow-root flex inline-flex grid "
		"inline-grid table inline-table table-row-group table-header-group table-footer-group table-row table-column-group "
		"table-column table-cell table-caption", &which))
		return 0;
	*hidden = !which;
	return 1;
}

/* "none", or lengths that find_stroke() reads again */
static int
set_dashes(const Document *d, Range value, double size, Style *s)
{
	Text t = text_of(d, value);
	Length l;
	while (!range_is(d, value, "none") && !at_end(&t)) {
		if (!read_length(&t, size, &l))
			return 0;
		skip_spaces(&t);
		skip(&t, ',');
	}
	s->all.dashes = value;
	s->all.dash_size = size;
	return 1;
}

static int
set_shift(const Document *d, Range value, double size, Range *shift)
{
	Length l;
	uint8_t which;
	if (!choose(d, value, "baseline sub super", &which) && !set_length(d, value, size, &l))
		return 0;
	*shift = value;
	return 1;
}

/* The lines of text-decoration. It can have a color and more next to them. */
static int
set_decoration(const Document *d, Range value, uint8_t *lines)
{
	Text t = text_of(d, value);
	uint8_t found = 0;
	int valid = 0;
	while (skip_spaces(&t), t.at < t.length) {
		const size_t at = t.at;
		while (t.at < t.length && !is_space(t.data[t.at]))
			t.at++;
		uint8_t which;
		if (choose(d, (Range) { at, t.at - at }, "none blink underline overline line-through", &which)) {
			found |= which < 2 ? 0 : which == 2 ? UNDERLINE : which == 3 ? OVERLINE : LINE_THROUGH;
			valid = 1;
		}
	}
	*lines = found;
	return valid;
}

/* ---- Functions like blur(5px) ---- */

/* Read a length without a percentage. Returns whether there is one. */
static int
read_distance(Text *t, const Style *s, double *v)
{
	Length l;
	if (!read_length(t, s->all.size, &l) || l.relative)
		return 0;
	*v = l.value;
	return 1;
}

/* Read a color if there is one. */
static int
read_shade(Text *t, const Style *s, uint32_t *color)
{
	skip_spaces(t);
	Text other = *t;
	uint8_t c[4];
	if (SKIP_WORD(t, "currentColor") || SKIP_WORD(t, "currentcolor")) {
		*color = s->all.color;
		return 1;
	}
	if (!read_color(&other, c))
		return 0;
	*color = c[0] | c[1] << 8 | c[2] << 16 | (uint32_t) c[3] << 24;
	*t = other;
	return 1;
}

/* Two or three lengths, with a color in front of them or behind them */
static int
read_shadow(Text *t, const Style *s, double v[3], uint32_t *color)
{
	*color = s->all.color;
	const int colored = read_shade(t, s, color);
	int count = 0;
	while (count < 3 && read_distance(t, s, &v[count]))
		count++;
	if (count < 2 || v[2] < 0)
		return 0;
	if (!colored)
		read_shade(t, s, color);
	return 1;
}

static int
read_angle(Text *t, double *degrees)
{
	if (!read_number(t, degrees))
		return 0;
	if (SKIP_WORD(t, "deg"))
		return 1;
	if (SKIP_WORD(t, "grad"))
		*degrees *= 0.9;
	else if (SKIP_WORD(t, "rad"))
		*degrees *= 180 / 3.14159265358979323846;
	else if (SKIP_WORD(t, "turn"))
		*degrees *= 360;
	else
		return *degrees == 0;
	return 1;
}

int
read_effect(Text *t, const Style *s, Effect *e)
{
	static const Word words[] = {
		[EFFECT_BLUR] = WORD("blur("), [EFFECT_SHADOW] = WORD("drop-shadow("), [EFFECT_TURN] = WORD("hue-rotate("),
		[EFFECT_BRIGHTNESS] = WORD("brightness("), [EFFECT_CONTRAST] = WORD("contrast("), [EFFECT_GRAY] = WORD("grayscale("),
		[EFFECT_INVERT] = WORD("invert("), [EFFECT_OPACITY] = WORD("opacity("), [EFFECT_SATURATE] = WORD("saturate("),
		[EFFECT_SEPIA] = WORD("sepia("),
	};
	enum { COUNT = sizeof(words) / sizeof(words[0]) };
	int kind = 0;
	while (kind < COUNT && !skip_word(t, words[kind].text, words[kind].length))
		kind++;
	if (kind == COUNT)
		return 0;
	*e = (Effect) { .kind = kind, .values = { kind > EFFECT_TURN, 0, 0 } };
	double *v = e->values;
	skip_spaces(t);
	if (kind == EFFECT_SHADOW) {
		if (!read_shadow(t, s, v, &e->color))
			return 0;
	} else if (next_of(t) != ')') {
		if (kind == EFFECT_BLUR ? !read_distance(t, s, v) : kind == EFFECT_TURN ? !read_angle(t, v) : !read_number(t, v))
			return 0;
		if (kind > EFFECT_TURN && skip(t, '%'))
			v[0] /= 100;
		if (kind != EFFECT_TURN && !(v[0] >= 0))
			return 0;
	}
	skip_spaces(t);
	return skip(t, ')') && fabs(v[0]) < 1e30 && fabs(v[1]) < 1e30 && v[2] < 1e30;
}

/* "none", or links and functions that open_filter() reads again */
static int
set_filter(const Document *d, Range value, Style *s)
{
	Text t = text_of(d, value);
	Effect e;
	if (range_is(d, value, "none")) {
		s->filter = (Range) { 0, 0 };
		return 1;
	}
	while (!at_end(&t)) {
		Text other = t;
		Range name;
		if (read_link(&other, &name))
			t = other;
		else if (!read_effect(&t, s, &e))
			return 0;
	}
	s->filter = value;
	return 1;
}

/* ---- Properties ---- */

/* In the order of the constants */
static const char blend_modes[] = "normal multiply screen overlay darken lighten color-dodge color-burn hard-light soft-light "
	"difference exclusion hue saturation color luminosity plus-lighter";
static const char baselines[] = "auto ideographic alphabetic hanging mathematical central middle text-after-edge text-before-edge";
static const char alignments[] = "auto ideographic alphabetic hanging mathematical central middle text-after-edge text-before-edge "
	"after-edge before-edge baseline";

/* Set one property. If there is a style to take it `from`, the value doesn't
 * matter. Returns whether it is valid. Otherwise, nothing has changed. */
static int
set_property(const Document *d, int name, Range v, const Style *from, Style *s)
{
	const double size = s->all.size;
#define SET(member, read) \
	do { \
		if (!from) \
			return read; \
		s->member = from->member; \
		return 1; \
	} while (0)
	switch (name) {
	case A_COLOR:
		SET(all.color, set_color(d, v, s->all.color, &s->all.color));
	case A_FONT_SIZE:
		SET(all.size, set_size(d, v, size, &s->all.size));
	case A_FILL:
		SET(all.fill, set_paint(d, v, &s->all.fill));
	case A_FILL_OPACITY:
		SET(all.fill_opacity, read_part(d, v, &s->all.fill_opacity));
	case A_FILL_RULE:
		SET(all.fill_even_odd, choose(d, v, "nonzero evenodd", &s->all.fill_even_odd));
	case A_CLIP_RULE:
		SET(all.clip_even_odd, choose(d, v, "nonzero evenodd", &s->all.clip_even_odd));
	case A_STROKE:
		SET(all.stroke, set_paint(d, v, &s->all.stroke));
	case A_STROKE_OPACITY:
		SET(all.stroke_opacity, read_part(d, v, &s->all.stroke_opacity));
	case A_STROKE_WIDTH:
		SET(all.width, set_length(d, v, size, &s->all.width));
	case A_STROKE_LINECAP:
		SET(all.cap, choose(d, v, "butt round square", &s->all.cap));
	case A_STROKE_LINEJOIN:
		SET(all.join, choose(d, v, "miter miter-clip round bevel", &s->all.join));
	case A_STROKE_MITERLIMIT:
		SET(all.miter_limit, set_number(d, v, &s->all.miter_limit));
	case A_STROKE_DASHARRAY:
		if (from)
			s->all.dash_size = from->all.dash_size;
		SET(all.dashes, set_dashes(d, v, size, s));
	case A_STROKE_DASHOFFSET:
		SET(all.dash_offset, set_length(d, v, size, &s->all.dash_offset));
	case A_PAINT_ORDER:
		if (!from)
			return set_order(d, v, s->all.order);
		memcpy(s->all.order, from->all.order, sizeof(s->all.order));
		return 1;
	case A_MARKER_START:
		SET(all.markers[0], set_link(d, v, &s->all.markers[0]));
	case A_MARKER_MID:
		SET(all.markers[1], set_link(d, v, &s->all.markers[1]));
	case A_MARKER_END:
		SET(all.markers[2], set_link(d, v, &s->all.markers[2]));
	case A_VISIBILITY:
		SET(all.visible, decide(d, v, "hidden visible collapse", &s->all.visible));
	case A_SHAPE_RENDERING:
		SET(all.crisp, decide(d, v, "auto optimizeSpeed geometricPrecision crispEdges", &s->all.crisp));
	case A_TEXT_RENDERING:
		SET(all.crisp_text, decide(d, v, "auto optimizeSpeed geometricPrecision - optimizeLegibility", &s->all.crisp_text));
	case A_IMAGE_RENDERING:
		SET(all.sharp, decide(d, v, "auto optimizeSpeed optimizeQuality crisp-edges smooth pixelated high-quality", &s->all.sharp));
	case A_COLOR_INTERPOLATION:
		SET(all.linear, choose(d, v, "sRGB linearRGB", &s->all.linear));
	case A_COLOR_INTERPOLATION_FILTERS:
		SET(all.linear_filter, choose(d, v, "sRGB linearRGB", &s->all.linear_filter));
	case A_LETTER_SPACING:
		SET(all.letter_spacing, set_spacing(d, v, size, &s->all.letter_spacing));
	case A_WORD_SPACING:
		SET(all.word_spacing, set_spacing(d, v, size, &s->all.word_spacing));
	case A_TEXT_ANCHOR:
		SET(all.anchor, choose(d, v, "start middle end", &s->all.anchor));
	case A_DOMINANT_BASELINE:
		SET(all.baseline, choose(d, v, baselines, &s->all.baseline));
	case A_WRITING_MODE:
		SET(all.vertical, decide(d, v, "horizontal-tb tb lr-tb tb-rl lr vertical-rl rl vertical-lr rl-tb", &s->all.vertical));
	case A_FONT_KERNING:
		SET(all.kerning, decide(d, v, "none auto - normal", &s->all.kerning));
	case A_KERNING:
		SET(all.kerning, (s->all.kerning = !range_is(d, v, "0"), 1));
	case A_OPACITY:
		SET(opacity, read_part(d, v, &s->opacity));
	case A_CLIP_PATH:
		SET(clip, set_link(d, v, &s->clip));
	case A_MASK:
		SET(mask, set_link(d, v, &s->mask));
	case A_FILTER:
		SET(filter, set_filter(d, v, s));
	case A_DISPLAY:
		SET(hidden, set_display(d, v, &s->hidden));
	case A_OVERFLOW:
		SET(overflows, decide(d, v, "hidden visible scroll auto clip", &s->overflows));
	case A_ISOLATION:
		SET(isolated, choose(d, v, "auto isolate", &s->isolated));
	case A_MIX_BLEND_MODE:
		SET(blend, choose(d, v, blend_modes, &s->blend));
	case A_MASK_TYPE:
		SET(by_alpha, choose(d, v, "luminance alpha", &s->by_alpha));
	case A_TEXT_DECORATION:
		SET(decoration, set_decoration(d, v, &s->decoration));
	case A_ALIGNMENT_BASELINE:
		SET(alignment, choose(d, v, alignments, &s->alignment));
	case A_BASELINE_SHIFT:
		SET(shift, set_shift(d, v, size, &s->shift));
	case A_STOP_COLOR:
		SET(stop, set_color(d, v, s->all.color, &s->stop));
	case A_FLOOD_COLOR:
		SET(flood, set_color(d, v, s->all.color, &s->flood));
	case A_LIGHTING_COLOR:
		SET(light, set_color(d, v, s->all.color, &s->light));
	case A_BACKGROUND_COLOR:
		SET(background, set_color(d, v, s->all.color, &s->background));
	case A_STOP_OPACITY:
		SET(stop_opacity, read_part(d, v, &s->stop_opacity));
	case A_FLOOD_OPACITY:
		SET(flood_opacity, read_part(d, v, &s->flood_opacity));
	case A_TRANSFORM:
		SET(transform, set_transform(d, v, s));
	case A_TRANSFORM_ORIGIN:
		if (from)
			memcpy(s->origin, from->origin, sizeof(s->origin));
		SET(has_origin, set_origin(d, v, size, s));
	default:
		return 1;
	}
#undef SET
}

/* Words that every property can have. An empty value is the initial one. */
enum { GENERAL_INITIAL, GENERAL_INHERIT, GENERAL_NOTHING };
static int
is_general(const Document *d, Range value, uint8_t *which)
{
	*which = GENERAL_INITIAL;
	return !value.length || choose(d, value, "initial inherit unset revert revert-layer", which);
}

int
is_valid(const Document *d, int name, Range value)
{
	Style any = initial_style;
	uint8_t which;
	return is_general(d, value, &which) || set_property(d, name, value, NULL, &any);
}

void
find_style(const Sheet *sheet, const Document *d, uint32_t number, const Style *parent, Style *s)
{
	Properties p;
	find_properties(sheet, d, number, &p);
	*s = initial_style;
	s->all = parent->all;
	const Node *n = node_at(d, number);
	s->overflows = !(n->kind == E_SYMBOL || n->kind == E_MARKER || n->kind == E_PATTERN || n->kind == E_IMAGE ||
		(n->kind == E_SVG && n->parent));
	/* Others depend on the color and the size of the font. */
	for (int first = 1; first >= 0; first--) {
		for (int i = 0; i < p.count && i < MOST_PROPERTIES; i++) {
			const int name = p.given[i].name;
			const Range v = p.given[i].value;
			if ((name == A_COLOR || name == A_FONT_SIZE) != first)
				continue;
			uint8_t which;
			if (!is_general(d, v, &which))
				set_property(d, name, v, NULL, s);
			else if (which < GENERAL_NOTHING)
				set_property(d, name, v, which == GENERAL_INITIAL ? &initial_style : parent, s);
		}
	}
	s->all.decorated |= s->decoration;
}

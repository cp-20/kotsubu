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

void
read_part(const Document *d, Range value, double *part)
{
	Length l;
	Text t = text_of(d, value);
	double v;
	if (!read_number(&t, &v))
		return;
	l.value = skip(&t, '%') ? v / 100 : v;
	if (at_end(&t))
		*part = fmin(fmax(l.value, 0), 1);
}

static void
set_positive(const Document *d, Range value, double *number)
{
	Text t = text_of(d, value);
	double v;
	if (read_number(&t, &v) && at_end(&t))
		*number = v;
}

void
choose(const Document *d, Range value, const char *words, uint8_t *which)
{
	const Text v = text_of(d, value);
	const size_t n = v.length - v.at;
	for (int i = 0; *words; i++) {
		const size_t length = strcspn(words, " ");
		if (length == n && !memcmp(words, v.data + v.at, n)) {
			*which = i;
			return;
		}
		words += length + (words[length] == ' ');
	}
}

/* The same for a list in which every second word means yes */
static void
decide(const Document *d, Range value, const char *words, uint8_t *yes)
{
	uint8_t which = 255;
	choose(d, value, words, &which);
	if (which < 255)
		*yes = which & 1;
}

/* Everything else is "normal". */
static void
set_spacing(const Document *d, Range value, double size, Length *l)
{
	if (!set_length(d, value, size, l))
		*l = (Length) { 0, 0 };
}

/* Read "url(#name)". */
static int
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

uint32_t
linked_node(const Document *d, Range value)
{
	Text t = text_of(d, value);
	Range name;
	return read_link(&t, &name) && at_end(&t) ? node_named(d, name) : 0;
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

static int
set_paint(const Document *d, Range value, Paint *p)
{
	Paint found = { PAINT_NONE, PAINT_NONE, 0, 0 };
	Text t = text_of(d, value);
	Range name;
	if (read_link(&t, &name)) {
		skip_spaces(&t);
		Paint other = found;
		if (t.at < t.length && !set_paint(d, (Range) { t.at, t.length - t.at }, &other))
			return 0;
		found.kind = PAINT_LINK;
		found.link = node_named(d, name);
		found.other = other.kind;
		found.color = other.color;
	} else if (range_is(d, value, "context-fill")) {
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

static void
set_size(const Document *d, Range value, double parent, double *size)
{
	/* Each step is a factor of 1.2. */
	static const char names[] = "xx-small x-small small medium large x-large xx-large smaller larger";
	static const int8_t steps[] = { -3, -2, -1, 0, 1, 2, 3, -1, 1 };
	uint8_t which = 255;
	choose(d, value, names, &which);
	Length l;
	if (which < sizeof(steps))
		*size = parent * pow(1.2, steps[which]);
	else if (set_length(d, value, parent, &l))
		*size = l.relative ? l.value * parent : l.value;
}

static void
set_transform(const Document *d, Range value, Style *s)
{
	Text t = text_of(d, value);
	Transform m;
	s->transform = unchanged;
	if (range_is(d, value, "none") || !read_transform(&t, &m))
		return;
	const double x = hypot(m.a, m.b), y = hypot(m.c, m.d);
	if (x > 1e-7 && y > 1e-7 && isfinite(x) && isfinite(y) && isfinite(m.e) && isfinite(m.f))
		s->transform = m;
	else
		s->flat = 1;
}

/* One or two of: a length, or a word for a side */
static void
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
			return;
		skip(&t, ',');
	}
	if (!count || !at_end(&t))
		return;
	/* Words can be in any order. */
	const int swapped = which[0] == 2 || which[0] == 3 || (count > 1 && which[1] < 2);
	if (swapped && (which[0] < 2 || (which[0] == 5 && count > 1) || (count > 1 && (which[1] == 2 || which[1] == 3 || which[1] == 5))))
		return;
	s->origin[0] = found[swapped];
	s->origin[1] = found[!swapped];
	s->has_origin = 1;
}

static void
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
			return;
		for (; i > count; i--)
			found[i] = found[i - 1];
		found[count++] = kind;
	}
	if (at_end(&t))
		memcpy(order, found, sizeof(found));
}

/* The words of text-decoration */
static uint8_t
read_decoration(const Document *d, Range value)
{
	Text t = text_of(d, value);
	uint8_t found = 0;
	while (skip_spaces(&t), t.at < t.length) {
		const size_t at = t.at;
		while (t.at < t.length && !is_space(t.data[t.at]))
			t.at++;
		const Range word = { at, t.at - at };
		found |= range_is(d, word, "underline") ? UNDERLINE : range_is(d, word, "overline") ? OVERLINE :
			range_is(d, word, "line-through") ? LINE_THROUGH : 0;
	}
	return found;
}

/* ---- Properties ---- */

/* In the order of the constants */
static const char blend_modes[] = "normal multiply screen overlay darken lighten color-dodge color-burn hard-light soft-light "
	"difference exclusion hue saturation color luminosity plus-lighter";
static const char baselines[] = "auto ideographic alphabetic hanging mathematical central middle text-after-edge text-before-edge";
static const char alignments[] = "auto ideographic alphabetic hanging mathematical central middle text-after-edge text-before-edge "
	"after-edge before-edge baseline";

/* Set one property. If there is a style to take it `from`, the value doesn't
 * matter. */
static void
set_property(const Document *d, int name, Range v, const Style *from, Style *s)
{
	const double size = s->all.size;
#define SET(member, read) \
	do { \
		if (from) \
			s->member = from->member; \
		else \
			read; \
	} while (0)
	switch (name) {
	case A_FILL:
		SET(all.fill, set_paint(d, v, &s->all.fill));
		break;
	case A_FILL_OPACITY:
		SET(all.fill_opacity, read_part(d, v, &s->all.fill_opacity));
		break;
	case A_FILL_RULE:
		SET(all.fill_even_odd, choose(d, v, "nonzero evenodd", &s->all.fill_even_odd));
		break;
	case A_CLIP_RULE:
		SET(all.clip_even_odd, choose(d, v, "nonzero evenodd", &s->all.clip_even_odd));
		break;
	case A_STROKE:
		SET(all.stroke, set_paint(d, v, &s->all.stroke));
		break;
	case A_STROKE_OPACITY:
		SET(all.stroke_opacity, read_part(d, v, &s->all.stroke_opacity));
		break;
	case A_STROKE_WIDTH:
		SET(all.width, set_length(d, v, size, &s->all.width));
		break;
	case A_STROKE_LINECAP:
		SET(all.cap, choose(d, v, "butt round square", &s->all.cap));
		break;
	case A_STROKE_LINEJOIN:
		SET(all.join, choose(d, v, "miter miter-clip round bevel", &s->all.join));
		break;
	case A_STROKE_MITERLIMIT:
		SET(all.miter_limit, set_positive(d, v, &s->all.miter_limit));
		break;
	case A_STROKE_DASHARRAY:
		SET(all.dash_size, s->all.dash_size = size);
		SET(all.dashes, s->all.dashes = v);
		break;
	case A_STROKE_DASHOFFSET:
		SET(all.dash_offset, set_length(d, v, size, &s->all.dash_offset));
		break;
	case A_PAINT_ORDER:
		if (from)
			memcpy(s->all.order, from->all.order, sizeof(s->all.order));
		else
			set_order(d, v, s->all.order);
		break;
	case A_MARKER_START:
		SET(all.markers[0], s->all.markers[0] = linked_node(d, v));
		break;
	case A_MARKER_MID:
		SET(all.markers[1], s->all.markers[1] = linked_node(d, v));
		break;
	case A_MARKER_END:
		SET(all.markers[2], s->all.markers[2] = linked_node(d, v));
		break;
	case A_VISIBILITY:
		SET(all.visible, decide(d, v, "hidden visible collapse", &s->all.visible));
		break;
	case A_SHAPE_RENDERING:
		SET(all.crisp, decide(d, v, "auto optimizeSpeed geometricPrecision crispEdges", &s->all.crisp));
		break;
	case A_TEXT_RENDERING:
		SET(all.crisp_text, decide(d, v, "auto optimizeSpeed geometricPrecision - optimizeLegibility", &s->all.crisp_text));
		break;
	case A_IMAGE_RENDERING:
		SET(all.sharp, decide(d, v, "auto optimizeSpeed optimizeQuality crisp-edges smooth pixelated high-quality", &s->all.sharp));
		break;
	case A_COLOR_INTERPOLATION:
		SET(all.linear, choose(d, v, "sRGB linearRGB", &s->all.linear));
		break;
	case A_COLOR_INTERPOLATION_FILTERS:
		SET(all.linear_filter, choose(d, v, "sRGB linearRGB", &s->all.linear_filter));
		break;
	case A_LETTER_SPACING:
		SET(all.letter_spacing, set_spacing(d, v, size, &s->all.letter_spacing));
		break;
	case A_WORD_SPACING:
		SET(all.word_spacing, set_spacing(d, v, size, &s->all.word_spacing));
		break;
	case A_TEXT_ANCHOR:
		SET(all.anchor, choose(d, v, "start middle end", &s->all.anchor));
		break;
	case A_DOMINANT_BASELINE:
		SET(all.baseline, choose(d, v, baselines, &s->all.baseline));
		break;
	case A_WRITING_MODE:
		SET(all.vertical, decide(d, v, "horizontal-tb tb lr-tb tb-rl lr vertical-rl rl vertical-lr rl-tb", &s->all.vertical));
		break;
	case A_FONT_KERNING:
		SET(all.kerning, decide(d, v, "none auto - normal", &s->all.kerning));
		break;
	case A_KERNING:
		s->all.kerning = from || !range_is(d, v, "0");
		break;
	case A_OPACITY:
		SET(opacity, read_part(d, v, &s->opacity));
		break;
	case A_CLIP_PATH:
		SET(clip, s->clip = linked_node(d, v));
		break;
	case A_MASK:
		SET(mask, s->mask = linked_node(d, v));
		break;
	case A_FILTER:
		SET(filter, if (!range_is(d, v, "none")) s->filter = v);
		break;
	case A_DISPLAY:
		SET(hidden, s->hidden = range_is(d, v, "none"));
		break;
	case A_OVERFLOW:
		SET(overflows, decide(d, v, "hidden visible scroll auto", &s->overflows));
		break;
	case A_ISOLATION:
		SET(isolated, choose(d, v, "auto isolate", &s->isolated));
		break;
	case A_MIX_BLEND_MODE:
		SET(blend, choose(d, v, blend_modes, &s->blend));
		break;
	case A_MASK_TYPE:
		SET(by_alpha, choose(d, v, "luminance alpha", &s->by_alpha));
		break;
	case A_TEXT_DECORATION:
		SET(decoration, s->decoration = read_decoration(d, v));
		break;
	case A_ALIGNMENT_BASELINE:
		SET(alignment, choose(d, v, alignments, &s->alignment));
		break;
	case A_BASELINE_SHIFT:
		SET(shift, s->shift = v);
		break;
	case A_STOP_COLOR:
		SET(stop, set_color(d, v, s->all.color, &s->stop));
		break;
	case A_FLOOD_COLOR:
		SET(flood, set_color(d, v, s->all.color, &s->flood));
		break;
	case A_LIGHTING_COLOR:
		SET(light, set_color(d, v, s->all.color, &s->light));
		break;
	case A_BACKGROUND_COLOR:
		SET(background, set_color(d, v, s->all.color, &s->background));
		break;
	case A_STOP_OPACITY:
		SET(stop_opacity, read_part(d, v, &s->stop_opacity));
		break;
	case A_FLOOD_OPACITY:
		SET(flood_opacity, read_part(d, v, &s->flood_opacity));
		break;
	case A_TRANSFORM:
		SET(transform, set_transform(d, v, s));
		break;
	case A_TRANSFORM_ORIGIN:
		if (!from)
			set_origin(d, v, size, s);
		break;
	default:
		break;
	}
#undef SET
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
			const Style *from = !v.length || range_is(d, v, "initial") ? &initial_style : range_is(d, v, "inherit") ? parent : NULL;
			if (range_is(d, v, "unset") || range_is(d, v, "revert") || range_is(d, v, "revert-layer"))
				continue;
			if (name == A_COLOR) {
				if (from)
					s->all.color = from->all.color;
				else
					set_color(d, v, parent->all.color, &s->all.color);
			} else if (name == A_FONT_SIZE) {
				if (from)
					s->all.size = from->all.size;
				else
					set_size(d, v, parent->all.size, &s->all.size);
			} else {
				set_property(d, name, v, from, s);
			}
		}
	}
	s->all.decorated |= s->decoration;
}

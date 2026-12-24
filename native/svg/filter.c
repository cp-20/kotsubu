/* What the filters of an element do, as a list of steps. Each one makes a
 * picture from those of one or two earlier ones. */
#include "scene.h"
#include <stdlib.h>
#include "effects.h"

enum { MOST_STEPS = 1 << 10 };
/* Steps which don't belong to an element. All others have its kind. */
enum { STEP_SOURCE = E_DOCUMENT, STEP_ALPHA = E_WORDS };

struct Step {
	int kind;
	int reads[2];               /* the numbers of the earlier steps, or -1 */
	uint32_t node;              /* its element, or 0 */
	Range name;                 /* of the result, if it has one */
	int named;
	int linear;                 /* Its colors are in linear RGB. */
	int black;                  /* Its only color is black. */
	int plain;                  /* It only reads alpha. */
	Box region;                 /* in user space */
	Area cell;                  /* the pixels of it, */
	Area limits;                /* and those which the filter can change */
	Area needed;                /* by later steps */
	Area area;                  /* the ones that are computed */
	int uses;                   /* how many steps still read it */
	double x, y;                /* a deviation, a distance or a radius in pixels */
	int mode;                   /* one of BLEND_*, JOIN_* or EDGE_*, or whether pixels spread */
	int width, height;          /* of a matrix */
	int left, top;              /* the place of a pixel in it */
	float matrix[20];
	uint32_t color;             /* multiplied with alpha */
	Canvas canvas;
	Canvas other;               /* the same in the other color space, once it is needed */
};

/* What is known while the elements in a filter are read */
typedef struct {
	Scene *scene;
	Filter *filter;
	int source;                 /* the number of the step for the element */
	int last;                   /* the step before this element */
	Place place;                /* for lengths */
	int boxed;                  /* They are parts of the box around the element. */
	double wide, high;          /* the length of 1 */
	Box region;
} Reader;

/* ---- Steps ---- */

/* An integer close to v, also for numbers which are too large */
static int
whole(double v)
{
	return v > -FAR ? v < FAR ? (int) floor(v) : FAR : -FAR;
}

/* The pixels which a box touches, apart from rounding errors */
static Area
touched(const Transform *m, const Box *b)
{
	const Box p = move_box(m, b);
	if (!(b->right > b->left && b->bottom > b->top))
		return (Area) { 0, 0, 0, 0 };
	return (Area) { whole(p.left + 1e-4), whole(p.top + 1e-4), whole(p.right - 1e-4) + 1, whole(p.bottom - 1e-4) + 1 };
}

/* Add a step. There is always at least one. */
static Step *
add_step(Reader *r, int kind, int first, int second)
{
	Filter *f = r->filter;
	if (f->count == f->most) {
		Step *larger = f->most < MOST_STEPS ? realloc(f->steps, sizeof(Step) * 2 * (size_t) f->most) : NULL;
		if (!larger) {
			f->failed = 1;
			return &f->steps[f->count - 1];
		}
		f->steps = larger;
		f->most *= 2;
	}
	Step *e = &f->steps[f->count++];
	*e = (Step) { .kind = kind, .reads = { first, second }, .region = r->region };
	e->cell = e->limits = touched(&f->place.matrix, &r->region);
	return e;
}

static Step *
step_at(const Filter *f, int number)
{
	return &f->steps[number >= 0 && number < f->count ? number : 0];
}

static int
last_step(const Reader *r)
{
	return r->filter->count - 1;
}

/* Begin with the filter for a region. */
static void
add_source(Reader *r, const Box *region)
{
	Filter *f = r->filter;
	r->region = *region;
	add_box(&f->region, region);
	r->source = f->count;
	add_step(r, STEP_SOURCE, f->count - 1, -1);
	Step *e = add_step(r, STEP_ALPHA, r->source, -1);
	e->black = e->plain = 1;
}

/* Only change these pixels, like the last steps of the same element. */
static void
add_color(Reader *r, int input, const float m[20], int linear)
{
	Step *e = add_step(r, E_FE_COLOR_MATRIX, input, -1);
	memcpy(e->matrix, m, sizeof(e->matrix));
	e->linear = linear;
	e->black = e->plain = 1;
	for (int i = 0; i < 20; i++) {
		e->black &= i >= 15 || m[i] == 0;
		e->plain &= i % 5 > 2 || m[i] == 0;
	}
}

static void
add_blur(Reader *r, int input, double x, double y, int linear)
{
	const Transform *m = &r->filter->place.matrix;
	const int black = step_at(r->filter, input)->black;
	Step *e = add_step(r, E_FE_GAUSSIAN_BLUR, input, -1);
	e->x = fmax(x, 0) * m->a;
	e->y = fmax(y, 0) * m->d;
	e->linear = linear;
	e->black = black;
}

static void
add_offset(Reader *r, int input, double x, double y)
{
	const Transform *m = &r->filter->place.matrix;
	const Step from = *step_at(r->filter, input);
	Step *e = add_step(r, E_FE_OFFSET, input, -1);
	e->x = round(x * m->a);
	e->y = round(y * m->d);
	e->linear = from.linear;
	e->black = from.black;
}

static void
add_merge(Reader *r, int top, int under, int linear)
{
	const int black = step_at(r->filter, top)->black && step_at(r->filter, under)->black;
	Step *e = add_step(r, E_FE_MERGE, top, under);
	e->linear = linear;
	e->black = black;
}

static double
linear_part(double v)
{
	return v <= 0.04045 ? v / 12.92 : pow((v + 0.055) / 1.055, 2.4);
}

/* Red, green or blue from 0 to 1 */
static float
color_part(uint32_t color, int i, int linear)
{
	const double v = (color >> 8 * (2 - i) & 255) / 255.;
	return (float) (linear ? linear_part(v) : v);
}

/* A picture on top of its own shadow */
static void
add_shadow(Reader *r, int input, double blur_x, double blur_y, double x, double y, uint32_t color, double opacity, int linear)
{
	float m[20] = { 0 };
	for (int i = 0; i < 3; i++)
		m[5 * i + 4] = color_part(color, i, linear);
	m[18] = (float) ((color >> 24) / 255. * opacity);
	add_blur(r, input, blur_x, blur_y, step_at(r->filter, input)->linear);
	add_color(r, last_step(r), m, linear);
	add_offset(r, last_step(r), x, y);
	add_merge(r, input, last_step(r), linear);
}

/* ---- Colors ---- */

static const float same_color[20] = { 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0 };

/* The same number of each part of a color, and what is added to it */
static void
scale_colors(float m[20], double slope, double more)
{
	for (int i = 0; i < 3; i++) {
		m[6 * i] = (float) slope;
		m[5 * i + 4] = (float) more;
	}
}

/* Mix a color with others: v = 0 is `to`, and 1 leaves it as it is. */
static void
mix_colors(float m[20], const double to[9], double v)
{
	for (int i = 0; i < 9; i++)
		m[i / 3 * 5 + i % 3] = (float) (to[i] + ((i % 4 == 0) - to[i]) * v);
}

static void
turn_colors(float m[20], double degrees)
{
	static const double gray[3] = { 0.213, 0.715, 0.072 };
	static const double around[9] = { -0.213, -0.715, 0.928, 0.143, 0.140, -0.283, -0.787, 0.715, 0.072 };
	double sine, cosine;
	turn(degrees, &sine, &cosine);
	for (int i = 0; i < 9; i++)
		m[i / 3 * 5 + i % 3] = (float) (gray[i % 3] + cosine * ((i % 4 == 0) - gray[i % 3]) + sine * around[i]);
}

static const double grays[9] = { 0.213, 0.715, 0.072, 0.213, 0.715, 0.072, 0.213, 0.715, 0.072 };
static const double true_grays[9] = { 0.2126, 0.7152, 0.0722, 0.2126, 0.7152, 0.0722, 0.2126, 0.7152, 0.0722 };
static const double sepia[9] = { 0.393, 0.769, 0.189, 0.349, 0.686, 0.168, 0.272, 0.534, 0.131 };

/* ---- Functions like blur(5px) ---- */

/* Read a length without a percentage. Returns whether there is one. */
static int
read_distance(const Reader *r, Text *t, double *v)
{
	Length l;
	if (!read_length(t, r->place.style->all.size, &l) || l.relative)
		return 0;
	*v = l.value;
	return 1;
}

/* Read a color if there is one. */
static int
read_shade(const Reader *r, Text *t, uint32_t *color)
{
	skip_spaces(t);
	Text other = *t;
	uint8_t c[4];
	if (SKIP_WORD(t, "currentColor") || SKIP_WORD(t, "currentcolor")) {
		*color = r->place.style->all.color;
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
read_shadow(const Reader *r, Text *t, double v[3], uint32_t *color)
{
	*color = r->place.style->all.color;
	const int colored = read_shade(r, t, color);
	int count = 0;
	while (count < 3 && read_distance(r, t, &v[count]))
		count++;
	if (count < 2 || v[2] < 0)
		return 0;
	if (!colored)
		read_shade(r, t, color);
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

/* Add the filter for a function. Returns whether it is a valid one. */
static int
add_function(Reader *r, Text *t)
{
	enum { BLUR, SHADOW, TURN, BRIGHTNESS, CONTRAST, GRAY, INVERT, OPACITY, SATURATE, SEPIA };
	const int which = SKIP_WORD(t, "blur(") ? BLUR : SKIP_WORD(t, "drop-shadow(") ? SHADOW : SKIP_WORD(t, "hue-rotate(") ? TURN :
		SKIP_WORD(t, "brightness(") ? BRIGHTNESS : SKIP_WORD(t, "contrast(") ? CONTRAST : SKIP_WORD(t, "grayscale(") ? GRAY :
		SKIP_WORD(t, "invert(") ? INVERT : SKIP_WORD(t, "opacity(") ? OPACITY : SKIP_WORD(t, "saturate(") ? SATURATE :
		SKIP_WORD(t, "sepia(") ? SEPIA : -1;
	double v[3] = { which > TURN, 0, 0 };
	uint32_t color = 0;
	skip_spaces(t);
	if (which < 0)
		return 0;
	if (which == SHADOW) {
		if (!read_shadow(r, t, v, &color))
			return 0;
	} else if (next_of(t) != ')') {
		if (which == BLUR ? !read_distance(r, t, v) : which == TURN ? !read_angle(t, v) : !read_number(t, v))
			return 0;
		if (which > TURN && skip(t, '%'))
			v[0] /= 100;
		if (which != TURN && !(v[0] >= 0))
			return 0;
	}
	skip_spaces(t);
	if (!skip(t, ')'))
		return 0;
	const Box *b = &r->filter->object;
	const double w = b->right - b->left, h = b->bottom - b->top, more = which <= SHADOW ? 0.5 : 0.1;
	if (!(w > 0 && h > 0) || !(fabs(v[0]) < 1e30 && fabs(v[1]) < 1e30 && v[2] < 1e30))
		return 1;
	const Box region = { b->left - w * more, b->top - h * more, b->right + w * more, b->bottom + h * more };
	add_source(r, &region);
	float m[20];
	memcpy(m, same_color, sizeof(m));
	const double part = fmin(v[0], 1);
	switch (which) {
	case BLUR:
		add_blur(r, r->source, v[0], v[0], 0);
		return 1;
	case SHADOW:
		add_shadow(r, r->source, v[2], v[2], v[0], v[1], color, 1, 0);
		return 1;
	case TURN:
		turn_colors(m, v[0]);
		break;
	case BRIGHTNESS:
		scale_colors(m, v[0], 0);
		break;
	case CONTRAST:
		scale_colors(m, v[0], 0.5 - v[0] / 2);
		break;
	case GRAY:
		mix_colors(m, true_grays, 1 - part);
		break;
	case INVERT:
		scale_colors(m, 1 - 2 * part, part);
		break;
	case OPACITY:
		m[18] = (float) part;
		break;
	case SATURATE:
		mix_colors(m, grays, v[0]);
		break;
	default:
		mix_colors(m, sepia, 1 - part);
	}
	add_color(r, r->source, m, 0);
	return 1;
}

/* ---- Elements ---- */

/* One number, or two of them. Returns whether there are valid ones. */
static int
find_pair(const Scene *s, const Node *n, int name, double v[2])
{
	const Attribute *a = find_attribute(s->document, n, name);
	if (!a)
		return 0;
	Text t = text_of(s->document, a->value);
	double found[2] = { 0, 0 };
	int count = 0;
	while (count < 2 && read_item(&t, &found[count]) && fabs(found[count]) < 1e30)
		count++;
	if (!count || !at_end(&t))
		return 0;
	v[0] = found[0];
	v[1] = found[count - 1];
	return 1;
}

/* The step that an attribute like in="SourceAlpha" means. Without the name of
 * a result, it is the one before this element. */
static int
find_input(const Reader *r, const Node *n, int name)
{
	const Document *d = r->scene->document;
	const Attribute *a = find_attribute(d, n, name);
	if (a) {
		if (range_is(d, a->value, "SourceAlpha"))
			return r->source + 1;
		if (range_is(d, a->value, "SourceGraphic") || range_is(d, a->value, "BackgroundImage") ||
			range_is(d, a->value, "BackgroundAlpha") || range_is(d, a->value, "FillPaint") || range_is(d, a->value, "StrokePaint"))
			return r->source;
		for (int i = r->last; i > r->source + 1; i--)
			if (step_at(r->filter, i)->named && same_range(d, step_at(r->filter, i)->name, a->value))
				return i;
	}
	return r->last > r->source + 1 ? r->last : r->source;
}

static void
find_matrix(const Scene *s, const Node *n, float m[20])
{
	const int type = find_word(s, n, A_TYPE, "matrix saturate hueRotate luminanceToAlpha", 0);
	const Attribute *a = find_attribute(s->document, n, A_VALUES);
	memcpy(m, same_color, sizeof(same_color));
	if (type == 3) {
		memset(m, 0, sizeof(same_color));
		for (int i = 0; i < 3; i++)
			m[15 + i] = (float) true_grays[i];
		return;
	}
	if (!a)
		return;
	Text t = text_of(s->document, a->value);
	double v[20];
	int count = 0;
	while (count < 20 && read_item(&t, &v[count]) && fabs(v[count]) < 1e30)
		count++;
	if (!at_end(&t))
		return;
	if (type == 1 && count)
		mix_colors(m, grays, v[0]);
	else if (type == 2 && count)
		turn_colors(m, v[0]);
	else if (!type && count == 20)
		for (int i = 0; i < 20; i++)
			m[i] = (float) v[i];
}

/* What becomes of a part of a color. `values` gets its results for all parts
 * from 0 to 255. */
static void
find_function(const Scene *s, const Node *n, float values[256])
{
	const Document *d = s->document;
	const int type = find_word(s, n, A_TYPE, "identity table discrete linear gamma", 5);
	double slope = 1, more = 0, exponent = 1;
	if (type == 5)
		return;
	if (type == 3) {
		find_number(s, n, A_SLOPE, &slope);
		find_number(s, n, A_INTERCEPT, &more);
	} else if (type == 4) {
		find_number(s, n, A_AMPLITUDE, &slope);
		find_number(s, n, A_EXPONENT, &exponent);
		find_number(s, n, A_OFFSET, &more);
	}
	for (int i = 0; i < 256; i++)
		values[i] = (float) (slope * (type == 4 ? pow(i / 255., exponent) : i / 255.) + more);
	const Attribute *a = find_attribute(d, n, A_TABLE_VALUES);
	if (!a || (type != 1 && type != 2))
		return;
	/* Count the numbers first. More than one per value make no difference. */
	Text t = text_of(d, a->value);
	const Text begin = t;
	double v, next = 0;
	int count = 0;
	while (read_item(&t, &v))
		count++;
	if (!count || !at_end(&t))
		return;
	t = begin;
	read_item(&t, &v);
	/* The part between the numbers `place` and place + 1 */
	int place = 0;
	next = v;
	if (type == 1 && count > 1)
		read_item(&t, &next);
	for (int i = 0; i < 256; i++) {
		const int64_t at = (int64_t) i * (type == 1 ? count - 1 : count);
		const int wanted = (int) (at / 255 < count - 1 ? at / 255 : count - 1 - (type == 1 && count > 1));
		while (place < wanted) {
			place++;
			if (type == 1) {
				v = next;
				read_item(&t, &next);
			} else {
				read_item(&t, &v);
			}
		}
		values[i] = (float) (type == 1 ? v + (next - v) * ((double) at / 255 - place) : v);
	}
}

static void
find_functions(const Scene *s, const Node *n, float tables[4][256])
{
	for (int i = 0; i < 4; i++)
		for (int k = 0; k < 256; k++)
			tables[i][k] = (float) k / 255;
	for (uint32_t i = n->child; i; i = node_at(s->document, i)->next) {
		const Node *child = node_at(s->document, i);
		const int kind = child->kind;
		const int part = kind == E_FE_FUNC_R ? 0 : kind == E_FE_FUNC_G ? 1 : kind == E_FE_FUNC_B ? 2 : kind == E_FE_FUNC_A ? 3 : -1;
		if (part >= 0)
			find_function(s, child, tables[part]);
	}
}

/* The part of the picture that an element changes */
static void
find_region(const Reader *r, const Node *n, Step *e)
{
	const Scene *s = r->scene;
	const Box *b = &r->filter->object;
	double x, y, w = e->region.right - e->region.left, h = e->region.bottom - e->region.top;
	if (find_unit(s, &r->place, n, A_X, ACROSS, r->boxed, &x))
		e->region.left = r->boxed ? b->left + x * r->wide : x;
	if (find_unit(s, &r->place, n, A_Y, DOWN, r->boxed, &y))
		e->region.top = r->boxed ? b->top + y * r->high : y;
	if (find_unit(s, &r->place, n, A_WIDTH, ACROSS, r->boxed, &w))
		w *= r->wide;
	if (find_unit(s, &r->place, n, A_HEIGHT, DOWN, r->boxed, &h))
		h *= r->high;
	e->region.right = e->region.left + w;
	e->region.bottom = e->region.top + h;
}

static int
is_input(const Reader *r, int number)
{
	return number <= r->source + 1;
}

/* A picture with a color, also if there is no other one */
static void
add_flood(Reader *r, uint32_t color)
{
	Step *e = add_step(r, E_FE_FLOOD, -1, -1);
	e->color = color;
	e->black = !(color & 0xffffff);
}

static void
add_element(Reader *r, uint32_t number)
{
	Scene *s = r->scene;
	Filter *f = r->filter;
	const Node *n = node_at(s->document, number);
	const Transform *m = &f->place.matrix;
	const Style *style = r->place.style;
	const int linear = style->all.linear_filter, kind = n->kind;
	const uint32_t flood = with_opacity(style->flood, style->flood_opacity);
	r->last = last_step(r);
	int first = -1, second = -1;
	Box around = r->region;
	double v[2] = { 0, 0 };
	if (kind != E_FE_FLOOD && kind != E_FE_TURBULENCE && kind != E_FE_IMAGE && kind != E_FE_MERGE)
		first = find_input(r, n, A_IN);
	if (kind == E_FE_BLEND || kind == E_FE_COMPOSITE || kind == E_FE_DISPLACEMENT_MAP)
		second = find_input(r, n, A_IN2);
	/* The usual region is around those of the inputs. */
	if (first >= 0 && kind != E_FE_TILE && !is_input(r, first) && (second < 0 || !is_input(r, second))) {
		around = step_at(f, first)->region;
		if (second >= 0)
			add_box(&around, &step_at(f, second)->region);
	}
	switch (kind) {
	case E_FE_FLOOD:
		add_flood(r, flood);
		break;
	case E_FE_OFFSET:
		find_number(s, n, A_DX, &v[0]);
		find_number(s, n, A_DY, &v[1]);
		add_offset(r, first, v[0] * r->wide, v[1] * r->high);
		break;
	case E_FE_GAUSSIAN_BLUR:
		find_pair(s, n, A_STD_DEVIATION, v);
		add_blur(r, first, v[0] * r->wide, v[1] * r->high, linear);
		break;
	case E_FE_DROP_SHADOW: {
		double x = 2, y = 2;
		v[0] = v[1] = 2;
		find_pair(s, n, A_STD_DEVIATION, v);
		find_number(s, n, A_DX, &x);
		find_number(s, n, A_DY, &y);
		add_shadow(r, first, v[0] * r->wide, v[1] * r->high, x * r->wide, y * r->high, style->flood, style->flood_opacity, linear);
		break;
	}
	case E_FE_COLOR_MATRIX: {
		float matrix[20];
		find_matrix(s, n, matrix);
		add_color(r, first, matrix, linear);
		break;
	}
	case E_FE_MERGE: {
		int below = -1, all = 1;
		for (uint32_t i = n->child; i; i = node_at(s->document, i)->next) {
			if (node_at(s->document, i)->kind != E_FE_MERGE_NODE)
				continue;
			const int top = find_input(r, node_at(s->document, i), A_IN);
			if (is_input(r, top))
				all = 0;
			if (below < 0)
				around = step_at(f, top)->region;
			else
				add_box(&around, &step_at(f, top)->region);
			if (below >= 0)
				add_merge(r, top, below, linear);
			else
				add_offset(r, top, 0, 0);
			below = last_step(r);
		}
		if (below < 0)
			add_flood(r, 0);
		if (below < 0 || !all)
			around = r->region;
		break;
	}
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING: {
		uint32_t i = n->child;
		while (i && node_at(s->document, i)->kind != E_FE_DISTANT_LIGHT && node_at(s->document, i)->kind != E_FE_POINT_LIGHT &&
			node_at(s->document, i)->kind != E_FE_SPOT_LIGHT)
			i = node_at(s->document, i)->next;
		if (!i) {
			add_flood(r, 0);
			break;
		}
		Step *e = add_step(r, kind, first, -1);
		e->plain = 1;
		for (int k = 0; k < 3; k++)
			e->matrix[k] = color_part(style->light, 2 - k, linear);
		e->left = (int) i;
		e->linear = linear;
		break;
	}
	default: {
		Step *e = add_step(r, kind, first, second);
		e->linear = linear;
		if (kind == E_FE_BLEND) {
			e->mode = find_word(s, n, A_MODE, "normal multiply screen overlay darken lighten color-dodge color-burn hard-light soft-light "
				"difference exclusion hue saturation color luminosity", BLEND_NORMAL);
		} else if (kind == E_FE_COMPOSITE) {
			e->mode = find_word(s, n, A_OPERATOR, "over in out atop xor lighter arithmetic", JOIN_OVER);
			static const uint16_t names[4] = { A_K1, A_K2, A_K3, A_K4 };
			for (int i = 0; i < 4; i++) {
				double k = 0;
				find_number(s, n, names[i], &k);
				e->matrix[i] = (float) k;
			}
		} else if (kind == E_FE_MORPHOLOGY) {
			find_pair(s, n, A_RADIUS, v);
			e->mode = find_word(s, n, A_OPERATOR, "erode dilate", 0);
			e->x = v[0] > 0 && v[1] > 0 ? fmin(round(v[0] * r->wide * m->a), FAR) : 0;
			e->y = v[0] > 0 && v[1] > 0 ? fmin(round(v[1] * r->high * m->d), FAR) : 0;
		} else if (kind == E_FE_CONVOLVE_MATRIX) {
			if (!find_pair(s, n, A_ORDER, v) || !(v[0] >= 1 && v[1] >= 1))
				v[0] = v[1] = 3;
			e->width = limited(v[0], MOST_WEIGHTS + 1);
			e->height = limited(v[1], MOST_WEIGHTS + 1);
			double x = -1, y = -1;
			find_number(s, n, A_TARGET_X, &x);
			find_number(s, n, A_TARGET_Y, &y);
			e->left = x > -1 && x < e->width ? (int) x : e->width / 2;
			e->top = y > -1 && y < e->height ? (int) y : e->height / 2;
			e->mode = find_word(s, n, A_EDGE_MODE, "duplicate none wrap mirror", EDGE_COPY);
			if (e->width * e->height > MOST_WEIGHTS)
				fail(s, 413);
		} else if (kind == E_FE_DISPLACEMENT_MAP) {
			find_number(s, n, A_SCALE, &v[0]);
			e->x = v[0] * (r->wide + r->high) / 2 * m->a;
			e->y = v[0] * (r->wide + r->high) / 2 * m->d;
			e->mode = linear;
		} else if (kind == E_FE_IMAGE) {
			e->linear = 0;
		} else if (kind == E_FE_TILE) {
			e->linear = step_at(f, first)->linear;
			e->black = step_at(f, first)->black;
		}
	}
	}
	Step *e = &f->steps[f->count - 1];
	e->node = number;
	e->region = around;
	find_region(r, n, e);
	e->cell = touched(m, &e->region);
	e->limits = common_area(e->cell, step_at(f, r->source)->limits);
	const Attribute *name = find_attribute(s->document, n, A_RESULT);
	if (name) {
		e->named = 1;
		e->name = name->value;
	}
}

static int
is_effect(int kind)
{
	return kind == E_FE_BLEND || kind == E_FE_COLOR_MATRIX || kind == E_FE_COMPONENT_TRANSFER || kind == E_FE_COMPOSITE ||
		kind == E_FE_CONVOLVE_MATRIX || kind == E_FE_DIFFUSE_LIGHTING || kind == E_FE_DISPLACEMENT_MAP || kind == E_FE_DROP_SHADOW ||
		kind == E_FE_FLOOD || kind == E_FE_GAUSSIAN_BLUR || kind == E_FE_IMAGE || kind == E_FE_MERGE || kind == E_FE_MORPHOLOGY ||
		kind == E_FE_OFFSET || kind == E_FE_SPECULAR_LIGHTING || kind == E_FE_TILE || kind == E_FE_TURBULENCE;
}

static int
is_busy(const Scene *s, uint32_t number)
{
	return s->busy[number < s->document->count ? number : 0] & s->mark;
}

/* A filter element. Returns whether it is a valid one, or -1 if its links go
 * around in a circle. */
static int
add_filter(Reader *r, uint32_t number)
{
	Scene *s = r->scene;
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	if (n->kind != E_FILTER)
		return 0;
	if (is_busy(s, number))
		return -1;
	const uint32_t itself = number;
	Style style;
	style_of(s, number, &style);
	r->place.style = &style;
	const Box *b = &r->filter->object;
	const double w = b->right - b->left, h = b->bottom - b->top;
	const int box = !take_word(s, n, A_FILTER_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	r->boxed = take_word(s, n, A_PRIMITIVE_UNITS, "userSpaceOnUse objectBoundingBox", 0);
	r->wide = r->boxed ? w : 1;
	r->high = r->boxed ? h : 1;
	const double wide = box ? 1 : r->place.width, high = box ? 1 : r->place.height;
	double x = -0.1 * wide, y = -0.1 * high, width = 1.2 * wide, height = 1.2 * high;
	take_unit(s, &r->place, n, A_X, ACROSS, box, &x);
	take_unit(s, &r->place, n, A_Y, DOWN, box, &y);
	take_unit(s, &r->place, n, A_WIDTH, ACROSS, box, &width);
	take_unit(s, &r->place, n, A_HEIGHT, DOWN, box, &height);
	if (!(width > 0 && height > 0) || ((box || r->boxed) && !(w > 0 && h > 0)))
		return 0;
	const Box region = box ? (Box) { b->left + x * w, b->top + y * h, b->left + (x + width) * w, b->top + (y + height) * h } :
		(Box) { x, y, x + width, y + height };
	/* The elements come from the first filter which has some. */
	uint32_t i = 0;
	for (int links = 0; !i && links < MOST_LINKS && n->kind == E_FILTER; links++) {
		for (i = n->child; i && node_at(d, i)->kind == E_WORDS;)
			i = node_at(d, i)->next;
		number = i ? number : find_link(s, n);
		n = node_at(d, number);
	}
	while (i && !is_effect(node_at(d, i)->kind))
		i = node_at(d, i)->next;
	if (!i)
		return 0;
	style_of(s, number, &style);
	add_source(r, &region);
	step_at(r->filter, r->source)->node = itself;
	for (; i && !s->status; i = node_at(d, i)->next) {
		n = node_at(d, i);
		if (!is_effect(n->kind))
			continue;
		if (n->kind == E_FE_IMAGE && is_busy(s, find_link(s, n)))
			return -1;
		Style own;
		find_style(s->sheet, d, i, &style, &own);
		r->place.style = &own;
		add_element(r, i);
	}
	return 1;
}

int
open_filter(Scene *s, Filter *f, const Place *here, const Box *object)
{
	const Document *d = s->document;
	*f = (Filter) { .most = 4, .place = *here, .object = *object, .region = nowhere };
	f->steps = malloc(sizeof(Step) * (size_t) f->most);
	if (!f->steps) {
		fail(s, 413);
		return FILTER_BROKEN;
	}
	if (is_empty(object))
		f->object = (Box) { 0, 0, 0, 0 };
	Reader r = { .scene = s, .filter = f, .place = *here };
	Text t = text_of(d, here->style->filter);
	int broken = 0, valid;
	while (!at_end(&t)) {
		Text other = t;
		Range name;
		if (read_link(&other, &name)) {
			t = other;
			valid = add_filter(&r, node_named(d, name));
			broken |= !valid;
			r.place = *here;
		} else {
			valid = add_function(&r, &t) ? 1 : -1;
		}
		/* A mistake or a circle makes the whole list invalid. */
		if (valid < 0) {
			f->count = 0;
			return FILTER_NONE;
		}
	}
	if (f->failed)
		fail(s, 413);
	return s->status ? FILTER_BROKEN : f->count ? FILTER_READY : broken ? FILTER_BROKEN : FILTER_NONE;
}

static void
clear_step(Step *e)
{
	close_canvas(&e->canvas);
	close_canvas(&e->other);
}

void
close_filter(Filter *f)
{
	for (int i = 0; i < f->count; i++)
		clear_step(&f->steps[i]);
	free(f->steps);
	*f = (Filter) { 0 };
}

/* ---- Pixels ---- */

static void
add_area(Area *a, Area other)
{
	if (no_area(other))
		return;
	if (no_area(*a))
		*a = other;
	*a = (Area) {
		other.left < a->left ? other.left : a->left, other.top < a->top ? other.top : a->top,
		other.right > a->right ? other.right : a->right, other.bottom > a->bottom ? other.bottom : a->bottom,
	};
}

static int
reach_of(double v)
{
	return limited(fabs(v) / 2, FAR) + 1;
}

/* Where a step can leave something else than transparent pixels, if its inputs
 * have them in this area */
static Area
filled_area(const Scene *s, const Step *e, Area a)
{
	switch (e->kind) {
	case E_FE_OFFSET:
		return moved_area(a, (int) e->x, (int) e->y);
	case E_FE_GAUSSIAN_BLUR:
		return blur_fills(a, e->x, e->y);
	case E_FE_MORPHOLOGY:
		return e->mode && !no_area(a) ? wider_area(a, (int) e->x, (int) e->y) : a;
	case E_FE_COLOR_MATRIX:
		return e->matrix[19] > 0 ? e->limits : a;
	case E_FE_COMPOSITE:
		return e->mode == JOIN_SUM && e->matrix[3] > 0 ? e->limits : a;
	case STEP_SOURCE:
	case STEP_ALPHA:
	case E_FE_MERGE:
	case E_FE_BLEND:
		return a;
	case E_FE_COMPONENT_TRANSFER: {
		float tables[4][256];
		find_functions(s, node_at(s->document, e->node), tables);
		return tables[3][0] > 0 ? e->limits : a;
	}
	default:
		return e->limits;
	}
}

/* What a step reads from one of its inputs */
static Area
read_area(const Step *e, int which, const Step *from)
{
	switch (e->kind) {
	case E_FE_OFFSET:
		return moved_area(e->area, -(int) e->x, -(int) e->y);
	case E_FE_GAUSSIAN_BLUR:
		return blur_reads(e->area, e->x, e->y);
	case E_FE_MORPHOLOGY:
		return wider_area(e->area, (int) e->x, (int) e->y);
	case E_FE_CONVOLVE_MATRIX:
		return e->mode > EDGE_NONE ? e->limits : wider_area(e->area, e->width, e->height);
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING:
		return wider_area(e->area, 1, 1);
	case E_FE_DISPLACEMENT_MAP:
		return which ? e->area : wider_area(e->area, reach_of(e->x), reach_of(e->y));
	case E_FE_TILE:
		return from->cell;
	default:
		return e->area;
	}
}

Area
plan_filter(Scene *s, Filter *f, const Box *drawn, Area wanted)
{
	const Box moved = move_box(&f->place.matrix, drawn);
	for (int i = 0; i < f->count; i++) {
		Step *e = &f->steps[i];
		Area a = i ? (Area) { 0, 0, 0, 0 } : area_of(&moved);
		for (int k = 0; k < 2; k++)
			if (e->reads[k] >= 0)
				add_area(&a, step_at(f, e->reads[k])->area);
		e->area = common_area(filled_area(s, e, a), e->limits);
	}
	f->steps[f->count - 1].needed = wanted;
	f->steps[f->count - 1].uses = 1;
	for (int i = f->count - 1; i >= 0; i--) {
		Step *e = &f->steps[i];
		e->area = common_area(e->area, e->needed);
		if (!e->uses || no_area(e->area)) {
			e->area = (Area) { 0, 0, 0, 0 };
			continue;
		}
		for (int k = 0; k < 2; k++) {
			if (e->reads[k] < 0)
				continue;
			Step *from = step_at(f, e->reads[k]);
			add_area(&from->needed, read_area(e, k, from));
			from->uses++;
		}
	}
	return f->steps[0].area;
}

/* The pixels of an earlier step in linear RGB or sRGB */
static const Canvas *
picture_of(Step *e, int linear)
{
	if (e->linear == linear || e->black)
		return &e->canvas;
	if (e->other.pixels)
		return &e->other;
	const Area a = e->canvas.all;
	const size_t count = (size_t) (a.right - a.left) * (size_t) (a.bottom - a.top);
	Canvas *c = &e->canvas;
	if (e->uses > 1) {
		c = &e->other;
		if (!open_canvas(c, a))
			return c;
		memcpy(c->pixels, e->canvas.pixels, sizeof(uint32_t) * count);
	} else {
		e->linear = linear;
	}
	if (linear)
		make_linear(c->pixels, count);
	else
		make_srgb(c->pixels, count);
	return c;
}

static int
find_weights(Scene *s, const Step *e, Weights *w)
{
	const Node *n = node_at(s->document, e->node);
	const Attribute *a = find_attribute(s->document, n, A_KERNEL_MATRIX), *keep = find_attribute(s->document, n, A_PRESERVE_ALPHA);
	const int count = e->width * e->height;
	if (!a || count > MOST_WEIGHTS)
		return 0;
	double bias = 0, divisor = 0, sum = 0, all = 0, v;
	find_number(s, n, A_BIAS, &bias);
	find_number(s, n, A_DIVISOR, &divisor);
	*w = (Weights) { .width = e->width, .height = e->height, .edge = e->mode, .limits = e->limits, .bias = (float) bias };
	w->keep_alpha = keep && range_is(s->document, keep->value, "true");
	w->x = e->left;
	w->y = e->top;
	/* The matrix is turned around: Its first number is for the last pixel. */
	for (int pass = 0; pass < 2; pass++) {
		Text t = text_of(s->document, a->value);
		for (int i = 0; i < count; i++) {
			if (!read_item(&t, &v))
				return 0;
			sum += pass ? 0 : v;
			all += fabs(v);
			w->weights[count - 1 - i] = (float) (v / divisor);
		}
		if (!at_end(&t))
			return 0;
		/* The sum can also differ from 0 because of rounding. */
		divisor = divisor ? divisor : fabs(sum) > all * 1e-9 ? sum : 1;
	}
	return 1;
}

static void
find_light(const Scene *s, const Filter *f, const Step *e, Light *l)
{
	const Node *n = node_at(s->document, e->node), *lamp = node_at(s->document, (uint32_t) e->left);
	const Transform *m = &f->place.matrix;
	double v[3] = { 0, 0, 0 }, to[3] = { 0, 0, 0 }, height = 1, strength = 1, exponent = 1, focus = 1, cone;
	*l = (Light) { .limits = e->limits, .origin = { m->e, m->f }, .scale = { m->a, m->d }, .shiny = e->kind == E_FE_SPECULAR_LIGHTING, .cone = -2 };
	memcpy(l->color, e->matrix, sizeof(l->color));
	find_number(s, n, A_SURFACE_SCALE, &height);
	find_number(s, n, l->shiny ? A_SPECULAR_CONSTANT : A_DIFFUSE_CONSTANT, &strength);
	find_number(s, n, A_SPECULAR_EXPONENT, &exponent);
	l->height = (float) height;
	l->strength = (float) strength;
	l->exponent = (float) exponent;
	if (lamp->kind == E_FE_DISTANT_LIGHT) {
		double around = 0, above = 0, sine, cosine, up, level;
		find_number(s, lamp, A_AZIMUTH, &around);
		find_number(s, lamp, A_ELEVATION, &above);
		turn(around, &sine, &cosine);
		turn(above, &up, &level);
		l->kind = LIGHT_DISTANT;
		l->place[0] = (float) (cosine * level);
		l->place[1] = (float) (sine * level);
		l->place[2] = (float) up;
		return;
	}
	static const uint16_t names[3] = { A_X, A_Y, A_Z }, targets[3] = { A_POINTS_AT_X, A_POINTS_AT_Y, A_POINTS_AT_Z };
	l->kind = lamp->kind == E_FE_POINT_LIGHT ? LIGHT_POINT : LIGHT_SPOT;
	for (int i = 0; i < 3; i++) {
		find_number(s, lamp, names[i], &v[i]);
		find_number(s, lamp, targets[i], &to[i]);
		l->place[i] = (float) v[i];
	}
	const double length = sqrt((to[0] - v[0]) * (to[0] - v[0]) + (to[1] - v[1]) * (to[1] - v[1]) + (to[2] - v[2]) * (to[2] - v[2]));
	for (int i = 0; i < 3; i++)
		l->direction[i] = (float) (length > 0 ? (to[i] - v[i]) / length : 0);
	find_number(s, lamp, A_SPECULAR_EXPONENT, &focus);
	l->focus = (float) focus;
	if (find_number(s, lamp, A_LIMITING_CONE_ANGLE, &cone)) {
		double sine, cosine;
		turn(cone, &sine, &cosine);
		l->cone = (float) cosine;
	}
}

static void
find_noise(const Scene *s, const Filter *f, const Step *e, Noise *l)
{
	const Node *n = node_at(s->document, e->node);
	const Transform *m = &f->place.matrix;
	double v[2] = { 0, 0 }, octaves = 1, seed = 0;
	if (find_pair(s, n, A_BASE_FREQUENCY, v) && (v[0] < 0 || v[1] < 0))
		v[0] = v[1] = 0;
	find_number(s, n, A_NUM_OCTAVES, &octaves);
	find_number(s, n, A_SEED, &seed);
	*l = (Noise) {
		.left = m->e, .top = m->f, .across = v[0] / m->a, .down = v[1] / m->d,
		.octaves = octaves < 0 ? 1 : limited(octaves + 0.5, 64), .seed = (int64_t) fmin(fmax(seed, INT32_MIN), INT32_MAX),
		.fractal = find_word(s, n, A_TYPE, "turbulence fractalNoise", 0),
		.stitched = find_word(s, n, A_STITCH_TILES, "noStitch stitch", 0), .tile = e->cell,
	};
}

/* An element or a picture that feImage links to */
static void
draw_linked(Scene *s, const Filter *f, Step *e)
{
	const Node *n = node_at(s->document, e->node);
	const uint32_t link = find_link(s, n);
	Target t = { .canvas = &e->canvas };
	Place outside = f->place;
	const Transform shift = { 1, 0, 0, 1, e->region.left, e->region.top };
	outside.matrix = combine(&outside.matrix, &shift);
	outside.context = NULL;
	outside.opacity = 1;
	Style style;
	outside.style = &style;
	if (link) {
		style_of(s, node_at(s->document, link)->parent, &style);
		draw_element(s, &t, link, &outside);
	} else {
		style_of(s, e->node, &style);
		style.all.visible = 1;
		outside.matrix = f->place.matrix;
		draw_picture(s, &t, e->node, &outside, &e->region);
	}
}

/* Compute the pixels of a step. Returns whether there was enough memory. */
static int
run_step(Scene *s, Filter *f, Step *e)
{
	Step *first = step_at(f, e->reads[0]), *second = step_at(f, e->reads[1]);
	Canvas *to = &e->canvas;
	const int linear = e->linear;
	/* Some steps don't care about colors, or don't change them. */
	int first_linear = linear, second_linear = linear;
	if (e->plain || e->kind == E_FE_OFFSET || e->kind == E_FE_TILE || e->kind == E_FE_DISPLACEMENT_MAP)
		first_linear = first->linear;
	if (e->kind == E_FE_DISPLACEMENT_MAP)
		second_linear = e->mode;
	const Canvas *a = e->reads[0] >= 0 ? picture_of(first, first_linear) : NULL;
	const Canvas *b = e->reads[1] >= 0 ? picture_of(second, second_linear) : NULL;
	if (!to->pixels || (a && !a->pixels) || (b && !b->pixels))
		return 0;
	switch (e->kind) {
	case STEP_ALPHA:
		darken_pixels(to, a);
		return 1;
	case E_FE_OFFSET:
		e->linear = first->linear;
		move_pixels(to, a, (int) e->x, (int) e->y);
		return 1;
	case E_FE_TILE:
		e->linear = first->linear;
		tile_pixels(to, a, first->cell);
		return 1;
	case E_FE_FLOOD:
		fill_pixels(to, e->color);
		return 1;
	case E_FE_GAUSSIAN_BLUR:
		return blur_pixels(to, a, e->x, e->y);
	case E_FE_COLOR_MATRIX:
		mix_pixels(to, a, e->matrix);
		return 1;
	case E_FE_COMPONENT_TRANSFER: {
		float tables[4][256];
		find_functions(s, node_at(s->document, e->node), tables);
		map_pixels(to, a, tables);
		return 1;
	}
	case E_FE_MERGE:
	case E_FE_BLEND:
		move_pixels(to, b, 0, 0);
		add_canvas(to, a, 255, e->mode);
		return 1;
	case E_FE_COMPOSITE:
		return join_pixels(to, a, b, e->mode, e->matrix);
	case E_FE_MORPHOLOGY:
		if (e->x || e->y)
			return spread_pixels(to, a, (int) e->x, (int) e->y, e->mode);
		move_pixels(to, a, 0, 0);
		return 1;
	case E_FE_CONVOLVE_MATRIX: {
		Weights w;
		if (find_weights(s, e, &w))
			return sum_pixels(to, a, &w);
		move_pixels(to, a, 0, 0);
		return 1;
	}
	case E_FE_DISPLACEMENT_MAP: {
		const Node *n = node_at(s->document, e->node);
		const int parts[2] = { find_word(s, n, A_X_CHANNEL_SELECTOR, "R G B A", 3), find_word(s, n, A_Y_CHANNEL_SELECTOR, "R G B A", 3) };
		e->linear = first->linear;
		shift_pixels(to, a, b, e->x, e->y, parts);
		return 1;
	}
	case E_FE_TURBULENCE: {
		Noise n;
		find_noise(s, f, e, &n);
		make_noise(to, &n);
		return 1;
	}
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING: {
		Light l;
		find_light(s, f, e, &l);
		return light_pixels(to, a, &l);
	}
	case E_FE_IMAGE:
		draw_linked(s, f, e);
		return 1;
	default:
		move_pixels(to, a, 0, 0);
		return 1;
	}
}

void
run_filter(Scene *s, Filter *f, Canvas *layer)
{
	f->steps[0].canvas = *layer;
	*layer = (Canvas) { 0 };
	for (int i = 0; i < f->count; i++)
		if (f->steps[i].kind == STEP_SOURCE)
			s->busy[f->steps[i].node] |= s->mark;
	for (int i = 1; i < f->count && !s->status; i++) {
		Step *e = &f->steps[i];
		if (!e->uses)
			continue;
		const int empty = no_area(e->area);
		if (!open_canvas(&e->canvas, e->area) || (!empty && !run_step(s, f, e)))
			fail(s, 413);
		for (int k = 0; k < 2 && !empty; k++)
			if (e->reads[k] >= 0 && !--step_at(f, e->reads[k])->uses)
				clear_step(step_at(f, e->reads[k]));
	}
	for (int i = 0; i < f->count; i++)
		if (f->steps[i].kind == STEP_SOURCE)
			s->busy[f->steps[i].node] &= (uint8_t) ~s->mark;
	Step *last = &f->steps[f->count - 1];
	if (last->canvas.pixels) {
		*layer = *picture_of(last, 0);
		last->canvas.pixels = NULL;
	}
}

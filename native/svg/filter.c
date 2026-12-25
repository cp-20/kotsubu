/* What the filters of an element do, as a list of steps. Each one makes a
 * picture from those of one or two earlier ones. */
#include "filter.h"
#include <stdlib.h>
#include "effects.h"

/* What is known while the elements in a filter are read */
typedef struct {
	int source;                 /* the number of the step for the element */
	int last;                   /* the step before this element */
	int boxed;                  /* They are parts of the box around the element. */
	double wide, high;          /* the length of 1 */
	Box region;
	Box drawn;                  /* what is there before the next filter, in user space */
} Reader;

/* What a proof has to know about a filter which gets more steps, and what
 * changes then */
#define FILLING(f) (object(f, sizeof(Filter)) && STEPS(f))
#define READER(r) (object(r, sizeof(Reader)) && READING_STEPS(r))
#define GROWS(f) (f)->count, (f)->failed, whole((f)->steps)
#define READING_STEPS(r) ((r)->source >= 0 && (r)->source <= MOST_STEPS && (r)->last >= -1 && (r)->last <= MOST_STEPS)
#define GROWN(f) ((f)->count >= 1 && (f)->count <= (f)->most)

/* ---- Steps ---- */

/* The next integer below v, also for numbers which are too large */
static int
floor_of(double v)
PROMISE(needs(1) writes() gives(returned >= -FAR && returned <= FAR))
{
	return limited_between(-FAR, floor(v), FAR);
}

/* A distance in pixels. Everything has left the picture after this many. */
enum { MOST_OFFSET = 4 * FAR };
static int
steps_in(double v)
{
	return limited_between(-MOST_OFFSET, v, MOST_OFFSET);
}

/* The pixels which a box touches, apart from rounding errors */
static Area
touched(const Transform *m, const Box *b)
PROMISE(needs(object(m, sizeof(Transform)) && object(b, sizeof(Box))) writes())
{
	const Box p = move_box(m, b);
	if (!(b->right > b->left && b->bottom > b->top))
		return (Area) { 0, 0, 0, 0 };
	return (Area) { floor_of(p.left + 1e-4), floor_of(p.top + 1e-4), floor_of(p.right - 1e-4) + 1, floor_of(p.bottom - 1e-4) + 1 };
}

/* Add a step. There is always at least one. */
static Step *
add_step(Filter *f, const Box *region, int kind, int first, int second)
PROMISE(
	needs(FILLING(f) && object(region, sizeof(Box)))
	writes(GROWS(f))
	gives(GROWN(f) && f->count >= before(f->count))
	gives(within(f->steps, returned, f->steps + f->count - 1))
)
{
	if (f->count == f->most) {
		f->failed = 1;
		return &f->steps[f->count - 1];
	}
	Step *e = &f->steps[f->count++];
	*e = (Step) { .kind = kind, .reads = { first, second }, .region = *region, .at = -1, .other = -1 };
	e->cell = e->limits = touched(&f->matrix, region);
	return e;
}

static Step *
step_at(const Filter *f, int number)
PROMISE(needs(FILLING(f)) writes() gives(within(f->steps, returned, f->steps + f->most - 1)))
{
	return &f->steps[number >= 0 && number < f->count ? number : 0];
}

/* Begin with the filter for a region. */
static void
add_source(Filter *f, Reader *r, const Box *region)
PROMISE(
	needs(FILLING(f) && READER(r) && object(region, sizeof(Box)))
	writes(r->region, r->source, f->region, GROWS(f))
	gives(GROWN(f) && f->count >= before(f->count))
	gives(r->source >= 0 && r->source <= MOST_STEPS)
)
{
	r->region = *region;
	add_box(&f->region, region);
	r->source = f->count;
	add_step(f, &r->region, STEP_SOURCE, f->count - 1, -1);
	Step *e = add_step(f, &r->region, STEP_ALPHA, r->source, -1);
	e->black = e->plain = 1;
}

/* Only change these pixels, like the last steps of the same element. */
static void
add_color(Filter *f, const Reader *r, int input, const float m[20], int linear)
PROMISE(needs(FILLING(f) && READER(r) && object(m, sizeof(float) * 20)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	Step *e = add_step(f, &r->region, E_FE_COLOR_MATRIX, input, -1);
	memcpy(e->matrix, m, sizeof(e->matrix));
	e->linear = linear;
	e->black = e->plain = 1;
	for (int i = 0; i < 20; i++) {
		e->black &= i >= 15 || m[i] == 0;
		e->plain &= i % 5 > 2 || m[i] == 0;
	}
}

static void
add_blur(Filter *f, const Reader *r, int input, double x, double y, int linear)
PROMISE(needs(FILLING(f) && READER(r)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	const Transform *m = &f->matrix;
	const int black = step_at(f, input)->black;
	Step *e = add_step(f, &r->region, E_FE_GAUSSIAN_BLUR, input, -1);
	e->x = fmax(x, 0) * m->a;
	e->y = fmax(y, 0) * m->d;
	e->linear = linear;
	e->black = black;
}

static void
add_offset(Filter *f, const Reader *r, int input, double x, double y)
PROMISE(needs(FILLING(f) && READER(r)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	const Transform *m = &f->matrix;
	const Step from = *step_at(f, input);
	Step *e = add_step(f, &r->region, E_FE_OFFSET, input, -1);
	e->x = round(x * m->a);
	e->y = round(y * m->d);
	e->linear = from.linear;
	e->black = from.black;
}

static void
add_merge(Filter *f, const Reader *r, int top, int under, int linear)
PROMISE(needs(FILLING(f) && READER(r)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	const int black = step_at(f, top)->black && step_at(f, under)->black;
	Step *e = add_step(f, &r->region, E_FE_MERGE, top, under);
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
PROMISE(needs(i >= 0 && i <= 2) writes())
{
	const double v = (color >> 8 * (2 - i) & 255) / 255.;
	return (float) (linear ? linear_part(v) : v);
}

/* A picture on top of its own shadow */
static void
add_shadow(Filter *f, const Reader *r, int input, double blur_x, double blur_y, double x, double y, uint32_t color, double opacity, int linear)
PROMISE(needs(FILLING(f) && READER(r)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	float m[20] = { 0 };
	for (int i = 0; i < 3; i++)
		m[5 * i + 4] = color_part(color, i, linear);
	m[18] = (float) ((color >> 24) / 255. * opacity);
	add_blur(f, r, input, blur_x, blur_y, step_at(f, input)->linear);
	add_color(f, r, (f->count - 1), m, linear);
	add_offset(f, r, (f->count - 1), x, y);
	add_merge(f, r, input, (f->count - 1), linear);
}

/* ---- Colors ---- */

static const float same_color[20] = { 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0 };

/* The same number of each part of a color, and what is added to it */
static void
scale_colors(float m[20], double slope, double more)
PROMISE(needs(object(m, sizeof(float) * 20)) writes(whole(m)))
{
	for (int i = 0; i < 3; i++) {
		m[6 * i] = (float) slope;
		m[5 * i + 4] = (float) more;
	}
}

/* Mix a color with others: v = 0 is `to`, and 1 leaves it as it is. */
static void
mix_colors(float m[20], const double to[9], double v)
PROMISE(needs(object(m, sizeof(float) * 20) && object(to, sizeof(double) * 9)) writes(whole(m)))
{
	for (int i = 0; i < 9; i++)
		m[i / 3 * 5 + i % 3] = (float) (to[i] + ((i % 4 == 0) - to[i]) * v);
}

static void
turn_colors(float m[20], double degrees)
PROMISE(needs(object(m, sizeof(float) * 20)) writes(whole(m)))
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

/* Add the filter for a function. In contrast to elements, it has no region: It
 * changes everything that is there, and that it reaches. */
static void
add_function(Filter *f, Reader *r, const Effect *e)
PROMISE(
	needs(FILLING(f) && READER(r) && object(e, sizeof(Effect)))
	writes(r->region, r->source, r->drawn, f->region, GROWS(f))
	gives(f->count >= 0 && f->count <= f->most && r->source >= 0 && r->source <= MOST_STEPS)
)
{
	const double *v = e->values, part = fmin(v[0], 1), reach = 3 * (e->kind == EFFECT_BLUR ? v[0] : v[2]);
	const Box b = r->drawn;
	if (is_empty(&b))
		return;
	const Box wide = { b.left - reach, b.top - reach, b.right + reach, b.bottom + reach };
	if (e->kind == EFFECT_BLUR)
		r->drawn = wide;
	else if (e->kind == EFFECT_SHADOW)
		add_box(&r->drawn, &(Box) { wide.left + v[0], wide.top + v[1], wide.right + v[0], wide.bottom + v[1] });
	const Box drawn = r->drawn;
	add_source(f, r, &drawn);
	float m[20];
	memcpy(m, same_color, sizeof(m));
	switch (e->kind) {
	case EFFECT_BLUR:
		add_blur(f, r, r->source, v[0], v[0], 0);
		return;
	case EFFECT_SHADOW:
		add_shadow(f, r, r->source, v[2], v[2], v[0], v[1], e->color, 1, 0);
		return;
	case EFFECT_TURN:
		turn_colors(m, v[0]);
		break;
	case EFFECT_BRIGHTNESS:
		scale_colors(m, v[0], 0);
		break;
	case EFFECT_CONTRAST:
		scale_colors(m, v[0], 0.5 - v[0] / 2);
		break;
	case EFFECT_GRAY:
		mix_colors(m, true_grays, 1 - part);
		break;
	case EFFECT_INVERT:
		scale_colors(m, 1 - 2 * part, part);
		break;
	case EFFECT_OPACITY:
		m[18] = (float) part;
		break;
	case EFFECT_SATURATE:
		mix_colors(m, grays, v[0]);
		break;
	default:
		mix_colors(m, sepia, 1 - part);
	}
	add_color(f, r, r->source, m, 0);
}

/* ---- Elements ---- */

/* One number, or two of them. Returns whether there are valid ones. */
static int
find_pair(const Scene *s, const Node *n, int name, double v[2])
PROMISE(needs(GIVEN(s, n) && object(v, sizeof(double) * 2)) writes(whole(v)))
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
find_input(const Document *d, const Filter *f, const Reader *r, const Node *n, int name)
PROMISE(
	needs(TREE(d) && FILLING(f) && READER(r) && NODE(d, n))
	writes()
	gives(returned >= 0 && returned <= MOST_STEPS + 1)
)
{
	const Attribute *a = find_attribute(d, n, name);
	if (a) {
		if (range_is(d, a->value, "SourceAlpha"))
			return r->source + 1;
		if (range_is(d, a->value, "SourceGraphic") || range_is(d, a->value, "BackgroundImage") ||
			range_is(d, a->value, "BackgroundAlpha") || range_is(d, a->value, "FillPaint") || range_is(d, a->value, "StrokePaint"))
			return r->source;
		for (int i = r->last; i > r->source + 1; i--)
		LOOP(writes(i) keeps(i <= r->last && i >= -1) lessens(i + 1))
			if (step_at(f, i)->named && same_range(d, step_at(f, i)->name, a->value))
				return i;
	}
	return r->last > r->source + 1 ? r->last : r->source;
}

static void
find_matrix(const Scene *s, const Node *n, float m[20])
PROMISE(needs(GIVEN(s, n) && object(m, sizeof(float) * 20)) writes(whole(m)))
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
PROMISE(needs(GIVEN(s, n) && object(values, sizeof(float) * 256)) writes(whole(values)))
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
	COUNTS(i, 256, whole(values))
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
	LOOP(writes(count, v, t.at) keeps(READING(&t) && count >= 0 && (size_t) count <= t.at) lessens(REST(&t)))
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
	for (int i = 0; i < 256; i++)
	LOOP(writes(i, place, v, next, t.at, whole(values)) keeps(i >= 0 && i <= 256 && READING(&t)) lessens(256 - i))
	{
		const int64_t at = (int64_t) i * (type == 1 ? count - 1 : count);
		const int wanted = (int) (at / 255 < count - 1 ? at / 255 : count - 1 - (type == 1 && count > 1));
		while (place < wanted)
		LOOP(writes(place, v, next, t.at) keeps(READING(&t)) lessens((int64_t) wanted - place))
		{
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
find_functions(Scene *s, const Node *n, float tables[4][256])
PROMISE(needs(SOURCE(s) && NODE(s->document, n) && object(tables, sizeof(float) * 4 * 256)) writes(whole(tables), s->work, s->status))
{
	for (int k = 0; k < 4 * 256; k++)
	COUNTS(k, 4 * 256, whole(tables))
		tables[k / 256][k % 256] = (float) (k % 256) / 255;
	for (uint32_t i = n->child; i && charge(s, PRICE_NODE); i = next_node(s->document, i))
	LOOP(writes(i, whole(tables), s->work, s->status) keeps(1) lessens(NODES_LEFT(i)))
	{
		const Node *child = node_at(s->document, i);
		const int kind = child->kind;
		const int part = kind == E_FE_FUNC_R ? 0 : kind == E_FE_FUNC_G ? 1 : kind == E_FE_FUNC_B ? 2 : kind == E_FE_FUNC_A ? 3 : -1;
		if (part >= 0 && charge(s, PRICE_FUNCTION) && charge_attribute(s, find_attribute(s->document, child, A_TABLE_VALUES)))
			find_function(s, child, tables[part]);
	}
}

/* The part of the picture that an element changes. The usual one is there
 * already. */
static void
find_region(const Scene *s, const Reader *r, const Box *object, const Place *place, const Node *n, Box *region)
PROMISE(
	needs(MEASURED(s, place, n) && object(r, sizeof(Reader)) && object(object, sizeof(Box)) && object(region, sizeof(Box)))
	writes(*region)
)
{
	double x, y, w = region->right - region->left, h = region->bottom - region->top;
	if (find_unit(s, place, n, A_X, ACROSS, r->boxed, &x))
		region->left = r->boxed ? object->left + x * r->wide : x;
	if (find_unit(s, place, n, A_Y, DOWN, r->boxed, &y))
		region->top = r->boxed ? object->top + y * r->high : y;
	if (find_unit(s, place, n, A_WIDTH, ACROSS, r->boxed, &w))
		w *= r->wide;
	if (find_unit(s, place, n, A_HEIGHT, DOWN, r->boxed, &h))
		h *= r->high;
	region->right = region->left + w;
	region->bottom = region->top + h;
}

static int
is_input(const Reader *r, int number)
{
	return number <= r->source + 1;
}

/* A picture with a color, also if there is no other one */
static void
add_flood(Filter *f, const Reader *r, uint32_t color)
PROMISE(needs(FILLING(f) && READER(r)) writes(GROWS(f)) gives(GROWN(f) && f->count >= before(f->count)))
{
	Step *e = add_step(f, &r->region, E_FE_FLOOD, -1, -1);
	e->color = color;
	e->black = !(color & 0xffffff);
}

/* The steps of feMerge. Returns the usual region of the result. */
static Box
add_merges(Scene *s, Filter *f, const Reader *r, const Node *n, int linear)
PROMISE(
	needs(SOURCE(s) && FILLING(f) && READER(r) && NODE(s->document, n))
	writes(GROWS(f), s->work, s->status)
	gives(GROWN(f))
)
{
	Box around = r->region;
	int below = -1, all = 1;
	for (uint32_t i = n->child; i && charge(s, PRICE_NODE); i = next_node(s->document, i))
	LOOP(writes(i, around, below, all, GROWS(f), s->work, s->status) keeps(f->count >= 0 && f->count <= f->most && below < f->count) lessens(NODES_LEFT(i)))
	{
		if (node_at(s->document, i)->kind != E_FE_MERGE_NODE)
			continue;
		charge(s, PRICE_ELEMENT + (uint64_t) f->count * PRICE_NODE);
		const int top = find_input(s->document, f, r, node_at(s->document, i), A_IN);
		if (is_input(r, top))
			all = 0;
		if (below < 0)
			around = step_at(f, top)->region;
		else
			add_box(&around, &step_at(f, top)->region);
		if (below >= 0)
			add_merge(f, r, top, below, linear);
		else
			add_offset(f, r, top, 0, 0);
		below = f->count - 1;
	}
	if (below < 0)
		add_flood(f, r, 0);
	return below < 0 || !all ? r->region : around;
}

/* A light on a surface. It is dark without a lamp. */
static void
add_light(Scene *s, Filter *f, const Reader *r, const Node *n, const Style *style, int first)
PROMISE(
	needs(SOURCE(s) && FILLING(f) && READER(r) && NODE(s->document, n) && object(style, sizeof(Style)))
	writes(GROWS(f), s->work, s->status)
	gives(GROWN(f) && f->count >= before(f->count))
)
{
	const Document *d = s->document;
	uint32_t i = n->child;
	while (i && charge(s, PRICE_NODE) && node_at(d, i)->kind != E_FE_DISTANT_LIGHT && node_at(d, i)->kind != E_FE_POINT_LIGHT && node_at(d, i)->kind != E_FE_SPOT_LIGHT)
	LOOP(writes(i, s->work, s->status) keeps(1) lessens(NODES_LEFT(i)))
		i = next_node(d, i);
	if (!i) {
		add_flood(f, r, 0);
		return;
	}
	const int linear = style->all.linear_filter;
	Step *e = add_step(f, &r->region, n->kind, first, -1);
	e->plain = 1;
	e->matrix[0] = color_part(style->light, 2, linear);
	e->matrix[1] = color_part(style->light, 1, linear);
	e->matrix[2] = color_part(style->light, 0, linear);
	e->lamp = i;
	e->linear = linear;
}

/* What an element says about a step that is made of nothing else */
static void
find_step(Scene *s, const Transform *m, const Reader *r, const Node *n, Step *e)
PROMISE(
	needs(SOURCE(s) && object(m, sizeof(Transform)) && object(r, sizeof(Reader)) && NODE(s->document, n) && object(e, sizeof(Step)))
	writes(*e, s->work, s->status)
)
{
	const int kind = n->kind, linear = e->linear;
	double v[2] = { 0, 0 };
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
		e->left = x > -1 && x < e->width ? limited(x, e->width) : e->width / 2;
		e->top = y > -1 && y < e->height ? limited(y, e->height) : e->height / 2;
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
	}
}

/* The usual region of a step is around those of its inputs. */
static Box
region_around(const Filter *f, const Reader *r, int kind, int first, int second)
PROMISE(needs(FILLING(f) && READER(r)) writes())
{
	if (first < 0 || kind == E_FE_TILE || is_input(r, first) || (second >= 0 && is_input(r, second)))
		return r->region;
	Box around = step_at(f, first)->region;
	if (second >= 0)
		add_box(&around, &step_at(f, second)->region);
	return around;
}

static void
add_element(Scene *s, Filter *f, Reader *r, uint32_t number, const Place *place)
PROMISE(
	needs(SOURCE(s) && FILLING(f) && READER(r) && object(place, sizeof(Place)) && object(place->style, sizeof(Style)))
	writes(GROWS(f), r->last, s->work, s->status)
	gives(GROWN(f) && r->last >= -1 && r->last <= MOST_STEPS)
)
{
	const Node *n = node_at(s->document, number);
	const Style *style = place->style;
	const int linear = style->all.linear_filter, kind = n->kind;
	r->last = f->count - 1;
	charge(s, PRICE_ELEMENT + (uint64_t) f->count * PRICE_NODE);
	int first = -1, second = -1;
	double v[2] = { 0, 0 };
	if (kind != E_FE_FLOOD && kind != E_FE_TURBULENCE && kind != E_FE_IMAGE && kind != E_FE_MERGE)
		first = find_input(s->document, f, r, n, A_IN);
	if (kind == E_FE_BLEND || kind == E_FE_COMPOSITE || kind == E_FE_DISPLACEMENT_MAP)
		second = find_input(s->document, f, r, n, A_IN2);
	Box around = region_around(f, r, kind, first, second);
	switch (kind) {
	case E_FE_FLOOD:
		add_flood(f, r, with_opacity(style->flood, style->flood_opacity));
		break;
	case E_FE_OFFSET:
		find_number(s, n, A_DX, &v[0]);
		find_number(s, n, A_DY, &v[1]);
		add_offset(f, r, first, v[0] * r->wide, v[1] * r->high);
		break;
	case E_FE_GAUSSIAN_BLUR:
		find_pair(s, n, A_STD_DEVIATION, v);
		add_blur(f, r, first, v[0] * r->wide, v[1] * r->high, linear);
		break;
	case E_FE_DROP_SHADOW: {
		double x = 2, y = 2;
		v[0] = v[1] = 2;
		find_pair(s, n, A_STD_DEVIATION, v);
		find_number(s, n, A_DX, &x);
		find_number(s, n, A_DY, &y);
		add_shadow(f, r, first, v[0] * r->wide, v[1] * r->high, x * r->wide, y * r->high, style->flood, style->flood_opacity, linear);
		break;
	}
	case E_FE_COLOR_MATRIX: {
		float matrix[20];
		find_matrix(s, n, matrix);
		add_color(f, r, first, matrix, linear);
		break;
	}
	case E_FE_MERGE:
		around = add_merges(s, f, r, n, linear);
		break;
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING:
		add_light(s, f, r, n, style, first);
		break;
	default: {
		Step *e = add_step(f, &r->region, kind, first, second);
		e->linear = linear;
		find_step(s, &f->matrix, r, n, e);
		if (kind == E_FE_TILE) {
			e->linear = step_at(f, first)->linear;
			e->black = step_at(f, first)->black;
		}
	}
	}
	find_region(s, r, &f->object, place, n, &around);
	Step *e = step_at(f, f->count - 1);
	e->node = number;
	e->region = around;
	e->cell = touched(&f->matrix, &around);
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
	return s->busy[number < s->document->count ? number : 0];
}

/* A filter element. Returns whether it is a valid one, or -1 if its links go
 * around in a circle. */
static int
add_filter(Scene *s, Filter *f, Reader *r, uint32_t number, const Place *here)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(s->busy, s->document->count) && FILLING(f) && READER(r))
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	writes(GROWS(f), f->region, *r, s->work, s->status)
	gives(f->count >= 0 && f->count <= f->most && READING_STEPS(r) && (returned <= 0 || f->count >= 1))
)
{
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	if (n->kind != E_FILTER)
		return 0;
	if (is_busy(s, number))
		return -1;
	const uint32_t itself = number;
	Style style;
	style_of(s, number, &style);
	Place place = *here;
	place.style = &style;
	const Box *b = &f->object;
	const double w = b->right - b->left, h = b->bottom - b->top;
	const int box = !take_word(s, number, A_FILTER_UNITS, "objectBoundingBox userSpaceOnUse", 0);
	r->boxed = take_word(s, number, A_PRIMITIVE_UNITS, "userSpaceOnUse objectBoundingBox", 0);
	r->wide = r->boxed ? w : 1;
	r->high = r->boxed ? h : 1;
	const double wide = box ? 1 : place.width, high = box ? 1 : place.height;
	double x = -0.1 * wide, y = -0.1 * high, width = 1.2 * wide, height = 1.2 * high;
	take_unit(s, &place, number, A_X, ACROSS, box, &x);
	take_unit(s, &place, number, A_Y, DOWN, box, &y);
	take_unit(s, &place, number, A_WIDTH, ACROSS, box, &width);
	take_unit(s, &place, number, A_HEIGHT, DOWN, box, &height);
	if (!(width > 0 && height > 0) || ((box || r->boxed) && !(w > 0 && h > 0)))
		return 0;
	const Box region = box ? (Box) { b->left + x * w, b->top + y * h, b->left + (x + width) * w, b->top + (y + height) * h } :
		(Box) { x, y, x + width, y + height };
	/* The elements come from the first filter which has some. */
	uint32_t i = 0;
	for (int links = 0; !i && links < MOST_LINKS && node_at(d, number)->kind == E_FILTER; links++)
	COUNTS(links, MOST_LINKS, i, number, s->work, s->status)
	{
		for (i = node_at(d, number)->child; i && charge(s, PRICE_NODE) && node_at(d, i)->kind == E_WORDS;)
		LOOP(writes(i, s->work, s->status) keeps(1) lessens(NODES_LEFT(i)))
			i = next_node(d, i);
		number = i ? number : find_link(s, node_at(d, number));
	}
	while (i && charge(s, PRICE_NODE) && !is_effect(node_at(d, i)->kind))
	LOOP(writes(i, s->work, s->status) keeps(1) lessens(NODES_LEFT(i)))
		i = next_node(d, i);
	if (!i)
		return 0;
	style_of(s, number, &style);
	r->drawn = region;
	add_source(f, r, &region);
	step_at(f, r->source)->node = itself;
	for (; i && charge(s, PRICE_NODE); i = next_node(d, i))
	LOOP(writes(i, GROWS(f), r->last, s->work, s->status) keeps(GROWN(f) && READING_STEPS(r)) lessens(NODES_LEFT(i)))
	{
		const int kind = node_at(d, i)->kind;
		if (!is_effect(kind))
			continue;
		if (kind == E_FE_IMAGE && is_busy(s, find_link(s, node_at(d, i))))
			return -1;
		Style own;
		style_inside(s, i, &style, &own);
		Place inside = *here;
		inside.style = &own;
		add_element(s, f, r, i, &inside);
	}
	return 1;
}

APART int
open_filter(Scene *s, Filter *f, const Place *here, const Box *object, const Box *drawn)
{
	const Document *d = s->document;
	*f = (Filter) { .matrix = here->matrix, .width = here->width, .height = here->height, .object = *object, .region = nowhere };
	f->most = MOST_STEPS;
	f->steps = malloc(sizeof(Step) * MOST_STEPS);
	if (!f->steps) {
		fail(s, 413);
		return FILTER_BROKEN;
	}
	if (is_empty(object))
		f->object = (Box) { 0, 0, 0, 0 };
	Reader r = { .last = -1, .drawn = *drawn };
	Text t = text_of(d, here->style->filter);
	int broken = 0, valid;
	Text other;
	Range name;
	Effect e;
	while (!at_end(&t))
	LOOP(
		writes(t.at, other, name, e, broken, valid, r, f->region, GROWS(f), s->work, s->status)
		keeps(READING(&t) && f->count >= 0 && f->count <= f->most && READING_STEPS(&r))
		lessens(REST(&t))
	)
	{
		other = t;
		if (read_link(&other, &name)) {
			t.at = other.at;
			valid = add_filter(s, f, &r, node_named(d, name), here);
			broken |= !valid;
		} else {
			valid = read_effect(&t, here->style, &e) ? 1 : -1;
			if (valid > 0)
				add_function(f, &r, &e);
		}
		/* A circle makes the whole list invalid. */
		if (valid < 0) {
			f->count = 0;
			return FILTER_NONE;
		}
	}
	if (f->failed)
		fail(s, 413);
	return s->status ? FILTER_BROKEN : f->count ? FILTER_READY : broken ? FILTER_BROKEN : FILTER_NONE;
}

void
close_filter(Filter *f)
{
	free(f->steps);
	free(f->pixels);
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

/* Whether transparent pixels become visible because of their alpha */
static APART int
adds_alpha(Scene *s, const Step *e)
PROMISE(needs(SOURCE(s) && object(e, sizeof(Step))) writes(s->work, s->status))
{
	float tables[4][256];
	find_functions(s, node_at(s->document, e->node), tables);
	return tables[3][0] > 0;
}

/* Where a step can leave something else than transparent pixels, if its inputs
 * have them in this area */
static Area
filled_area(Scene *s, const Step *e, Area a)
PROMISE(needs(SOURCE(s) && object(e, sizeof(Step))) writes(s->work, s->status))
{
	switch (e->kind) {
	case E_FE_OFFSET:
		return moved_area(a, steps_in(e->x), steps_in(e->y));
	case E_FE_GAUSSIAN_BLUR:
		return blur_fills(a, e->x, e->y);
	case E_FE_MORPHOLOGY:
		return e->mode && !no_area(a) ? wider_area(a, steps_in(e->x), steps_in(e->y)) : a;
	case E_FE_COLOR_MATRIX:
		return e->matrix[19] > 0 ? e->limits : a;
	case E_FE_COMPOSITE:
		return e->mode == JOIN_SUM && e->matrix[3] > 0 ? e->limits : a;
	case STEP_SOURCE:
	case STEP_ALPHA:
	case E_FE_MERGE:
	case E_FE_BLEND:
		return a;
	case E_FE_COMPONENT_TRANSFER:
		return adds_alpha(s, e) ? e->limits : a;
	default:
		return e->limits;
	}
}

/* What a step reads from one of its inputs, whose own pixels are in `cell` */
static Area
read_area(const Step *e, int which, Area cell)
PROMISE(needs(object(e, sizeof(Step))) writes())
{
	switch (e->kind) {
	case E_FE_OFFSET:
		return moved_area(e->area, -steps_in(e->x), -steps_in(e->y));
	case E_FE_GAUSSIAN_BLUR:
		return blur_reads(e->area, e->x, e->y);
	case E_FE_MORPHOLOGY:
		return wider_area(e->area, steps_in(e->x), steps_in(e->y));
	case E_FE_CONVOLVE_MATRIX:
		return e->mode > EDGE_NONE ? e->limits : wider_area(e->area, e->width, e->height);
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING:
		return wider_area(e->area, 1, 1);
	case E_FE_DISPLACEMENT_MAP:
		return which ? e->area : wider_area(e->area, reach_of(e->x), reach_of(e->y));
	case E_FE_TILE:
		return cell;
	default:
		return e->area;
	}
}

/* The first place from `at` on that isn't among these pixels */
static int
place_behind(int at, int size, int from, int count)
PROMISE(
	needs(at >= 0 && at <= MOST_ROOM && size >= 0 && size <= MOST_LAYER)
	writes()
	gives(returned >= at && returned <= MOST_ROOM)
)
{
	const int is_there = from >= 0 && count > 0 && from <= MOST_ROOM - count && from < at + size && from + count > at;
	return is_there ? from + count : at;
}

/* The functions below work with copies of steps, because a proof has to look
 * through the whole list for each access. */

/* Remember which pixels of an input a step needs. */
static void
need_input(Filter *f, const Step *e, int which)
PROMISE(needs(FILLING(f) && object(e, sizeof(Step)) && which >= 0 && which <= 1) writes(whole(f->steps)))
{
	if (e->reads[which] < 0)
		return;
	Step from = *step_at(f, e->reads[which]);
	add_area(&from.needed, read_area(e, which, from.cell));
	/* Each step has two inputs, so this is never more. */
	from.uses += from.uses < 2 * MOST_STEPS;
	*step_at(f, e->reads[which]) = from;
}

/* A place for the pixels of a step, where no other ones are needed */
static int
find_place(Scene *s, Filter *f, int size)
PROMISE(
	needs(object(s, sizeof(Scene)) && FILLING(f) && f->room >= 0 && f->room <= MOST_ROOM)
	writes(f->room, s->work, s->status)
	gives(f->room >= 0 && f->room <= MOST_ROOM)
)
{
	if (size < 0 || size > MOST_LAYER) {
		fail(s, 413);
		return 0;
	}
	int at = 0;
	for (int last = -1; last < at && at < MOST_ROOM && charge(s, (uint64_t) f->count * PRICE_NODE);)
	LOOP(writes(last, at, s->work, s->status) keeps(at >= 0 && at <= MOST_ROOM && last <= at && last >= -1) lessens(MOST_ROOM + 1 - last))
	{
		last = at;
		for (int i = 0; i < f->count; i++)
		LOOP(writes(i, at) keeps(i >= 0 && i <= f->count && at >= last && at <= MOST_ROOM) lessens(f->count - i))
		{
			const Step *e = &f->steps[i];
			if (e->live) {
				at = place_behind(at, size, e->at, e->size);
				at = place_behind(at, size, e->other, e->size);
			}
		}
	}
	if (at > MOST_ROOM - size) {
		fail(s, 413);
		return 0;
	}
	f->room = at + size > f->room ? at + size : f->room;
	return at;
}

/* How the pixels of a step get into linear RGB or sRGB */
static int
plan_input(Scene *s, Filter *f, int number, int linear)
PROMISE(
	needs(object(s, sizeof(Scene)) && FILLING(f) && f->room >= 0 && f->room <= MOST_ROOM)
	writes(whole(f->steps), f->room, s->work, s->status)
	gives(f->room >= 0 && f->room <= MOST_ROOM)
)
{
	Step e = *step_at(f, number);
	int takes = TAKE_CHANGED;
	if (e.linear == linear || e.black)
		return TAKE_SAME;
	if (e.other >= 0)
		return TAKE_OTHER;
	if (e.uses > 1) {
		e.other = find_place(s, f, e.size);
		takes = TAKE_COPY;
	} else {
		e.linear = linear;
	}
	*step_at(f, number) = e;
	return takes;
}

/* A step has read this input. */
static void
leave_input(Filter *f, int number)
PROMISE(needs(FILLING(f)) writes(whole(f->steps)))
{
	Step from = *step_at(f, number);
	from.uses -= from.uses > 0;
	from.live = from.uses > 0;
	*step_at(f, number) = from;
}

/* Plan where the pixels of a step get computed, and from which ones. All steps
 * before it are planned already. */
static void
plan_step(Scene *s, Filter *f, int number)
PROMISE(
	needs(object(s, sizeof(Scene)) && FILLING(f) && number >= 0 && number < f->count && f->room >= 0 && f->room <= MOST_ROOM)
	writes(whole(f->steps), f->room, s->work, s->status)
	gives(f->room >= 0 && f->room <= MOST_ROOM)
)
{
	Step e = f->steps[number];
	const int size = size_of_area(e.area);
	e.used = e.uses > 0;
	if (size < 0)
		fail(s, 413);
	if (!e.used || size < 0)
		return;
	e.size = size;
	if (number > 0 && number < f->count - 1)
		e.at = find_place(s, f, e.size);
	e.live = 1;
	f->steps[number] = e;
	if (!size)
		return;
	const int kind = e.kind, moves = kind == E_FE_OFFSET || kind == E_FE_TILE || kind == E_FE_DISPLACEMENT_MAP;
	/* Some steps don't care about colors, or don't change them. */
	const Step input = *step_at(f, e.reads[0]);
	for (int k = 0; k < 2; k++) {
		if (e.reads[k] < 0)
			continue;
		const int linear = k ? kind == E_FE_DISPLACEMENT_MAP ? e.mode : e.linear : e.plain || moves ? input.linear : e.linear;
		e.wants[k] = linear != 0;
		e.takes[k] = (uint8_t) plan_input(s, f, e.reads[k], linear);
	}
	if (moves)
		e.linear = input.linear;
	if (kind == E_FE_TILE)
		e.cell = input.cell;
	f->steps[number] = e;
	for (int k = 0; k < 2; k++) {
		if (e.reads[k] >= 0)
			leave_input(f, e.reads[k]);
	}
}

/* Which pixels a step can fill, if this is known for all before it */
static void
find_area(Scene *s, Filter *f, int number, Area all)
PROMISE(
	needs(SOURCE(s) && FILLING(f) && number >= 0 && number < f->count)
	writes(whole(f->steps), s->work, s->status)
)
{
	const Step e = f->steps[number];
	Area a = number ? (Area) { 0, 0, 0, 0 } : all;
	if (e.reads[0] >= 0)
		add_area(&a, step_at(f, e.reads[0])->area);
	if (e.reads[1] >= 0)
		add_area(&a, step_at(f, e.reads[1])->area);
	a = common_area(filled_area(s, &e, a), e.limits);
	f->steps[number].area = a;
}

/* Which of these pixels are needed, if this is known for all steps behind
 * it. Then its inputs are needed too. */
static void
need_area(Filter *f, int number)
PROMISE(needs(FILLING(f) && number >= 0 && number < f->count) writes(whole(f->steps)))
{
	Step e = f->steps[number];
	e.area = common_area(e.area, e.needed);
	if (!e.uses || no_area(e.area))
		e.area = (Area) { 0, 0, 0, 0 };
	f->steps[number] = e;
	if (no_area(e.area))
		return;
	need_input(f, &e, 0);
	need_input(f, &e, 1);
}

APART Area
plan_filter(Scene *s, Filter *f, const Box *drawn, Area wanted)
{
	const Box moved = move_box(&f->matrix, drawn);
	const Area all = area_of(&moved);
	for (int i = 0; i < f->count; i++)
	COUNTS(i, f->count, whole(f->steps), s->work, s->status)
		find_area(s, f, i, all);
	/* The result is needed, and then what this needs. */
	Step last = f->steps[f->count - 1];
	last.needed = wanted;
	last.uses = 1;
	f->steps[f->count - 1] = last;
	for (int i = f->count - 1; i >= 0; i--)
	LOOP(writes(i, whole(f->steps)) keeps(i >= -1 && i < f->count) lessens(i + 1))
		need_area(f, i);
	f->room = 0;
	for (int i = 0; i < f->count; i++)
	LOOP(writes(i, whole(f->steps), f->room, s->work, s->status) keeps(i >= 0 && i <= f->count && f->room >= 0 && f->room <= MOST_ROOM) lessens(f->count - i))
		plan_step(s, f, i);
	f->pixels = malloc(sizeof(uint32_t) * (size_t) (f->room ? f->room : 1));
	if (!f->pixels)
		fail(s, 413);
	return f->steps[0].area;
}

/* The pixels of a step from a place in the shared memory on. Returns whether
 * they fit. */
static int
lay_canvas(const Filter *f, const Step *e, int at, Canvas *c)
PROMISE(
	needs(object(f, sizeof(Filter)) && PLANNED(f) && object(e, sizeof(Step)) && object(c, sizeof(Canvas)))
	writes(*c)
	gives(!returned || CANVAS_PLACE(c))
	gives(!returned || (c->count ? c->count <= f->room && within(f->pixels, c->pixels, f->pixels + (f->room - c->count)) : c->pixels == NULL))
)
{
	const int size = size_of_area(e->area);
	*c = (Canvas) { 0 };
	if (at < 0 || size < 0 || at > f->room || size > f->room - at)
		return 0;
	if (size)
		*c = (Canvas) { .pixels = f->pixels + at, .count = size, .all = e->area, .open = e->area };
	return 1;
}

static void
change_colors(Scene *s, Canvas *c, int linear)
PROMISE(needs(object(s, sizeof(Scene)) && CANVAS(c)) writes(CURVES, s->work, s->status; CANVAS_STATE(c)))
{
	if (!c->count)
		return;
	charge(s, (uint64_t) c->count * PRICE_FILTER);
	if (linear)
		make_linear(c->pixels, (size_t) c->count);
	else
		make_srgb(c->pixels, (size_t) c->count);
}

/* The pixels that a step reads, and where they are */
enum { READ_FAILED, READ_NOTHING, READ_LAYER, READ_STEP };
static int
take_input(Scene *s, const Filter *f, const Canvas *layer, const Step *e, int which, Canvas *c)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(f, sizeof(Filter)) && PLANNED(f) && object(e, sizeof(Step)) && which >= 0 && which <= 1)
	needs(CANVAS(layer) && object(c, sizeof(Canvas)))
	writes(*c, CURVES, s->work, s->status; f->room >= 0: whole(f->pixels); CANVAS_STATE(layer))
	gives(returned >= READ_FAILED && returned <= READ_STEP && (returned == READ_FAILED || CANVAS_PLACE(c)))
	gives(returned != READ_NOTHING || (c->pixels == NULL && c->count == 0))
	gives(returned != READ_LAYER || (c->count == layer->count && layer->pixels != NULL && points(c->pixels, layer->pixels)))
	gives(returned != READ_STEP || (c->count >= 1 && c->count <= f->room && within(f->pixels, c->pixels, f->pixels + (f->room - c->count))))
)
{
	*c = (Canvas) { 0 };
	if (e->reads[which] < 0)
		return READ_NOTHING;
	const int number = e->reads[which] < f->count ? e->reads[which] : 0, takes = e->takes[which];
	const Step from = f->steps[number];
	const int moves = takes == TAKE_COPY || takes == TAKE_OTHER;
	Canvas old = *layer;
	if (number && !lay_canvas(f, &from, from.at, &old))
		return READ_FAILED;
	if (!moves)
		*c = old;
	else if (!lay_canvas(f, &from, from.other, c))
		return READ_FAILED;
	if (!c->count) {
		*c = (Canvas) { 0 };
		return READ_NOTHING;
	}
	if (takes == TAKE_COPY) {
		if (c->count != old.count || !are_apart(c, &old))
			return READ_FAILED;
		charge(s, PRICE_CANVAS + (uint64_t) c->count * PRICE_LAYER);
		memcpy(c->pixels, old.pixels, sizeof(uint32_t) * (size_t) c->count);
	}
	if (takes == TAKE_COPY || takes == TAKE_CHANGED)
		change_colors(s, c, e->wants[which]);
	return number || moves ? READ_STEP : READ_LAYER;
}

static int
find_weights(Scene *s, const Step *e, Weights *w)
PROMISE(
	needs(SOURCE(s) && object(e, sizeof(Step)) && object(w, sizeof(Weights)))
	writes(*w)
	gives(!returned || WEIGHTS_FIT(w))
)
{
	const Node *n = node_at(s->document, e->node);
	const Attribute *a = find_attribute(s->document, n, A_KERNEL_MATRIX), *keep = find_attribute(s->document, n, A_PRESERVE_ALPHA);
	if (!a || e->width < 1 || e->width > MOST_WEIGHTS || e->height < 1 || e->height > MOST_WEIGHTS || e->width * e->height > MOST_WEIGHTS ||
		e->left < 0 || e->left >= e->width || e->top < 0 || e->top >= e->height)
		return 0;
	const int count = e->width * e->height;
	double bias = 0, divisor = 0, sum = 0, all = 0, v;
	find_number(s, n, A_BIAS, &bias);
	find_number(s, n, A_DIVISOR, &divisor);
	*w = (Weights) { .width = e->width, .height = e->height, .edge = e->mode, .limits = e->limits, .bias = (float) bias };
	w->keep_alpha = keep && range_is(s->document, keep->value, "true");
	w->x = e->left;
	w->y = e->top;
	/* The matrix is turned around: Its first number is for the last pixel. */
	const Text begin = text_of(s->document, a->value);
	Text t = begin;
	for (int pass = 0; pass < 2; pass++)
	LOOP(writes(pass, t.at, v, sum, all, divisor, bytes(w->weights, sizeof(w->weights))) keeps(pass >= 0 && pass <= 2 && t.at <= t.length) lessens(2 - pass))
	{
		t.at = begin.at;
		for (int i = 0; i < count; i++)
		LOOP(writes(i, t.at, v, sum, all, bytes(w->weights, sizeof(w->weights))) keeps(i >= 0 && i <= count && t.at <= t.length) lessens(count - i))
		{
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
PROMISE(needs(SOURCE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)) && object(l, sizeof(Light))) writes(*l))
{
	const Node *n = node_at(s->document, e->node), *lamp = node_at(s->document, e->lamp);
	const Transform *m = &f->matrix;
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
PROMISE(
	needs(SOURCE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)) && object(l, sizeof(Noise)))
	writes(*l)
	gives(l->octaves >= 0 && l->octaves <= MOST_OCTAVES)
)
{
	const Node *n = node_at(s->document, e->node);
	const Transform *m = &f->matrix;
	double v[2] = { 0, 0 }, octaves = 1, seed = 0;
	if (find_pair(s, n, A_BASE_FREQUENCY, v) && (v[0] < 0 || v[1] < 0))
		v[0] = v[1] = 0;
	find_number(s, n, A_NUM_OCTAVES, &octaves);
	find_number(s, n, A_SEED, &seed);
	*l = (Noise) {
		.left = m->e, .top = m->f, .across = v[0] / m->a, .down = v[1] / m->d,
		.octaves = octaves < 0 ? 1 : limited(octaves + 0.5, MOST_OCTAVES), .seed = limited_between(INT32_MIN, seed, INT32_MAX),
		.fractal = find_word(s, n, A_TYPE, "turbulence fractalNoise", 0),
		.stitched = find_word(s, n, A_STITCH_TILES, "noStitch stitch", 0), .tile = e->cell,
	};
}

/* An element or a picture that feImage links to */
static void
draw_linked(Scene *s, const Filter *f, const Step *e, Canvas *to)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)))
	needs_canvas(s, to)
	writes(PAINTS(s, to))
	gives(s->depth == before(s->depth))
)
{
	const Node *n = node_at(s->document, e->node);
	const uint32_t link = find_link(s, n);
	Target t = { .canvas = to };
	const Transform shift = { 1, 0, 0, 1, e->region.left, e->region.top };
	Style style;
	Place outside = { .style = &style, .matrix = combine(&f->matrix, &shift), .width = f->width, .height = f->height, .opacity = 1 };
	if (link) {
		style_of(s, node_at(s->document, link)->parent, &style);
		draw_element(s, &t, link, &outside);
	} else {
		style_of(s, e->node, &style);
		style.all.visible = 1;
		outside.matrix = f->matrix;
		draw_picture(s, &t, e->node, &outside, &e->region);
	}
}

static APART void
run_functions(Scene *s, const Step *e, Canvas *to, const Canvas *from)
PROMISE(
	needs(SOURCE(s) && object(e, sizeof(Step)))
	needs(CANVAS(to) && CANVAS(from))
	writes(s->work, s->status; CANVAS_STATE(to))
)
{
	float tables[4][256];
	find_functions(s, node_at(s->document, e->node), tables);
	map_pixels(to, from, tables);
}

static APART int
run_weights(Scene *s, const Step *e, Canvas *to, const Canvas *from)
PROMISE(
	needs(SOURCE(s) && object(e, sizeof(Step)))
	needs(CANVAS(to) && CANVAS(from))
	writes(heap; CANVAS_STATE(to))
)
{
	Weights w;
	if (find_weights(s, e, &w))
		return sum_pixels(to, from, &w);
	move_pixels(to, from, 0, 0);
	return 1;
}

static APART int
run_noise(Scene *s, const Filter *f, const Step *e, Canvas *to)
PROMISE(
	needs(SOURCE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)) && CANVAS(to))
	writes(s->work, s->status; CANVAS_STATE(to))
)
{
	Noise n;
	find_noise(s, f, e, &n);
	if (!charge(s, (uint64_t) to->count * (uint64_t) n.octaves * PRICE_OCTAVE))
		return 0;
	make_noise(to, &n);
	return 1;
}

static APART int
run_light(Scene *s, const Filter *f, const Step *e, Canvas *to, const Canvas *from)
PROMISE(
	needs(SOURCE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)))
	needs(CANVAS(to) && CANVAS(from))
	writes(heap; CANVAS_STATE(to))
)
{
	Light l;
	find_light(s, f, e, &l);
	return light_pixels(to, from, &l);
}

/* What it costs to compute the pixels of a step from those of its inputs */
static uint64_t
price_of(const Step *e, const Canvas *a, const Canvas *b)
{
	const uint64_t all = (uint64_t) e->size, read = (uint64_t) a->count + (uint64_t) b->count;
	switch (e->kind) {
	case E_FE_CONVOLVE_MATRIX:
		return (all + read) * PRICE_FILTER + all * (uint64_t) e->width * (uint64_t) e->height * PRICE_WEIGHT;
	case E_FE_TURBULENCE:
		return all * PRICE_OCTAVE;
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING:
		return all * PRICE_LIGHT;
	default:
		return (all + read) * PRICE_FILTER;
	}
}

/* Compute the pixels of a step from those that it reads. Returns whether there
 * was enough memory. */
static int
run_step(Scene *s, const Filter *f, const Step *e, Canvas *to, const Canvas *a, const Canvas *b)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && object(e, sizeof(Step)) && CANVAS(a) && CANVAS(b))
	needs_canvas(s, to)
	writes(PAINTS(s, to))
	gives(s->depth == before(s->depth))
)
{
	if (!charge(s, price_of(e, a, b)))
		return 0;
	switch (e->kind) {
	case STEP_ALPHA:
		darken_pixels(to, a);
		return 1;
	case E_FE_OFFSET:
		move_pixels(to, a, steps_in(e->x), steps_in(e->y));
		return 1;
	case E_FE_TILE:
		tile_pixels(to, a, e->cell);
		return 1;
	case E_FE_FLOOD:
		fill_pixels(to, e->color);
		return 1;
	case E_FE_GAUSSIAN_BLUR:
		return blur_pixels(to, a, e->x, e->y);
	case E_FE_COLOR_MATRIX:
		mix_pixels(to, a, e->matrix);
		return 1;
	case E_FE_COMPONENT_TRANSFER:
		run_functions(s, e, to, a);
		return 1;
	case E_FE_MERGE:
	case E_FE_BLEND:
		move_pixels(to, b, 0, 0);
		add_canvas(to, a, 255, e->mode);
		return 1;
	case E_FE_COMPOSITE:
		return join_pixels(to, a, b, e->mode, e->matrix);
	case E_FE_MORPHOLOGY:
		if (e->x || e->y)
			return spread_pixels(to, a, steps_in(e->x), steps_in(e->y), e->mode);
		move_pixels(to, a, 0, 0);
		return 1;
	case E_FE_CONVOLVE_MATRIX:
		return run_weights(s, e, to, a);
	case E_FE_DISPLACEMENT_MAP: {
		const Node *n = node_at(s->document, e->node);
		const int parts[2] = { find_word(s, n, A_X_CHANNEL_SELECTOR, "R G B A", 3), find_word(s, n, A_Y_CHANNEL_SELECTOR, "R G B A", 3) };
		shift_pixels(to, a, b, e->x, e->y, parts);
		return 1;
	}
	case E_FE_TURBULENCE:
		return run_noise(s, f, e, to);
	case E_FE_DIFFUSE_LIGHTING:
	case E_FE_SPECULAR_LIGHTING:
		return run_light(s, f, e, to, a);
	case E_FE_IMAGE:
		draw_linked(s, f, e, to);
		return 1;
	default:
		move_pixels(to, a, 0, 0);
		return 1;
	}
}

/* Compute the pixels of a step. Those of the last one go to the result, which is
 * empty. */
static void
fill_step(Scene *s, const Filter *f, int number, const Canvas *layer, const Canvas *result)
PROMISE(
	needs(SCENE(s) && object(f, sizeof(Filter)) && PLANNED(f) && number >= 1 && number < f->count)
	needs(CANVAS(layer) && CANVAS(result))
	needs(BRUSH_MEMORY(&s->brush))
	writes(WORKS(s); f->room >= 0: whole(f->pixels); CANVAS_STATE(layer); CANVAS_STATE(result))
	gives(s->depth == before(s->depth))
)
{
	const Step e = f->steps[number];
	Canvas to = *result, a, b, same = { 0 };
	if (number < f->count - 1) {
		if (!lay_canvas(f, &e, e.at, &to) || !charge(s, PRICE_CANVAS + (uint64_t) to.count * PRICE_LAYER)) {
			fail(s, 413);
			return;
		}
		if (to.count)
			memset(to.pixels, 0, sizeof(uint32_t) * (size_t) to.count);
	}
	if (!to.count)
		return;
	int good = take_input(s, f, layer, &e, 0, &a) && take_input(s, f, layer, &e, 1, &b);
	/* It can read the same pixels twice. */
	if (good && !are_apart(&a, &b)) {
		good = open_layer(s, &same, b.all);
		if (good)
			move_pixels(&same, &b, 0, 0);
		b = same;
	}
	if (!good || !are_apart(&to, &a) || !are_apart(&to, &b) || !run_step(s, f, &e, &to, &a, &b))
		fail(s, 413);
	close_canvas(&same);
}

/* Remember that the filters are in use, or that they aren't any more. */
static void
mark_filters(Scene *s, const Filter *f, int busy)
PROMISE(needs(SOURCE(s) && object(s->busy, s->document->count) && FILLING(f)) writes(whole(s->busy)))
{
	for (int i = 0; i < f->count; i++)
	COUNTS(i, f->count, whole(s->busy))
		if (f->steps[i].kind == STEP_SOURCE && f->steps[i].node < s->document->count)
			s->busy[f->steps[i].node] = (uint8_t) busy;
}

APART void
run_filter(Scene *s, Filter *f, Canvas *layer)
{
	const int last = f->count - 1;
	Canvas result;
	mark_filters(s, f, 1);
	open_layer(s, &result, f->steps[last].area);
	for (int i = 1; i <= last && !s->status; i++)
	LOOP(writes(i, WORKS(s); f->room >= 0: whole(f->pixels); CANVAS_STATE(layer); CANVAS_STATE(&result)) keeps(i >= 1 && i <= last + 1 && s->depth == entered(s->depth)) lessens(last + 1 - i))
		if (f->steps[i].used)
			fill_step(s, f, i, layer, &result);
	mark_filters(s, f, 0);
	if (f->steps[last].linear && !f->steps[last].black)
		change_colors(s, &result, 0);
	close_canvas(layer);
	*layer = result;
}

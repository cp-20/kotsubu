/* Put the letters of a text in their places, and draw them. There is one font
 * for all texts. It is a table that font.mjs makes. */
#include "scene.h"
#include "font.h"
#include <stdlib.h>

enum { MOST_LETTERS = 1 << 16, NO_GLYPH = 255 };

/* What is special about a letter */
enum {
	LETTER_STARTS = 1,          /* It doesn't continue the one before it. */
	LETTER_AT_X = 2,            /* The author gives its place. */
	LETTER_AT_Y = 4,
	LETTER_SPACE = 8,
	LETTER_APART = 16,          /* Lines under a text aren't straight up to here. */
	LETTER_AWAY = 32,           /* There is no place for it. */
	LETTER_FITTED = 64,         /* A child has given these letters their length. */
	LETTER_LAST = 128,          /* The last of them */
};

/* All lengths are in the user space of the text, except where noted. */
typedef struct {
	double x, y, dx, dy, angle; /* what the author wants */
	double width;               /* in units of the font at first */
	double advance;             /* up to the next letter */
	double inset;               /* how far it is to the right of its place */
	double spare;               /* the part of the advance that only fills a line */
	double stretch;
	Transform place;            /* of the area with this width on the baseline */
	uint32_t run;
	uint8_t glyph, flags;
} Letter;

/* Lines along a text, in the order of the bits of text-decoration */
enum { LINE_UNDER, LINE_OVER, LINE_THROUGH_IT, LINES };

/* Letters next to each other in the same element */
typedef struct {
	uint32_t node;
	uint32_t path;              /* the textPath that they are on, or 0 */
	uint32_t lines[LINES];      /* the elements that lines get their paint from, or 0 */
	uint32_t first, end;        /* of the letters. The last one is before the end. */
	double size;                /* of the font */
	double letter_spacing, word_spacing;
	double shift;               /* how much lower its baseline is */
	uint8_t kerning, anchor, faded, transparent;
} Run;

/* A textLength can cover several runs. The inner ones come first. */
typedef struct {
	int from, to, stretches;
	double length;
} TextLength;

/* The values that an element gives to its letters */
enum { GIVEN_X, GIVEN_Y, GIVEN_DX, GIVEN_DY, GIVEN_ANGLE, LISTS };

/* An element of a text, and what it means for the letters in it */
typedef struct {
	uint32_t node, path;
	double size;                /* of its font */
	Range lists[LISTS];         /* the rest of the values for its letters */
	int given;                  /* a bit for each list with a rest */
	double angle;               /* the last one */
	uint32_t lines[LINES];
	double raised;              /* how much higher its baseline is */
	int steps_up, steps_down;   /* the same, but depending on the size of letters */
	uint8_t keeps_spaces, faded, transparent;
	int runs;                   /* how many there were when its last one began, or 0 */
} Level;

typedef struct {
	Letter *letters;
	Run *runs;
	Level *levels;              /* elements inside of each other */
	TextLength *lengths;
	int most_letters, most_runs, most_levels, most_lengths;
	/* The rest changes while the letters are read. */
	int count, runs_count, lengths_count;
	int missing, visible, painted; /* whether any run lacks a glyph, can clip, or can paint */
	int splits;                 /* The next letter doesn't continue this one. */
	int after_space;            /* so another space makes no difference */
	int spare_space;            /* The last letter is one that isn't needed at the end. */
	Box object;
} Words;

/* What a proof has to know about them. What is in the letters and runs can be
 * anything. */
#define WORDS(w) (object(w, sizeof(Words)) && COUNTED_WORDS(w) && object((w)->letters, sizeof(Letter) * (w)->most_letters) && \
	object((w)->runs, sizeof(Run) * (w)->most_runs) && LEVELS(w) && LENGTHS(w))
#define LENGTHS(w) ((w)->most_lengths ? object((w)->lengths, sizeof(TextLength) * (w)->most_lengths) : (w)->lengths == NULL)
#define LEVELS(w) ((w)->most_levels >= 1 && (w)->most_levels <= MOST_DEPTH && object((w)->levels, sizeof(Level) * (w)->most_levels))
#define COUNTED_WORDS(w) ((w)->most_letters >= 0 && (w)->most_letters <= MOST_LETTERS && (w)->count >= 0 && (w)->count <= (w)->most_letters && \
	(w)->most_runs >= 0 && (w)->most_runs <= MOST_LETTERS && (w)->runs_count >= 0 && (w)->runs_count <= (w)->most_runs && \
	(w)->most_lengths >= 0 && (w)->most_lengths <= MOST_LETTERS && (w)->lengths_count >= 0 && (w)->lengths_count <= (w)->most_lengths)
/* There are some, and these are among them. */
#define PLACED(w, from, to) ((w)->runs_count >= 1 && (from) >= 0 && (from) < (to) && (to) <= (w)->count)
#define LETTER(w, l) within((w)->letters, l, (w)->letters + (w)->count - 1)
/* What changes while they are read */
#define WRITTEN(w) (w)->count, (w)->runs_count, (w)->missing, (w)->visible, (w)->painted, (w)->splits, (w)->after_space, (w)->spare_space, \
	whole((w)->letters), whole((w)->runs), whole((w)->levels)
#define ADDED(w) WRITTEN(w), (w)->lengths_count; (w)->most_lengths: whole((w)->lengths)

/* The run of a letter. There is one if there are letters. */
static inline Run *
run_of(const Words *w, const Letter *l)
PROMISE(
	needs(WORDS(w) && w->runs_count >= 1 && w->count >= 1 && LETTER(w, l))
	writes()
	gives(within(w->runs, returned, w->runs + w->runs_count - 1))
)
{
	return &w->runs[l->run < (uint32_t) w->runs_count ? l->run : 0];
}

/* ---- The font ---- */

static int
glyph_of(int character)
PROMISE(needs(1) writes() gives(returned >= 0 && returned <= NO_GLYPH))
{
	int low = 0, high = FONT_GLYPHS;
	while (low < high)
	LOOP(writes(low, high) keeps(low >= 0 && low <= high && high <= FONT_GLYPHS) lessens(high - low))
	{
		const int middle = (low + high) / 2;
		if (font_characters[middle] < character)
			low = middle + 1;
		else
			high = middle;
	}
	return low < FONT_GLYPHS && font_characters[low] == character ? low : NO_GLYPH;
}

static int
glyph_width(int glyph)
{
	return glyph < FONT_GLYPHS ? font_widths[glyph] : 0;
}

/* The width of a space that the font doesn't have, or 0 for other characters */
static int
space_width(int character)
PROMISE(needs(1) writes())
{
	/* Parts of the size of the font */
	static const uint8_t parts[] = { 2, 1, 2, 1, 3, 4, 6, 0, 0, 5, 16 };
	if (character >= 0x2000 && character <= 0x200a && parts[character - 0x2000]) {
		const int n = parts[character - 0x2000];
		return (FONT_UNITS + n / 2) / n;
	}
	switch (character) {
	case 0x2007:
		return glyph_width(glyph_of('0'));
	case 0x2008:
		return glyph_width(glyph_of('.'));
	case 0x202f:
		return glyph_width(glyph_of(' ')) / 2;
	case 0x205f:
		return FONT_UNITS * 4 / 18;
	case 0x85:
	case 0x1680:
	case 0x2028:
	case 0x2029:
	case 0x3000:
		return FONT_UNITS;
	}
	return 0;
}

/* How much closer two glyphs are to each other */
static int
pair_move(int left, int right)
PROMISE(needs(left >= 0 && right >= 0) writes() gives(returned >= -4096 && returned <= 4096))
{
	if (left >= FONT_GLYPHS || right >= FONT_GLYPHS)
		return 0;
	for (int i = font_edges[left]; i < font_edges[left + 1] && i < FONT_PAIRS; i++)
	LOOP(writes(i) keeps(i >= 0) lessens(UINT16_MAX + 1 - i))
		if (font_next[i] == right)
			return font_moves[i];
	return 0;
}

/* Letters that stand upright in vertical lines, with the property
 * Vertical_Orientation of Unicode */
static int
is_upright(int glyph)
{
	switch (glyph < FONT_GLYPHS ? font_characters[glyph] : 0) {
	case 0xa7:
	case 0xa9:
	case 0xae:
	case 0xb1:
	case 0xbc:
	case 0xbd:
	case 0xbe:
	case 0xd7:
	case 0xf7:
	case 0x2020:
	case 0x2021:
	case 0x2122:
	case 0xf6be:
	case 0xf6c3:
		return 1;
	}
	return 0;
}

/* A glyph hasn't more steps than this, nor more points: a point where its
 * outline bends becomes a curve with two points, and each part of it begins
 * with a place where it doesn't bend. */
static int
steps_of(int glyph)
{
	return glyph < FONT_GLYPHS ? 2 * (font_starts[glyph + 1] - font_starts[glyph]) : 0;
}

static void
add_glyph(Outline *o, int glyph, const Transform *m)
PROMISE(needs(OUTLINE(o) && glyph >= 0 && object(m, sizeof(Transform))) writes(OUTLINE_STATE(o)) gives(FILLED(o)))
{
	if (glyph >= FONT_GLYPHS)
		return;
	Point start = { 0, 0 }, bend = { 0, 0 };
	int open = 0, bent = 0;
	for (int i = font_starts[glyph]; i < font_starts[glyph + 1] && i < FONT_POINTS; i++)
	LOOP(writes(i, open, bent, start, bend, OUTLINE_STATE(o)) keeps(i >= 0 && FILLED(o)) lessens(FONT_POINTS + UINT16_MAX - i))
	{
		const uint32_t v = font_points[i];
		const Point p = apply(m, (Point) { (int) (v & 4095) + FONT_LEAST, (int) (v >> 12 & 4095) + FONT_LEAST });
		if (!open) {
			start = p;
			outline_step(o, PATH_MOVE, &p);
			open = 1;
		} else if (v >> 24 & 1) {
			outline_step(o, bent ? PATH_QUAD : PATH_LINE, bent ? (Point[]) { bend, p } : &p);
			bent = 0;
		} else {
			/* Between two bends, the outline goes through their middle. */
			if (bent)
				outline_step(o, PATH_QUAD, (Point[]) { bend, { (bend.x + p.x) / 2, (bend.y + p.y) / 2 } });
			bend = p;
			bent = 1;
		}
		if (v >> 25 & 1) {
			if (bent)
				outline_step(o, PATH_QUAD, (Point[]) { bend, start });
			outline_step(o, PATH_CLOSE, NULL);
			open = bent = 0;
		}
	}
}

/* ---- Paths ---- */

/* Find the path for the letters of a textPath element, and where they start.
 * Returns whether there is one. */
static int
open_path(Scene *s, uint32_t number, const Place *here, double precision, Outline *o, double *start)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(object(o, sizeof(Outline)) && object(start, sizeof(double)))
	writes(*o, *start, s->work, s->status, heap)
	gives(OUTLINE_MEMORY(o))
)
{
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	double given = -1;
	*o = (Outline) { 0 };
	*start = 0;
	const Attribute *a = find_attribute(d, n, A_PATH);
	if (a)
		outline_path(o, text_of(d, a->value));
	if (o->count < 2 && !o->failed) {
		const uint32_t link = find_link(s, n);
		const Node *shape = node_at(d, link);
		if (!is_shape(shape->kind))
			return 0;
		Style style;
		style_of(s, link, &style);
		Place place = *here;
		place.style = &style;
		place.matrix = unchanged;
		move_place(&place);
		close_outline(o);
		if (style.flat || !outline_shape(s, shape, &place, o))
			return 0;
		outline_move(o, &place.matrix);
		find_number(s, shape, A_PATH_LENGTH, &given);
	}
	const Attribute *offset = find_attribute(d, n, A_START_OFFSET);
	Style style;
	style_of(s, number, &style);
	Length l = { 0, 0 };
	if (offset) {
		Text t = text_of(d, offset->value);
		if (!read_length(&t, style.all.size, &l) || !at_end(&t))
			l = (Length) { 0, 0 };
	}
	*start = l.value;
	if (l.relative || given >= 0) {
		const double length = outline_length(o, precision, &s->work);
		*start = l.relative ? l.value * length : l.value ? l.value * length / given : 0;
	}
	return 1;
}

/* How exact curves have to be */
static double
precision_of(const Place *here)
PROMISE(needs(object(here, sizeof(Place))) writes())
{
	return 1 / fmax(scale_across(&here->matrix), scale_down(&here->matrix));
}

static int
has_path(Scene *s, uint32_t number, const Place *here)
PROMISE(needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(here, sizeof(Place)) && object(here->style, sizeof(Style))) writes(s->work, s->status, heap))
{
	Outline o;
	double start;
	const int found = open_path(s, number, here, precision_of(here), &o, &start);
	close_outline(&o);
	return found;
}

/* A path that letters stand on */
typedef struct {
	Walk walk;
	Point from, to;             /* the last line of the walk, */
	double start, length;       /* and where it is */
} Rail;

#define RAIL(r) (object(r, sizeof(Rail)) && OUTLINE((r)->walk.outline) && WALKING(&(r)->walk))
#define RAIL_STATE(r) WALK_STATE(&(r)->walk), (r)->from, (r)->to, (r)->start, (r)->length

/* Go on to the line at a distance along a path. Returns whether the path is
 * long enough. */
static int
walk_to(Scene *s, Rail *r, double distance)
PROMISE(needs(object(s, sizeof(Scene)) && RAIL(r)) writes(RAIL_STATE(r), s->work, s->status) gives(WALKING(&r->walk)))
{
	Walk *w = &r->walk;
	if (distance < r->start) {
		/* Letters can go back. */
		w->step = w->point = w->line = w->lines = 0;
		w->start = w->now = (Point) { 0, 0 };
		r->start = r->length = 0;
	}
	while (!(r->length > 0) || distance > r->start + r->length)
	LOOP(writes(RAIL_STATE(r), s->work, s->status) keeps(WALKING(w)) lessens(WALK_LEFT(w)))
	{
		if (!charge(s, PRICE_STEP))
			return 0;
		const Point from = w->now;
		Point to;
		const int kind = walk(w, &to);
		if (kind == WALK_END)
			return 0;
		if (kind == WALK_MOVE)
			continue;
		r->start += r->length;
		r->length = hypot(to.x - from.x, to.y - from.y);
		r->from = from;
		r->to = to;
	}
	return 1;
}

/* The place at a distance along the last line of a walk, and its direction */
static void
place_on_line(const Rail *r, double distance, Point *at, Point *way)
PROMISE(needs(object(r, sizeof(Rail)) && object(at, sizeof(Point)) && object(way, sizeof(Point))) writes(*at, *way))
{
	const Walk *w = &r->walk;
	const double part = (distance - r->start) / r->length;
	*at = (Point) { r->from.x + part * (r->to.x - r->from.x), r->from.y + part * (r->to.y - r->from.y) };
	*way = (Point) { r->to.x - r->from.x, r->to.y - r->from.y };
	if (w->lines) {
		/* Between the ends of the lines of a curve */
		const double t = ((double) w->line - 1 + part) / w->lines;
		const Point curve = { (3 * w->a.x * t + 2 * w->b.x) * t + w->c.x, (3 * w->a.y * t + 2 * w->b.y) * t + w->c.y };
		*at = (Point) { ((w->a.x * t + w->b.x) * t + w->c.x) * t + w->origin.x, ((w->a.y * t + w->b.y) * t + w->c.y) * t + w->origin.y };
		if (hypot(curve.x, curve.y) * 1e3 > hypot(way->x, way->y))
			*way = curve;
	}
	const double length = hypot(way->x, way->y);
	*way = (Point) { way->x / length, way->y / length };
}

/* ---- Letters and their elements ---- */

/* The next character, or -1 at the end */
static int
next_character(Text *t)
PROMISE(needs(TEXT(t)) writes(t->at) gives(MOVES_ON(t) && (returned < 0 || t->at > before(t->at))))
{
	if (t->at >= t->length)
		return -1;
	const int first = (uint8_t) t->data[t->at++];
	if (first < 0x80)
		return first;
	const int more = first >= 0xf0 ? 3 : first >= 0xe0 ? 2 : 1;
	int c = first & 0x3f >> more;
	for (int i = 0; i < more && t->at < t->length; i++)
	LOOP(writes(i, c, t->at) keeps(i >= 0 && i <= more && c >= 0 && c < 1 << (6 + 6 * i) && t->at <= t->length && t->at >= entered(t->at)) lessens(more - i))
		c = c << 6 | ((uint8_t) t->data[t->at++] & 0x3f);
	return c;
}

/* Take the next value of an element from a list. Returns whether there is
 * one. */
static int
take_value(const Document *d, const Place *here, Level *level, int i, double *value)
PROMISE(
	needs(TREE(d) && object(here, sizeof(Place)) && object(level, sizeof(Level)) && i >= 0 && i < LISTS && object(value, sizeof(double)))
	writes(*level, *value)
)
{
	if (!(level->given >> i & 1))
		return 0;
	Text t = text_of(d, level->lists[i]);
	Length v = { 0, 0 };
	if (i == GIVEN_ANGLE) {
		/* The last angle also turns the letters after it. */
		if (read_item(&t, &v.value))
			level->angle = v.value;
		*value = level->angle;
	} else if (read_length(&t, level->size, &v)) {
		*value = length_in(here, v, i == GIVEN_X || i == GIVEN_DX ? ACROSS : DOWN);
		skip_spaces(&t);
		skip(&t, ',');
	} else {
		level->given &= ~(1 << i);
		return 0;
	}
	level->lists[i] = (Range) { (uint32_t) t.at, (uint32_t) (t.length - t.at) };
	return fabs(*value) < 1e30;
}

/* Take the values for the next letter. The innermost element wins. */
static void
take_values(const Document *d, const Place *here, const Words *w, int depth, Letter *l)
PROMISE(
	needs(TREE(d) && object(here, sizeof(Place)) && object(w, sizeof(Words)) && LEVELS(w))
	needs(depth >= 0 && depth < w->most_levels && object(l, sizeof(Letter)))
	writes(whole(w->levels), *l)
	gives(l->run == before(l->run))
)
{
	double given[LISTS] = { l->x, l->y, l->dx, l->dy, l->angle };
	int found = 0;
	for (int k = depth; k >= 0; k--)
	LOOP(writes(k, found, whole(given), whole(w->levels)) keeps(k >= -1 && k <= depth && found >= 0 && found < 1 << LISTS) lessens(k + 1))
	{
		for (int i = 0; i < LISTS; i++)
		LOOP(writes(i, found, whole(given), whole(w->levels)) keeps(i >= 0 && i <= LISTS && found >= 0 && found < 1 << LISTS) lessens(LISTS - i))
		{
			double value;
			if (take_value(d, here, &w->levels[k], i, &value) && !(found >> i & 1)) {
				given[i] = value;
				found |= 1 << i;
			}
		}
	}
	l->x = given[GIVEN_X];
	l->y = given[GIVEN_Y];
	l->dx = given[GIVEN_DX];
	l->dy = given[GIVEN_DY];
	l->angle = given[GIVEN_ANGLE];
	l->flags |= (found & 1 << GIVEN_X ? LETTER_AT_X : 0) | (found & 1 << GIVEN_Y ? LETTER_AT_Y : 0);
}

/* How much lower the baseline is because of the part of the letters that is on
 * it, in units of the font */
static double
baseline_of(const Style *style)
{
	const int own = style->alignment;
	switch (own == BASELINE_AUTO || own == BASELINE_NORMAL ? style->all.baseline : own) {
	case BASELINE_IDEOGRAPHIC:
	case BASELINE_TEXT_AFTER:
	case BASELINE_AFTER:
		return FONT_DESCENT;
	case BASELINE_TEXT_BEFORE:
	case BASELINE_BEFORE:
		return FONT_ASCENT;
	case BASELINE_HANGING:
		return FONT_ASCENT * 0.8;
	case BASELINE_MATHEMATICAL:
		return FONT_ASCENT * 0.5;
	case BASELINE_CENTRAL:
		return (FONT_ASCENT + FONT_DESCENT) * 0.5;
	case BASELINE_MIDDLE:
		return FONT_X_HEIGHT * 0.5;
	}
	return 0;
}

static int
has_paint(const Paint *p, double opacity, uint32_t current)
PROMISE(needs(object(p, sizeof(Paint))) writes())
{
	if (p->kind == PAINT_NONE || opacity == 0)
		return 0;
	if (p->kind == PAINT_CURRENT || p->kind == PAINT_COLOR)
		return (p->kind == PAINT_CURRENT ? current : p->color) >> 24;
	return 1;
}

static void
begin_run(const Place *p, Words *w, int depth)
PROMISE(
	needs(object(p, sizeof(Place)) && object(p->style, sizeof(Style)) && WORDS(w))
	needs(w->runs_count < w->most_runs && depth >= 0 && depth < w->most_levels)
	writes(w->runs_count, w->visible, w->painted, whole(w->runs))
	gives(w->runs_count == before(w->runs_count) + 1)
)
{
	const Level *level = &w->levels[depth];
	const Style *style = p->style;
	const double scale = style->all.size / FONT_UNITS;
	const double low = style->all.vertical ? 0 : baseline_of(style);
	if (style->all.visible) {
		w->visible = 1;
		if (!level->transparent && (style->all.decorated || has_paint(&style->all.fill, style->all.fill_opacity, style->all.color) ||
			(style->all.width.value > 0 && has_paint(&style->all.stroke, style->all.stroke_opacity, style->all.color))))
			w->painted = 1;
	}
	Run run = {
		.node = level->node, .path = level->path, .first = (uint32_t) w->count, .size = style->all.size,
		.letter_spacing = length_in(p, style->all.letter_spacing, ALONG), .word_spacing = length_in(p, style->all.word_spacing, ALONG),
		.shift = (low + level->steps_down * (double) FONT_LOWERED - level->steps_up * (double) FONT_RAISED) * scale - level->raised,
		.kerning = style->all.kerning, .anchor = style->all.anchor, .faded = level->faded, .transparent = level->transparent,
	};
	for (int i = 0; i < LINES; i++)
		run.lines[i] = level->lines[i];
	w->runs[w->runs_count++] = run;
}

/* Add the letters of a node with words. */
static void
add_words(Scene *s, Words *w, int depth, const Place *place, const Node *n)
PROMISE(
	needs(SOURCE(s) && s->depth >= 0 && WORDS(w) && depth >= 0 && depth < w->most_levels && NODE(s->document, n))
	needs(object(place, sizeof(Place)) && object(place->style, sizeof(Style)))
	writes(WRITTEN(w), s->work, s->status)
	gives(COUNTED_WORDS(w))
)
{
	Level *level = &w->levels[depth];
	Text t = text_of(s->document, (Range) { n->first, n->count });
	const uint64_t price = PRICE_LETTER + (uint64_t) s->depth * PRICE_LEVEL;
	for (int c; charge(s, price) && (c = next_character(&t)) >= 0;)
	LOOP(writes(c, t.at, WRITTEN(w), s->work, s->status) keeps(READING(&t) && COUNTED_WORDS(w)) lessens(REST(&t)))
	{
		if (c == '\t' || c == '\n' || c == '\r')
			c = ' ';
		if (c == ' ' && !level->keeps_spaces && w->after_space)
			continue;
		/* The rest of a text goes on with the same run, whatever was between
		 * them, unless there are other letters. */
		const int begun = level->runs && level->runs == w->runs_count;
		if (w->count >= w->most_letters || (!begun && w->runs_count >= w->most_runs)) {
			fail(s, 413);
			return;
		}
		if (!begun)
			begin_run(place, w, depth);
		level->runs = w->runs_count;
		Letter l = { .stretch = 1, .run = (uint32_t) w->runs_count - 1, .glyph = (uint8_t) glyph_of(c) };
		l.width = l.glyph == NO_GLYPH ? space_width(c) : glyph_width(l.glyph);
		if (!(l.width > 0)) {
			/* Another run may depend on the widths of these letters. */
			w->missing = 1;
			return;
		}
		take_values(s->document, place, w, depth, &l);
		if (c == ' ' || c == 0xa0)
			l.flags |= LETTER_SPACE;
		if (w->splits || l.flags & (LETTER_AT_X | LETTER_AT_Y))
			l.flags |= LETTER_STARTS;
		w->splits = 0;
		w->after_space = c == ' ';
		w->spare_space = c == ' ' && !level->keeps_spaces;
		w->letters[w->count++] = l;
		w->runs[w->runs_count - 1].end = (uint32_t) w->count;
	}
}

static void
add_shift(const Document *d, Range value, double size, Level *level)
PROMISE(needs(TREE(d) && object(level, sizeof(Level))) writes(level->steps_down, level->steps_up, level->raised))
{
	if (keyword_is(d, value, "sub")) {
		level->steps_down += level->steps_down < MOST_DEPTH;
	} else if (keyword_is(d, value, "super")) {
		level->steps_up += level->steps_up < MOST_DEPTH;
	} else {
		Text t = text_of(d, value);
		Length l;
		if (read_length(&t, size, &l) && at_end(&t) && fabs(l.value) < 1e30)
			level->raised += l.relative ? l.value * size : l.value;
	}
}

/* Whether a value is a list of numbers */
static int
is_list(const Document *d, Range value)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, value);
	double v;
	int valid = !at_end(&t);
	while (valid && !at_end(&t))
	LOOP(writes(valid, v, t.at) keeps(READING(&t)) lessens(REST(&t) + (valid != 0)))
		valid = read_item(&t, &v);
	return valid;
}

/* The values of one kind which an element has for the letters in it */
static void
find_values(const Document *d, const Node *n, int which, int name, Level *level)
PROMISE(
	needs(TREE(d) && NODE(d, n) && object(level, sizeof(Level)) && which >= 0 && which < LISTS)
	writes(level->lists[which], level->given)
)
{
	const Attribute *a = find_attribute(d, n, name);
	if (!a)
		return;
	Text t = text_of(d, a->value);
	level->lists[which] = a->value;
	if (which == GIVEN_ANGLE ? is_list(d, a->value) : !at_end(&t))
		level->given |= 1 << which;
}

static void
add_letters(Scene *s, Words *w, int depth, const Place *place, const Place *here)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && BUSY(s) && WORDS(w) && depth >= 0 && depth < w->most_levels)
	needs(object(place, sizeof(Place)) && object(place->style, sizeof(Style)))
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	writes(whole(s->busy), s->depth, s->work, s->status, heap, ADDED(w))
	gives(COUNTED_WORDS(w))
	gives(s->depth == before(s->depth))
);

/* The same for an element in it which can have letters. */
static void
add_inner(Scene *s, Words *w, int depth, uint32_t number, int on_path, const Place *place, const Place *here)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && BUSY(s) && WORDS(w) && depth >= 0 && depth < w->most_levels)
	needs(object(place, sizeof(Place)) && object(place->style, sizeof(Style)))
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	writes(whole(s->busy), s->depth, s->work, s->status, heap, ADDED(w))
	gives(COUNTED_WORDS(w))
	gives(s->depth == before(s->depth))
)
{
	const Document *d = s->document;
	Style inside;
	style_inside(s, number, place->style, &inside);
	if (inside.hidden || inside.flat || !applies(s, node_at(d, number)) || depth + 1 >= w->most_levels)
		return;
	Place next = *place;
	next.style = &inside;
	Level inner = w->levels[depth];
	inner.faded |= inside.opacity < 1;
	inner.transparent |= inside.opacity == 0;
	inner.node = number;
	inner.size = inside.all.size;
	inner.given = 0;
	inner.angle = 0;
	inner.runs = 0;
	if (on_path)
		inner.path = number;
	if (inside.shift.length)
		add_shift(d, inside.shift, inside.all.size, &inner);
	w->levels[depth + 1] = inner;
	w->splits |= on_path;
	add_letters(s, w, depth + 1, &next, here);
	w->splits |= on_path;
}

/* Find the letters in an element of a text. */
static void
add_letters(Scene *s, Words *w, int depth, const Place *place, const Place *here)
{
	const Document *d = s->document;
	const Style *style = place->style;
	Level level = w->levels[depth];
	const Node *n = node_at(d, level.node);
	const int own = n->kind;
	if (own != E_TEXT_PATH) {
		find_values(d, n, GIVEN_X, A_X, &level);
		find_values(d, n, GIVEN_Y, A_Y, &level);
		find_values(d, n, GIVEN_DX, A_DX, &level);
		find_values(d, n, GIVEN_DY, A_DY, &level);
	}
	find_values(d, n, GIVEN_ANGLE, A_ROTATE, &level);
	const Attribute *spaces = find_attribute(d, n, A_XML_SPACE);
	if (spaces)
		level.keeps_spaces = range_is(d, spaces->value, "preserve");
	for (int i = 0; i < LINES; i++)
	COUNTS(i, LINES, bytes(level.lines, sizeof(level.lines)))
		if (style->decoration >> i & 1)
			level.lines[i] = level.node;
	w->levels[depth] = level;
	const int first = w->count;
	for (uint32_t i = n->child; i && charge(s, PRICE_NODE); i = next_node(d, i))
	LOOP(writes(i, whole(s->busy), s->depth, s->work, s->status, heap, ADDED(w)) keeps(COUNTED_WORDS(w) && s->depth == entered(s->depth)) lessens(NODES_LEFT(i)))
	{
		const int kind = node_at(d, i)->kind, on_path = kind == E_TEXT_PATH && own == E_TEXT;
		if (kind == E_WORDS) {
			/* Letters without a size are left out. */
			if (style->all.size > 0 && style->all.size < 1e30)
				add_words(s, w, depth, place, node_at(d, i));
		} else if ((kind == E_TSPAN || kind == E_A || (on_path && has_path(s, i, here))) && enter(s, i)) {
			add_inner(s, w, depth, i, on_path, place, here);
			leave(s, i);
		}
	}
	double length;
	if (first < w->count && find_length(s, place, n, A_TEXT_LENGTH, ALONG, &length) && length >= 0) {
		const int stretches = find_word(s, n, A_LENGTH_ADJUST, "spacing spacingAndGlyphs", 0);
		if (w->lengths_count < w->most_lengths)
			w->lengths[w->lengths_count++] = (TextLength) { first, w->count, stretches, length };
		else
			fail(s, 413);
	}
}

/* Make room for the letters in a text. Each one needs at least a byte, and
 * each node with words has at most one run. */
static int
open_words(Scene *s, uint32_t number, Words *w)
PROMISE(
	needs(SOURCE(s) && object(w, sizeof(Words)))
	writes(*w, s->work, s->status, heap)
	gives(returned ? COUNTED_WORDS(w) && object(w->letters, sizeof(Letter) * w->most_letters) && object(w->runs, sizeof(Run) * w->most_runs) &&
		LEVELS(w) && LENGTHS(w) : BLOCK(w->letters) && BLOCK(w->runs) && BLOCK(w->levels) && BLOCK(w->lengths) && !w->count)
	gives(w->spare_space == 0)
)
{
	const Document *d = s->document;
	uint32_t bytes = 0, parts = 0, lengths = find_attribute(d, node_at(d, number), A_TEXT_LENGTH) != NULL;
	/* Everything in an element comes right after it. */
	for (uint32_t i = number + 1; i < d->count && node_at(d, i)->parent >= number && charge(s, PRICE_NODE); i++)
	LOOP(writes(i, bytes, parts, lengths, s->work, s->status) keeps(bytes <= MOST_LETTERS && parts <= MOST_LETTERS && lengths <= MOST_LETTERS) lessens(UINT32_MAX - i))
	{
		const Node *n = node_at(d, i);
		if (n->kind != E_WORDS) {
			lengths += lengths < MOST_LETTERS && find_attribute(d, n, A_TEXT_LENGTH);
			continue;
		}
		bytes = n->count < MOST_LETTERS - bytes ? bytes + n->count : MOST_LETTERS;
		parts += parts < MOST_LETTERS;
	}
	*w = (Words) { .most_letters = (int) bytes, .most_runs = (int) parts, .most_levels = MOST_DEPTH, .splits = 1, .after_space = 1, .object = nowhere };
	w->letters = malloc(sizeof(Letter) * (size_t) (bytes ? bytes : 1));
	w->runs = malloc(sizeof(Run) * (size_t) (parts ? parts : 1));
	w->levels = malloc(sizeof(Level) * MOST_DEPTH);
	w->most_lengths = (int) lengths;
	if (lengths)
		w->lengths = malloc(sizeof(TextLength) * lengths);
	return w->letters && w->runs && w->levels && (!lengths || w->lengths);
}

/* ---- Places ---- */

/* How much wider a letter gets because the distance to the one before it is
 * different for this pair. Both get a half of that. */
static void
add_kerning(const Words *w, Letter *l)
PROMISE(needs(WORDS(w) && w->runs_count >= 1 && w->count >= 2 && within(w->letters + 1, l, w->letters + w->count - 1)) writes(whole(w->letters)))
{
	const int move = pair_move(l[-1].glyph, l->glyph), half = move >> 1;
	if (run_of(w, l - 1)->kerning)
		l[-1].width += half;
	if (run_of(w, l)->kerning) {
		l->width += move - half;
		l->inset = move - half;
	}
}

/* Get from units of the font to lengths, and find out where the next letter
 * is. */
static void
measure_letter(const Run *run, Letter *l, int spaced, int is_last)
PROMISE(
	needs(object(run, sizeof(Run)) && object(l, sizeof(Letter)))
	writes(l->inset, l->width, l->advance, l->glyph)
)
{
	const double scale = run->size / FONT_UNITS;
	l->inset *= scale;
	l->width *= scale;
	l->advance = l->width;
	if (spaced) {
		if (!is_last)
			l->advance += run->letter_spacing;
		if (!(l->advance > 0)) {
			l->width = l->advance = 0;
			l->glyph = NO_GLYPH;
		}
	}
	if (l->flags & LETTER_SPACE)
		l->advance += run->word_spacing;
}

/* A parent sets the gap after a child, but leaves its letters alone. */
static void
fit_letter(Letter *l, int stretches, double factor, double gap)
PROMISE(needs(object(l, sizeof(Letter))) writes(*l))
{
	if (l->flags & LETTER_LAST) {
		l->advance -= l->spare;
		l->spare = 0;
	}
	if (stretches) {
		if (!(l->flags & LETTER_FITTED) && factor >= 0.001 && factor < 1e30) {
			l->stretch = factor;
			l->advance *= factor;
		}
	} else if (!(l->flags & LETTER_FITTED) || l->flags & LETTER_LAST) {
		l->advance += gap;
		l->spare = gap;
	}
	l->flags = (l->flags | LETTER_FITTED) & ~LETTER_LAST;
}

/* A child with its own textLength keeps that width. It counts as one
 * letter when spreading the remaining space over the gaps. */
static void
fit_letters(const Words *w, TextLength fit, int vertical)
PROMISE(needs(WORDS(w)) writes(whole(w->letters)))
{
	Letter *const letters = w->letters;
	/* A trailing space can have been left out. */
	const int from = fit.from, to = fit.to < w->count ? fit.to : w->count;
	if (from < 0 || from >= to)
		return;
	double width = 0, fixed = 0;
	int parts = 0;
	for (int i = from; i < to; i++)
	LOOP(writes(i, width, fixed, parts) keeps(i >= from && i <= to && parts >= 0 && parts <= i) lessens(to - i))
	{
		const Letter *l = &letters[i];
		/* What moves a letter away from the one before is a part of the length. */
		if (i > from && !(l->flags & LETTER_STARTS))
			fixed += vertical ? l->dy : l->dx;
		if (l->flags & LETTER_FITTED) {
			const int last = (l->flags & LETTER_LAST) != 0;
			fixed += l->advance - (last ? l->spare : 0);
			parts += last;
		} else {
			width += l->advance;
			parts++;
		}
	}
	const double factor = width > 0 ? (fit.length - fixed) / width : 1;
	const double more = parts > 1 ? (fit.length - fixed - width) / (parts - 1) : 0;
	for (int i = from; i < to; i++)
	COUNTS(i, to, whole(letters))
	{
		const int follows = i + 1 < w->count && !(letters[i + 1].flags & LETTER_STARTS);
		fit_letter(&letters[i], fit.stretches, factor, follows ? more : 0);
	}
	letters[to - 1].flags |= LETTER_LAST;
}

/* The sizes of the letters from..to - 1, which are next to each other */
static void
measure_letters(const Words *w, int from, int to)
PROMISE(needs(WORDS(w) && PLACED(w, from, to)) writes(whole(w->letters)))
{
	Letter *const letters = w->letters;
	int spaced = run_of(w, &letters[from])->letter_spacing != 0;
	for (int i = from + 1; i < to; i++)
	COUNTS(i, to, spaced, whole(letters))
	{
		spaced |= run_of(w, &letters[i])->letter_spacing != 0;
		add_kerning(w, &letters[i]);
	}
	for (int i = from; i < to; i++)
	COUNTS(i, to, whole(letters))
		measure_letter(run_of(w, &letters[i]), &letters[i], spaced, i + 1 == to);
}

static Transform
shifted(double x, double y)
PROMISE(needs(1) writes())
{
	return (Transform) { 1, 0, 0, 1, x, y };
}

static Transform
turned(double degrees)
PROMISE(needs(1) writes())
{
	const double angle = degrees * M_PI / 180, c = cos(angle), s = sin(angle);
	return (Transform) { c, s, -s, c, 0, 0 };
}

static Transform
then(Transform outer, Transform inner)
PROMISE(needs(1) writes())
{
	return combine(&outer, &inner);
}

/* How much lower letters are that lie on their side in a vertical line */
static double
sideways(const Place *here, const Words *w, const Letter *l)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(WORDS(w) && w->runs_count >= 1 && w->count >= 1 && LETTER(w, l))
	writes()
)
{
	const int lies = here->style->all.vertical && !is_upright(l->glyph);
	return lies ? (FONT_ASCENT + FONT_DESCENT) / 2. * run_of(w, l)->size / FONT_UNITS : 0;
}

/* Where a line of letters begins, so that the first one, the middle or the last
 * one is at 0 */
static double
anchored_start(const Words *w, int from, int to, int vertical)
PROMISE(needs(WORDS(w) && PLACED(w, from, to)) writes())
{
	const Letter *const letters = w->letters, *first = &letters[from];
	double left = INFINITY, right = -INFINITY, done = 0, along = 0;
	for (int i = from; i < to; i++)
	COUNTS(i, to, along, left, right, done)
	{
		const Letter *l = &letters[i];
		along += vertical ? l->dy : l->dx;
		const double start = done + along, end = start + l->advance - l->spare;
		left = fmin(left, fmin(start, end));
		right = fmax(right, fmax(start, end));
		done += l->advance;
	}
	return (vertical ? first->dy : first->dx) - left - (right - left) * run_of(w, first)->anchor / 2;
}

/* Place one letter on a line, at x and that much lower. */
static void
place_flat(const Place *here, const Words *w, int number, const Transform *line, double x, double down, int apart)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && object(line, sizeof(Transform)))
	needs(WORDS(w) && w->runs_count >= 1 && number >= 0 && number < w->count)
	writes(whole(w->letters))
)
{
	Letter l = w->letters[number];
	const double shift = run_of(w, &w->letters[number])->shift, side = sideways(here, w, &w->letters[number]);
	l.place = then(*line, (Transform) { l.stretch, 0, 0, 1, x, shift + down + side });
	if (l.angle)
		l.place = then(l.place, turned(l.angle));
	if (l.angle || apart)
		l.flags |= LETTER_APART;
	w->letters[number] = l;
}

/* Place letters on a straight line from *at, and set *at to its end. */
static void
place_in_line(const Place *here, Words *w, int from, int to, Point *at)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && WORDS(w) && PLACED(w, from, to) && object(at, sizeof(Point)))
	writes(whole(w->letters), *at)
)
{
	const Letter *const letters = w->letters;
	const int vertical = here->style->all.vertical;
	const Letter l = letters[from];
	if (l.flags & LETTER_AT_X)
		at->x = l.x;
	if (l.flags & LETTER_AT_Y)
		at->y = l.y;
	/* A vertical line is a horizontal one that is turned. */
	Transform line = shifted(at->x, at->y);
	if (vertical)
		line = (Transform) { 0, 1, -1, 0, at->x, at->y };
	double x = anchored_start(w, from, to, vertical), along = 0, down = 0;
	for (int i = from; i < to; i++)
	COUNTS(i, to, along, down, x, whole(letters))
	{
		const double more = vertical ? letters[i].dy : letters[i].dx, lower = vertical ? -letters[i].dx : letters[i].dy;
		along += more;
		down += lower;
		place_flat(here, w, i, &line, x + along, down, i > from && (more || lower));
		x += letters[i].advance;
	}
	*at = apply(&line, (Point) { x + along, down });
}

/* Place one letter on a path. Its left edge is at the distance x there, and it
 * is that much lower. Then *at is where the next one could be. */
static void
place_on_rail(Scene *s, const Place *here, const Words *w, int number, Rail *rail, double x, double down, Point *at)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(WORDS(w) && w->runs_count >= 1 && number >= 0 && number < w->count && RAIL(rail) && object(at, sizeof(Point)))
	writes(whole(w->letters), RAIL_STATE(rail), *at, s->work, s->status)
	gives(WALKING(&rail->walk))
)
{
	Letter l = w->letters[number];
	l.flags |= LETTER_APART;
	const double half = l.width * l.stretch / 2, distance = x + half;
	if (distance >= 0 && distance < 1e30 && walk_to(s, rail, distance)) {
		const double shift = run_of(w, &w->letters[number])->shift, side = sideways(here, w, &w->letters[number]);
		Point middle, way;
		place_on_line(rail, distance, &middle, &way);
		l.place = then((Transform) { way.x, way.y, -way.y, way.x, middle.x, middle.y }, shifted(-half, down + shift));
		if (l.angle)
			l.place = then(l.place, turned(l.angle));
		l.place = then(l.place, (Transform) { l.stretch, 0, 0, 1, 0, side });
		*at = (Point) { middle.x + l.advance, middle.y };
	} else {
		l.flags |= LETTER_AWAY;
	}
	w->letters[number] = l;
}

static void
place_on_path(Scene *s, const Place *here, Words *w, int from, int to, Point *at)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && WORDS(w) && PLACED(w, from, to) && object(at, sizeof(Point)))
	writes(whole(w->letters), *at, s->work, s->status, heap)
)
{
	Letter *const letters = w->letters;
	const Letter *first = &letters[from];
	Outline o;
	double x;
	open_path(s, run_of(w, first)->path, here, precision_of(here), &o, &x);
	Rail rail = { .walk = { .outline = &o, .precision = precision_of(here) } };
	/* The place that the author gives is one along the path. */
	const int vertical = here->style->all.vertical, given = vertical ? LETTER_AT_Y : LETTER_AT_X;
	double down = 0, width = 0;
	if (first->flags & given)
		x += vertical ? first->y : first->x;
	for (int i = from; i < to; i++)
	COUNTS(i, to, width)
		width += letters[i].advance;
	x -= width * run_of(w, first)->anchor / 2;
	for (int i = from; i < to; i++)
	LOOP(writes(i, x, down, *at, whole(letters), RAIL_STATE(&rail), s->work, s->status) keeps(i >= from && i <= to && WALKING(&rail.walk)) lessens(to - i))
	{
		x += letters[i].dx;
		down += letters[i].dy;
		place_on_rail(s, here, w, i, &rail, x, down, at);
		x += letters[i].advance;
	}
	if (o.failed)
		fail(s, 413);
	close_outline(&o);
}

/* The place of a letter itself. In a vertical line, some of them stand. */
static Transform
place_of(const Place *here, const Words *w, const Letter *l)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(WORDS(w) && w->runs_count >= 1 && w->count >= 1 && LETTER(w, l))
	writes()
)
{
	if (!here->style->all.vertical || !is_upright(l->glyph))
		return l->place;
	const double middle = (FONT_ASCENT + FONT_DESCENT) / 2. * run_of(w, l)->size / FONT_UNITS;
	const Transform standing = { 0, -1, 1, 0, l->width / 2 + middle, l->width / 2 };
	return then(l->place, standing);
}

/* Add a rectangle from 0 to a width. */
static void
add_rail(Outline *o, const Transform *m, double width, double top, double bottom)
PROMISE(needs(OUTLINE(o) && object(m, sizeof(Transform))) writes(OUTLINE_STATE(o)) gives(FILLED(o)))
{
	const Point a = apply(m, (Point) { 0, top }), b = apply(m, (Point) { width, top });
	const Point c = apply(m, (Point) { width, bottom }), d = apply(m, (Point) { 0, bottom });
	outline_step(o, PATH_MOVE, &a);
	outline_step(o, PATH_LINE, &b);
	outline_step(o, PATH_LINE, &c);
	outline_step(o, PATH_LINE, &d);
	outline_step(o, PATH_CLOSE, NULL);
}

/* The end of the letters in a run */
static uint32_t
end_of(const Words *w, const Run *run)
{
	return run->end < (uint32_t) w->count ? run->end : (uint32_t) w->count;
}

/* Make the outline of a line along a run. */
static void
outline_line(const Place *here, const Words *w, const Run *run, int which, Outline *o)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && WORDS(w) && w->runs_count >= 1 && within(w->runs, run, w->runs + w->runs_count - 1) && which >= 0 && which < LINES && NEW_OUTLINE(o))
	writes(*o, heap)
	gives(OUTLINE_MEMORY(o))
)
{
	const double scale = run->size / FONT_UNITS, half = FONT_THICKNESS * scale / 2;
	const double height = (FONT_ASCENT - FONT_DESCENT) * scale;
	const double flat[LINES] = { -FONT_UNDERLINE * scale, -FONT_ASCENT * scale, -FONT_STRIKE * scale };
	const double upright[LINES] = { height / 2, -height / 2, 0 };
	const double y = here->style->all.vertical ? upright[which] : flat[which];
	const uint32_t end = end_of(w, run), first = run->first < end ? run->first : end;
	int parts = 1;
	for (uint32_t i = first; i < end; i++)
	LOOP(writes(i, parts) keeps(i >= first && i <= end && parts >= 1 && parts <= MOST_LETTERS + 1 && (uint32_t) parts <= 1 + i - first) lessens(end - i))
		parts += (w->letters[i].flags & (LETTER_APART | LETTER_STARTS)) != 0;
	open_outline(o, 5 * parts);
	for (uint32_t i = first, to; i < end; i = to)
	LOOP(writes(i, to, OUTLINE_STATE(o)) keeps(i >= first && i <= end && FILLED(o)) lessens(end - i))
	{
		const Letter *l = &w->letters[i];
		double width = l->advance;
		for (to = i + 1; to < end && !(w->letters[to].flags & (LETTER_APART | LETTER_STARTS)); to++)
		COUNTS(to, end, width)
			width += w->letters[to].advance;
		if (l->flags & LETTER_AWAY || !(width > 0))
			continue;
		add_rail(o, &l->place, width / l->stretch, y - half, y + half);
	}
}

/* The area of a letter, or nowhere */
static Box
box_of(const Place *here, const Words *w, const Letter *l)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(WORDS(w) && w->runs_count >= 1 && w->count >= 1 && LETTER(w, l))
	writes()
)
{
	if (l->flags & LETTER_AWAY)
		return nowhere;
	const double scale = run_of(w, l)->size / FONT_UNITS;
	const double advance = l->advance > 0 ? l->advance / l->stretch : 1;
	const Box area = { 0, -FONT_ASCENT * scale, advance, -FONT_DESCENT * scale };
	const Box standing = { 0, -l->width / 2, advance, l->width / 2 };
	const Transform m = place_of(here, w, l);
	return move_box(&m, here->style->all.vertical && is_upright(l->glyph) ? &standing : &area);
}

/* Add the area of a line along a run. */
static void
add_rail_box(Scene *s, const Place *here, Words *w, int number, int which)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && WORDS(w) && number >= 0 && number < w->runs_count && which >= 0 && which < LINES)
	writes(w->object, s->status, heap)
)
{
	const Run *run = &w->runs[number];
	if (!run->lines[which])
		return;
	Outline o = { 0 };
	outline_line(here, w, run, which, &o);
	const Box box = outline_bounds(&o, &unchanged);
	add_box(&w->object, &box);
	if (o.failed)
		fail(s, 413);
	close_outline(&o);
}

/* Up to the next letter with a place of its own */
static int
end_of_chunk(const Words *w, int from)
PROMISE(needs(WORDS(w) && from >= 0 && from < w->count) writes() gives(returned > from && returned <= w->count))
{
	int to = from + 1;
	while (to < w->count && !(w->letters[to].flags & LETTER_STARTS))
	COUNTS(to, w->count)
		to++;
	return to;
}

/* Find the places of all letters, and the box around them. */
static void
place_letters(Scene *s, const Place *here, Words *w)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && WORDS(w) && w->runs_count >= 1)
	writes(whole(w->letters), w->object, s->work, s->status, heap)
)
{
	Point at = { 0, 0 };
	for (int from = 0, to; from < w->count; from = to)
	LOOP(writes(from, to, whole(w->letters)) keeps(from >= 0 && from <= w->count) lessens(w->count - from))
	{
		to = end_of_chunk(w, from);
		measure_letters(w, from, to);
	}
	for (int i = 0; i < w->lengths_count; i++)
	COUNTS(i, w->lengths_count, whole(w->letters))
		fit_letters(w, w->lengths[i], here->style->all.vertical);
	for (int from = 0, to; from < w->count; from = to)
	LOOP(writes(from, to, at, whole(w->letters), s->work, s->status, heap) keeps(from >= 0 && from <= w->count) lessens(w->count - from))
	{
		to = end_of_chunk(w, from);
		const int on_path = run_of(w, &w->letters[from])->path != 0;
		if (on_path)
			place_on_path(s, here, w, from, to, &at);
		else
			place_in_line(here, w, from, to, &at);
	}
	w->object = nowhere;
	for (int i = 0; i < w->count; i++)
	COUNTS(i, w->count, w->object)
	{
		const Box box = box_of(here, w, &w->letters[i]);
		add_box(&w->object, &box);
	}
	for (int i = 0; i < w->runs_count; i++)
	COUNTS(i, w->runs_count, w->object, s->status, heap)
	{
		add_rail_box(s, here, w, i, LINE_UNDER);
		add_rail_box(s, here, w, i, LINE_OVER);
		add_rail_box(s, here, w, i, LINE_THROUGH_IT);
	}
}

/* ---- Drawing ---- */

/* The style of an element of a text */
static void
letter_style(Scene *s, uint32_t text, const Place *here, uint32_t node, Style *style)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && object(style, sizeof(Style)))
	writes(*style, s->work, s->status)
)
{
	style_in(s, text, here->style, node, style);
	/* text-rendering is only for the text as a whole. */
	style->all.crisp = here->style->all.crisp_text;
	style->all.fill_even_odd = style->all.clip_even_odd = 0;
}

/* Draw an outline of a run, or add the area that it can cover. */
static void
draw_part(Scene *s, Target *t, const Outline *o, const Place *place, const Box *object)
PROMISE(
	needs(SCENE(s) && OUTLINE(o) && PLACE(place) && object(object, sizeof(Box)))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	if (o->failed)
		fail(s, 413);
	else if (o->count)
		draw_outline(s, t, o, place, object, NULL);
}

static void
draw_line(Scene *s, Target *t, uint32_t text, const Place *here, const Words *w, const Run *run, int which, int visible)
PROMISE(
	needs(SCENE(s) && PLACE(here) && WORDS(w) && w->runs_count >= 1 && within(w->runs, run, w->runs + w->runs_count - 1) && which >= 0 && which < LINES)
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	if (!run->lines[which])
		return;
	Style style;
	letter_style(s, text, here, run->lines[which], &style);
	style.all.visible = (uint8_t) visible;
	Place place = *here;
	place.style = &style;
	Outline o = { 0 };
	outline_line(here, w, run, which, &o);
	draw_part(s, t, &o, &place, &w->object);
	close_outline(&o);
}

/* All letters are one shape, so that there is no difference where they overlap.
 * Only very long texts are drawn in parts, after so many points. */
enum { MANY_POINTS = 1 << 16 };

/* Make room for the letters of a run, as many as are drawn at once. */
static void
open_letters(const Words *w, const Run *run, Outline *o)
PROMISE(needs(WORDS(w) && w->runs_count >= 1 && within(w->runs, run, w->runs + w->runs_count - 1) && NEW_OUTLINE(o)) writes(*o, heap) gives(OUTLINE_MEMORY(o)))
{
	int all = 1, largest = 0;
	const uint32_t end = end_of(w, run);
	for (uint32_t i = run->first; i < end; i++)
	LOOP(writes(i, all, largest) keeps(all >= 1 && all <= MANY_POINTS && largest >= 0 && largest <= 2 * UINT16_MAX) lessens(UINT32_MAX - i))
	{
		const int steps = steps_of(w->letters[i].glyph);
		largest = steps > largest ? steps : largest;
		all = all + steps < MANY_POINTS ? all + steps : MANY_POINTS;
	}
	open_outline(o, all + largest);
}

/* Add a letter to an outline, or the area that it can cover to a box. `here` is
 * for the text as a whole, and `matrix` for the element of the letter. */
static void
add_letter(const Target *t, const Place *here, const Transform *matrix, const Words *w, const Run *run, uint32_t number, const Box *glyph, Outline *o, Box *drawn)
PROMISE(
	needs(object(t, sizeof(Target)) && (t->canvas == NULL || object(t->canvas, sizeof(Canvas))) && object(glyph, sizeof(Box)))
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)) && object(matrix, sizeof(Transform)))
	needs(WORDS(w) && w->runs_count >= 1 && w->count >= 1)
	needs(number < (uint32_t) w->count && within(w->runs, run, w->runs + w->runs_count - 1))
	needs(OUTLINE(o) && object(drawn, sizeof(Box)))
	writes(*drawn, OUTLINE_STATE(o))
	gives(FILLED(o))
)
{
	const Letter *l = &w->letters[number];
	if (l->flags & LETTER_AWAY || !glyph_width(l->glyph))
		return;
	const Transform m = then(place_of(here, w, l), shifted(l->inset, 0)), all = then(*matrix, m);
	const Box box = move_box(&all, glyph);
	const double scale = run->size / FONT_UNITS;
	if (!t->canvas) {
		add_box(drawn, &box);
	} else if (!no_area(common_area(area_of(&box), t->canvas->open))) {
		const Transform units = then(m, (Transform) { scale, 0, 0, -scale, 0, 0 });
		add_glyph(o, l->glyph, &units);
	}
}

/* Draw the letters of a run, but not the lines along them. */
static void
draw_letters(Scene *s, Target *t, const Place *here, const Place *place, const Words *w, const Run *run)
PROMISE(
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(SCENE(s) && PLACE(place) && WORDS(w) && w->runs_count >= 1 && within(w->runs, run, w->runs + w->runs_count - 1))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	const double reach = !t->clip && place->style->all.stroke.kind != PAINT_NONE ? find_reach(s, place) : 0, scale = run->size / FONT_UNITS;
	const Box glyph = {
		FONT_LEFT * scale - reach, -FONT_TOP * scale - reach, FONT_RIGHT * scale + reach, -FONT_BOTTOM * scale + reach,
	};
	Outline o = { 0 };
	open_letters(w, run, &o);
	const uint32_t end = end_of(w, run);
	Box drawn = t->drawn;
	for (uint32_t i = run->first; i < end && !s->status; i++)
	LOOP(
		writes(i, drawn, o.count, o.used, o.failed, DRAWS(s, t); o.most: whole(o.steps); o.most: whole(o.points))
		keeps(FILLED(&o) && s->depth == entered(s->depth))
		lessens(UINT32_MAX - i)
	)
	{
		add_letter(t, here, &place->matrix, w, run, i, &glyph, &o, &drawn);
		if (o.used > MANY_POINTS) {
			draw_part(s, t, &o, place, &w->object);
			o.count = o.used = 0;
		}
	}
	if (!t->canvas)
		t->drawn = drawn;
	draw_part(s, t, &o, place, &w->object);
	close_outline(&o);
}

static void
draw_run(Scene *s, Target *t, uint32_t text, const Place *here, const Words *w, const Run *run)
PROMISE(
	needs(SCENE(s) && PLACE(here) && WORDS(w) && w->runs_count >= 1 && within(w->runs, run, w->runs + w->runs_count - 1))
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	Style style;
	letter_style(s, text, here, run->node, &style);
	Place place = *here;
	place.style = &style;
	draw_line(s, t, text, here, w, run, LINE_OVER, style.all.visible);
	draw_line(s, t, text, here, w, run, LINE_UNDER, style.all.visible);
	draw_letters(s, t, here, &place, w, run);
	draw_line(s, t, text, here, w, run, LINE_THROUGH_IT, style.all.visible);
}

/* Runs are in document order. The ones in a partially transparent span
 * must be drawn together before applying its opacity. */
static void
draw_runs(Scene *s, Target *t, uint32_t text, const Place *here, const Words *w, uint32_t parent, int from, int to)
PROMISE(
	needs(SCENE(s) && PLACE(here) && WORDS(w) && from >= 0 && from < to && to <= w->runs_count)
	needs_target(s, t)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
);

static APART void
draw_span(Scene *s, Target *t, uint32_t text, const Place *here, const Words *w, uint32_t node, int from, int to)
PROMISE(
	needs(SCENE(s) && PLACE(here) && WORDS(w) && from >= 0 && from < to && to <= w->runs_count)
	needs_target(s, t)
	needs(t->canvas != NULL)
	writes(DRAWS(s, t))
	gives(s->depth == before(s->depth))
)
{
	Style style;
	letter_style(s, text, here, node, &style);
	if (style.opacity >= 1) {
		draw_runs(s, t, text, here, w, node, from, to);
		return;
	}
	Target size = { .object = nowhere, .drawn = nowhere };
	draw_runs(s, &size, text, here, w, node, from, to);
	const Area area = common_area(area_of(&size.drawn), t->canvas->open);
	if (no_area(area) || s->status)
		return;
	Canvas layer = { 0 };
	if (open_layer(s, &layer, area)) {
		Target inner = { .canvas = &layer };
		draw_runs(s, &inner, text, here, w, node, from, to);
		if (!s->status)
			add_canvas(t->canvas, &layer, (uint32_t) limited(style.opacity * 255 + 0.5, 255), BLEND_NORMAL);
	}
	close_canvas(&layer);
}

/* Find the immediate child of parent and the end of its runs. */
typedef struct {
	uint32_t node;
	int end;
} Span;

static Span
span_of(const Document *d, const Run *runs, uint32_t parent, int from, int to)
PROMISE(
	needs(TREE(d) && from >= 0 && from < to && to <= MOST_LETTERS && object(runs, sizeof(Run) * to))
	writes()
	gives(returned.end > from && returned.end <= to)
)
{
	uint32_t child = runs[from].node, above;
	while ((above = outer_node(d, child)) > parent)
	LOOP(writes(child, above) keeps(1) lessens(child))
		child = above;
	const uint32_t after = next_node(d, child);
	int end = from + 1;
	for (; end < to; end++)
	LOOP(writes(end) keeps(end > from && end <= to) lessens(to - end))
	{
		const uint32_t next = runs[end].node;
		if (next < child || (after && next >= after))
			break;
	}
	return (Span) { child, end };
}

static void
draw_runs(Scene *s, Target *t, uint32_t text, const Place *here, const Words *w, uint32_t parent, int from, int to)
{
	for (int i = from, end; i < to && !s->status; i = end)
	LOOP(writes(i, end, DRAWS(s, t)) keeps(i >= from && i <= to && s->depth == entered(s->depth)) lessens(to - i))
	{
		end = i + 1;
		const Run *run = &w->runs[i];
		/* A clip uses the geometry alone. Even transparent letters
		 * contribute to the position of the following text. */
		if (!t->canvas || t->clip || !run->faded || run->node == parent) {
			draw_run(s, t, text, here, w, run);
			continue;
		}
		if (run->transparent)
			continue;
		const Span span = span_of(s->document, w->runs, parent, i, to);
		end = span.end;
		if (enter(s, span.node)) {
			draw_span(s, t, text, here, w, span.node, i, end);
			leave(s, span.node);
		}
	}
}

/* Read all letters of a text. */
static APART void
read_letters(Scene *s, uint32_t number, const Place *here, Words *w)
PROMISE(
	needs(SOURCE(s) && TABLE(s->document) && SHEET(s->sheet) && BUSY(s) && object(w, sizeof(Words)))
	needs(object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	writes(*w, whole(s->busy), s->depth, s->work, s->status, heap)
	gives(s->depth == before(s->depth) && (s->status || COUNTED_WORDS(w)))
	gives(s->status ? BLOCK(w->letters) && BLOCK(w->runs) :
		object(w->letters, sizeof(Letter) * w->most_letters) && object(w->runs, sizeof(Run) * w->most_runs))
	gives(s->status ? BLOCK(w->levels) && BLOCK(w->lengths) : LEVELS(w) && LENGTHS(w))
)
{
	if (!open_words(s, number, w)) {
		fail(s, 413);
		return;
	}
	const Document *d = s->document;
	Level level = { .node = number, .size = here->style->all.size };
	/* The spaces and lines of the elements around it */
	for (uint32_t i = outer_node(d, number); i; i = outer_node(d, i))
	LOOP(writes(i, level.keeps_spaces) keeps(1) lessens(i))
	{
		const Attribute *spaces = find_attribute(d, node_at(d, i), A_XML_SPACE);
		if (spaces) {
			level.keeps_spaces = range_is(d, spaces->value, "preserve");
			break;
		}
	}
	for (int i = 0; i < LINES; i++)
	COUNTS(i, LINES, bytes(level.lines, sizeof(level.lines)))
		if (here->style->all.decorated >> i & 1)
			level.lines[i] = number;
	w->levels[0] = level;
	/* A proof needs different places for the element and for the whole text. */
	const Style style = *here->style;
	Place place = *here;
	place.style = &style;
	add_letters(s, w, 0, &place, here);
	/* Each run ends before the last letter then. */
	if (w->spare_space && w->count)
		w->count--;
}

void
draw_text(Scene *s, Target *t, uint32_t number, const Place *here)
{
	Words w;
	read_letters(s, number, here, &w);
	if (!s->status && w.missing) {
		/* Measuring needs even hidden letters. A clip ignores their paint. */
		if (!t->canvas || (t->clip ? w.visible : w.painted))
			fail(s, 415);
		w.runs_count = 0;
	}
	if (!s->status && w.runs_count)
		place_letters(s, here, &w);
	if (!s->status && w.runs_count && !is_empty(&w.object)) {
		const Box object = t->object;
		draw_runs(s, t, number, here, &w, number, 0, w.runs_count);
		if (!t->canvas) {
			/* This box comes from the font, and not from the outlines. */
			const Box box = move_box(&here->matrix, &w.object);
			t->object = object;
			add_box(&t->object, &box);
		}
	}
	free(w.letters);
	free(w.runs);
	free(w.levels);
	free(w.lengths);
}

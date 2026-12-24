/* Put the letters of a text in their places, and draw them. There is one font
 * for all texts. It is a table that font.py makes. */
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
	int first, count;
	double size;                /* of the font */
	double letter_spacing, word_spacing;
	double shift;               /* how much lower its baseline is */
	double length;              /* that the author wants, or -1 */
	uint8_t stretches, kerning, anchor;
} Run;

typedef struct {
	Scene *scene;
	uint32_t node;              /* the text element */
	const Place *here;
	Letter *letters;
	Run *runs;
	int count, runs_count, most_letters, most_runs;
	int splits;                 /* The next letter doesn't continue this one. */
	int after_space;            /* so another space makes no difference */
	int spare_space;            /* The last letter is one that isn't needed at the end. */
	Box object;
} Words;

/* ---- The font ---- */

static int
glyph_of(int character)
{
	int low = 0, high = FONT_GLYPHS;
	while (low < high) {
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
{
	if (left >= FONT_GLYPHS || right >= FONT_GLYPHS)
		return 0;
	for (int i = font_edges[left]; i < font_edges[left + 1] && i < FONT_PAIRS; i++)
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
{
	if (glyph >= FONT_GLYPHS)
		return;
	Point start = { 0, 0 }, bend = { 0, 0 };
	int open = 0, bent = 0;
	for (int i = font_starts[glyph]; i < font_starts[glyph + 1] && i < FONT_POINTS; i++) {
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

/* A path that letters stand on */
typedef struct {
	Outline outline;
	double offset;              /* where they start */
	Walk walk;
	Point from, to;             /* the last line of the walk, */
	double start, length;       /* and where it is */
} Rail;

/* Returns whether there is a path for a textPath element. */
static int
open_rail(const Scene *s, uint32_t number, const Place *here, Rail *r)
{
	const Document *d = s->document;
	const Node *n = node_at(d, number);
	double given = -1;
	*r = (Rail) { .walk.precision = 1 / fmax(scale_across(&here->matrix), scale_down(&here->matrix)) };
	const Attribute *a = find_attribute(d, n, A_PATH);
	if (a)
		outline_path(&r->outline, text_of(d, a->value));
	if (r->outline.count < 2 && !r->outline.failed) {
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
		close_outline(&r->outline);
		if (style.flat || !outline_shape(s, shape, &place, &r->outline))
			return 0;
		outline_move(&r->outline, &place.matrix);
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
	r->offset = l.value;
	if (l.relative || given >= 0) {
		const double length = outline_length(&r->outline, r->walk.precision);
		r->offset = l.relative ? l.value * length : l.value ? l.value * length / given : 0;
	}
	return 1;
}

static int
has_rail(const Scene *s, uint32_t number, const Place *here)
{
	Rail r;
	const int found = open_rail(s, number, here, &r);
	close_outline(&r.outline);
	return found;
}

/* The place at a distance along a path, and its direction. Returns whether the
 * path is long enough. */
static int
find_on_rail(Scene *s, Rail *r, double distance, Point *at, Point *way)
{
	if (!(distance >= 0 && distance < 1e30))
		return 0;
	Walk *w = &r->walk;
	if (distance < r->start) {
		/* Letters can go back. This takes as long as a new element. */
		s->work -= r->outline.count;
		if (s->work < 0) {
			s->work = 0;
			fail(s, 413);
			return 0;
		}
		*w = (Walk) { .precision = w->precision };
		r->start = r->length = 0;
	}
	w->outline = &r->outline;
	while (!(r->length > 0) || distance > r->start + r->length) {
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
	const double part = (distance - r->start) / r->length;
	*at = (Point) { r->from.x + part * (r->to.x - r->from.x), r->from.y + part * (r->to.y - r->from.y) };
	*way = (Point) { r->to.x - r->from.x, r->to.y - r->from.y };
	if (w->lines) {
		/* Between the ends of the lines of a curve */
		const double t = (w->line - 1 + part) / w->lines;
		const Point curve = { (3 * w->a.x * t + 2 * w->b.x) * t + w->c.x, (3 * w->a.y * t + 2 * w->b.y) * t + w->c.y };
		*at = (Point) { ((w->a.x * t + w->b.x) * t + w->c.x) * t + w->origin.x, ((w->a.y * t + w->b.y) * t + w->c.y) * t + w->origin.y };
		if (hypot(curve.x, curve.y) * 1e3 > hypot(way->x, way->y))
			*way = curve;
	}
	const double length = hypot(way->x, way->y);
	*way = (Point) { way->x / length, way->y / length };
	return 1;
}

/* ---- Letters and their elements ---- */

enum { GIVEN_X, GIVEN_Y, GIVEN_DX, GIVEN_DY, GIVEN_ANGLE, LISTS };

/* An element of a text, and what it means for the letters in it */
typedef struct Level {
	struct Level *outer;
	uint32_t node, path;
	const Place *place;
	Text lists[LISTS];          /* the rest of the values for its letters */
	int given;                  /* a bit for each list with a rest */
	double angle;               /* the last one */
	uint32_t lines[LINES];
	double raised;              /* how much higher its baseline is */
	int steps_up, steps_down;   /* the same, but depending on the size of letters */
	int keeps_spaces;
	int runs;                   /* how many there were when its last one began, or 0 */
} Level;

/* The next character, or -1 at the end */
static int
next_character(Text *t)
{
	if (t->at >= t->length)
		return -1;
	const int first = (uint8_t) t->data[t->at++];
	if (first < 0x80)
		return first;
	const int more = first >= 0xf0 ? 3 : first >= 0xe0 ? 2 : 1;
	int c = first & 0x3f >> more;
	for (int i = 0; i < more && t->at < t->length; i++)
		c = c << 6 | ((uint8_t) t->data[t->at++] & 0x3f);
	return c;
}

/* Take the values for the next letter. The innermost element wins. */
static void
take_values(Level *level, Letter *l)
{
	double *const to[LISTS] = { &l->x, &l->y, &l->dx, &l->dy, &l->angle };
	int found = 0;
	for (; level; level = level->outer) {
		const Place *p = level->place;
		for (int i = 0; i < LISTS; i++) {
			if (!(level->given >> i & 1))
				continue;
			Text *t = &level->lists[i];
			Length v = { 0, 0 };
			const int more = i == GIVEN_ANGLE ? read_item(t, &v.value) : read_length(t, p->style->all.size, &v);
			double value;
			if (i == GIVEN_ANGLE) {
				/* The last angle also turns the letters after it. */
				value = level->angle = more ? v.value : level->angle;
			} else if (more) {
				value = length_in(p, v, i == GIVEN_X || i == GIVEN_DX ? ACROSS : DOWN);
				skip_spaces(t);
				skip(t, ',');
			} else {
				level->given &= ~(1 << i);
				continue;
			}
			if (!(found >> i & 1) && fabs(value) < 1e30) {
				*to[i] = value;
				found |= 1 << i;
			}
		}
	}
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

static void *
more_of(void *old, int count, int *most, size_t size)
{
	if (count < *most)
		return old;
	const int more = *most ? 2 * *most : 32;
	void *new = realloc(old, size * (size_t) more);
	if (new)
		*most = more;
	return new;
}

static int
begin_run(Words *w, const Level *level)
{
	Run *runs = more_of(w->runs, w->runs_count, &w->most_runs, sizeof(Run));
	if (!runs)
		return 0;
	w->runs = runs;
	const Scene *s = w->scene;
	const Place *p = level->place;
	const Style *style = p->style;
	const Node *n = node_at(s->document, level->node);
	const double scale = style->all.size / FONT_UNITS;
	const double low = p->style->all.vertical ? 0 : baseline_of(style);
	Run run = {
		.node = level->node, .path = level->path, .first = w->count, .size = style->all.size,
		.letter_spacing = length_in(p, style->all.letter_spacing, ALONG), .word_spacing = length_in(p, style->all.word_spacing, ALONG),
		.shift = (low + level->steps_down * FONT_LOWERED - level->steps_up * FONT_RAISED) * scale - level->raised,
		.length = -1, .kerning = style->all.kerning, .anchor = style->all.anchor,
	};
	for (int i = 0; i < LINES; i++)
		run.lines[i] = level->lines[i];
	find_length(s, p, n, A_TEXT_LENGTH, ALONG, &run.length);
	run.stretches = (uint8_t) find_word(s, n, A_LENGTH_ADJUST, "spacing spacingAndGlyphs", 0);
	w->runs[w->runs_count++] = run;
	return 1;
}

/* Add the letters of a node with words. */
static void
add_words(Words *w, Level *level, const Node *n)
{
	Scene *s = w->scene;
	Text t = text_of(s->document, (Range) { n->first, n->count });
	for (int c; !s->status && (c = next_character(&t)) >= 0;) {
		if (c == '\t' || c == '\n' || c == '\r')
			c = ' ';
		if (c == ' ' && !level->keeps_spaces && w->after_space)
			continue;
		Letter *letters = w->count < MOST_LETTERS ? more_of(w->letters, w->count, &w->most_letters, sizeof(Letter)) : NULL;
		/* The rest of a text goes on with the same run, whatever was between
		 * them, unless there are other letters. */
		const int begun = level->runs && level->runs == w->runs_count;
		if (!letters || (!begun && !begin_run(w, level))) {
			w->letters = letters ? letters : w->letters;
			fail(s, 413);
			return;
		}
		w->letters = letters;
		level->runs = w->runs_count;
		Letter l = { .stretch = 1, .run = (uint32_t) w->runs_count - 1, .glyph = (uint8_t) glyph_of(c) };
		l.width = l.glyph == NO_GLYPH ? space_width(c) : glyph_width(l.glyph);
		if (!(l.width > 0)) {
			/* A picture with other letters would be wrong. */
			fail(s, 415);
			return;
		}
		take_values(level, &l);
		if (c == ' ' || c == 0xa0)
			l.flags |= LETTER_SPACE;
		if (w->splits || l.flags & (LETTER_AT_X | LETTER_AT_Y))
			l.flags |= LETTER_STARTS;
		w->splits = 0;
		w->after_space = c == ' ';
		w->spare_space = c == ' ' && !level->keeps_spaces;
		w->letters[w->count++] = l;
		w->runs[w->runs_count - 1].count++;
	}
}

static void
add_shift(const Document *d, Range value, double size, Level *level)
{
	if (range_is(d, value, "sub")) {
		level->steps_down++;
	} else if (range_is(d, value, "super")) {
		level->steps_up++;
	} else {
		Text t = text_of(d, value);
		Length l;
		if (read_length(&t, size, &l) && at_end(&t) && fabs(l.value) < 1e30)
			level->raised += l.relative ? l.value * size : l.value;
	}
}

/* Find the letters in an element of a text. */
static void
add_letters(Words *w, Level *level)
{
	Scene *s = w->scene;
	const Document *d = s->document;
	const Node *n = node_at(d, level->node);
	static const int names[LISTS] = { A_X, A_Y, A_DX, A_DY, A_ROTATE };
	for (int i = n->kind == E_TEXT_PATH ? GIVEN_ANGLE : 0; i < LISTS; i++) {
		const Attribute *a = find_attribute(d, n, names[i]);
		if (!a)
			continue;
		Text t = level->lists[i] = text_of(d, a->value);
		double v;
		int valid = !at_end(&t);
		while (i == GIVEN_ANGLE && valid && !at_end(&t))
			valid = read_item(&t, &v);
		level->given |= valid << i;
	}
	const Attribute *spaces = find_attribute(d, n, A_XML_SPACE);
	if (spaces)
		level->keeps_spaces = range_is(d, spaces->value, "preserve");
	const Style *style = level->place->style;
	for (int i = 0; i < LINES; i++)
		if (style->decoration >> i & 1)
			level->lines[i] = level->node;
	for (uint32_t i = n->child; i && !s->status; i = node_at(d, i)->next) {
		const int kind = node_at(d, i)->kind;
		if (kind == E_WORDS) {
			/* Letters without a size are left out. */
			if (style->all.size > 0 && style->all.size < 1e30)
				add_words(w, level, node_at(d, i));
			continue;
		}
		const int on_path = kind == E_TEXT_PATH && n->kind == E_TEXT;
		if (!(kind == E_TSPAN || kind == E_A || (on_path && has_rail(s, i, w->here))) || !enter(s, i))
			continue;
		Style inside;
		find_style(s->sheet, d, i, style, &inside);
		if (!inside.hidden && !inside.flat && applies(s, node_at(d, i))) {
			Place place = *level->place;
			place.style = &inside;
			Level next = *level;
			next.outer = level;
			next.node = i;
			next.place = &place;
			next.given = 0;
			next.angle = 0;
			next.runs = 0;
			if (on_path)
				next.path = i;
			if (inside.shift.length)
				add_shift(d, inside.shift, inside.all.size, &next);
			w->splits |= on_path;
			add_letters(w, &next);
			w->splits |= on_path;
		}
		leave(s, i);
	}
}

/* ---- Places ---- */

/* The sizes of the letters from..to - 1, which are next to each other */
static void
measure_letters(Words *w, int from, int to, int on_path)
{
	Letter *const letters = w->letters;
	int spaced = 0;
	for (int i = from; i < to; i++) {
		Letter *l = &letters[i];
		const Run *run = &w->runs[l->run];
		spaced |= run->letter_spacing != 0;
		if (i == from)
			continue;
		/* Both letters get a half of the distance between them. */
		const int move = pair_move(l[-1].glyph, l->glyph), half = move >> 1;
		if (w->runs[l[-1].run].kerning)
			l[-1].width += half;
		if (run->kerning) {
			l->width += move - half;
			l->inset = move - half;
		}
	}
	for (int i = from; i < to; i++) {
		Letter *l = &letters[i];
		const Run *run = &w->runs[l->run];
		const double scale = run->size / FONT_UNITS;
		l->inset *= scale;
		l->width *= scale;
		l->advance = l->width;
		if (spaced) {
			if (i + 1 < to)
				l->advance += run->letter_spacing;
			if (!(l->advance > 0)) {
				l->width = l->advance = 0;
				l->glyph = NO_GLYPH;
			}
		}
		if (l->flags & LETTER_SPACE)
			l->advance += run->word_spacing;
	}
	for (int i = from, end; i < to; i = end) {
		const Run *run = &w->runs[letters[i].run];
		double width = 0;
		for (end = i; end < to && letters[end].run == letters[i].run; end++)
			width += letters[end].width;
		if (run->length < 0)
			continue;
		const double factor = run->length / width;
		const double more = end - i > 1 ? (run->length - width) / (end - i - 1) : 0;
		for (int k = i; k < end; k++) {
			Letter *l = &letters[k];
			if (!run->stretches) {
				l->advance = l->width + more;
				l->spare = more;
			} else if (factor >= 0.001 && factor < 1e30) {
				l->stretch = factor;
				if (on_path) {
					l->advance *= factor;
					l->width *= factor;
				}
			}
		}
	}
}

static Transform
shifted(double x, double y)
{
	return (Transform) { 1, 0, 0, 1, x, y };
}

static Transform
turned(double degrees)
{
	const double angle = degrees * M_PI / 180, c = cos(angle), s = sin(angle);
	return (Transform) { c, s, -s, c, 0, 0 };
}

static Transform
then(Transform outer, Transform inner)
{
	return combine(&outer, &inner);
}

/* How much lower letters are that lie on their side in a vertical line */
static double
sideways(const Words *w, const Letter *l)
{
	const int lies = w->here->style->all.vertical && !is_upright(l->glyph);
	return lies ? (FONT_ASCENT + FONT_DESCENT) / 2. * w->runs[l->run].size / FONT_UNITS : 0;
}

/* Place letters on a straight line from *at, and set *at to its end. */
static void
place_in_line(Words *w, int from, int to, Point *at)
{
	Letter *const letters = w->letters;
	const int vertical = w->here->style->all.vertical;
	const Letter *first = &letters[from];
	if (first->flags & LETTER_AT_X)
		at->x = first->x;
	if (first->flags & LETTER_AT_Y)
		at->y = first->y;
	/* A vertical line is a horizontal one that is turned. */
	Transform line = shifted(at->x, at->y);
	if (vertical)
		line = (Transform) { 0, 1, -1, 0, at->x, at->y };
	double left = INFINITY, right = -INFINITY, done = 0, along = 0, down = 0;
	for (int i = from; i < to; i++) {
		const Letter *l = &letters[i];
		along += vertical ? l->dy : l->dx;
		const double start = done + along, end = start + l->advance - l->spare;
		left = fmin(left, fmin(start, end));
		right = fmax(right, fmax(start, end));
		done += l->advance;
	}
	const int anchor = w->runs[first->run].anchor;
	double x = (vertical ? first->dy : first->dx) - left - (right - left) * anchor / 2;
	along = 0;
	for (int i = from; i < to; i++) {
		Letter *l = &letters[i];
		const double more = vertical ? l->dy : l->dx, lower = vertical ? -l->dx : l->dy;
		along += more;
		down += lower;
		const double shift = w->runs[l->run].shift;
		l->place = then(then(then(line, shifted(0, shift)), (Transform) { l->stretch, 0, 0, 1, 0, 0 }),
			shifted(x + along, down + sideways(w, l)));
		if (i > from && (more || lower))
			l->flags |= LETTER_APART;
		if (l->angle) {
			l->place = then(l->place, turned(l->angle));
			l->flags |= LETTER_APART;
		}
		x += l->advance;
	}
	*at = apply(&line, (Point) { x + along, down });
}

static void
place_on_path(Words *w, int from, int to, Point *at)
{
	Letter *const letters = w->letters;
	const Letter *first = &letters[from];
	Rail rail;
	open_rail(w->scene, w->runs[first->run].path, w->here, &rail);
	/* The place that the author gives is one along the path. */
	const int vertical = w->here->style->all.vertical, given = vertical ? LETTER_AT_Y : LETTER_AT_X;
	double x = rail.offset, down = 0, width = 0;
	if (first->flags & given)
		x += vertical ? first->y : first->x;
	for (int i = from; i < to; i++)
		width += letters[i].advance;
	x -= width * w->runs[first->run].anchor / 2;
	for (int i = from; i < to; i++) {
		Letter *l = &letters[i];
		Point middle, way;
		x += l->dx;
		down += l->dy;
		l->flags |= LETTER_APART;
		if (find_on_rail(w->scene, &rail, x + l->width / 2, &middle, &way)) {
			l->place = then((Transform) { way.x, way.y, -way.y, way.x, middle.x, middle.y },
				shifted(-l->width / 2, down + w->runs[l->run].shift));
			if (l->angle)
				l->place = then(l->place, turned(l->angle));
			l->place = then(l->place, (Transform) { l->stretch, 0, 0, 1, 0, sideways(w, l) });
			*at = (Point) { middle.x + l->advance, middle.y };
		} else {
			l->flags |= LETTER_AWAY;
		}
		x += l->advance;
	}
	if (rail.outline.failed)
		fail(w->scene, 413);
	close_outline(&rail.outline);
}

/* The place of a letter itself. In a vertical line, some of them stand. */
static Transform
place_of(const Words *w, const Letter *l)
{
	if (!w->here->style->all.vertical || !is_upright(l->glyph))
		return l->place;
	const double middle = (FONT_ASCENT + FONT_DESCENT) / 2. * w->runs[l->run].size / FONT_UNITS;
	const Transform standing = { 0, -1, 1, 0, l->width / 2 + middle, l->width / 2 };
	return then(l->place, standing);
}

/* Make the outline of a line along a run. */
static void
outline_line(const Words *w, const Run *run, int which, Outline *o)
{
	const double scale = run->size / FONT_UNITS, half = FONT_THICKNESS * scale / 2;
	const double height = (FONT_ASCENT - FONT_DESCENT) * scale;
	const double flat[LINES] = { -FONT_UNDERLINE * scale, -FONT_ASCENT * scale, -FONT_STRIKE * scale };
	const double upright[LINES] = { height / 2, -height / 2, 0 };
	const double y = w->here->style->all.vertical ? upright[which] : flat[which];
	const int end = run->first + run->count;
	int parts = 1;
	for (int i = run->first; i < end; i++)
		parts += (w->letters[i].flags & (LETTER_APART | LETTER_STARTS)) != 0;
	open_outline(o, 5 * parts);
	for (int i = run->first, to; i < end; i = to) {
		const Letter *l = &w->letters[i];
		double width = l->advance;
		for (to = i + 1; to < end && !(w->letters[to].flags & (LETTER_APART | LETTER_STARTS)); to++)
			width += w->letters[to].advance;
		if (l->flags & LETTER_AWAY || !(width > 0))
			continue;
		const Point corners[4] = { { 0, y - half }, { width, y - half }, { width, y + half }, { 0, y + half } };
		for (int k = 0; k < 4; k++) {
			const Point p = apply(&l->place, corners[k]);
			outline_step(o, k ? PATH_LINE : PATH_MOVE, &p);
		}
		outline_step(o, PATH_CLOSE, NULL);
	}
}

/* Find the places of all letters, and the box around them. */
static void
place_letters(Words *w)
{
	Point at = { 0, 0 };
	for (int from = 0, to; from < w->count; from = to) {
		to = from + 1;
		while (to < w->count && !(w->letters[to].flags & LETTER_STARTS))
			to++;
		const int on_path = w->runs[w->letters[from].run].path != 0;
		measure_letters(w, from, to, on_path);
		if (on_path)
			place_on_path(w, from, to, &at);
		else
			place_in_line(w, from, to, &at);
	}
	w->object = nowhere;
	for (int i = 0; i < w->count; i++) {
		const Letter *l = &w->letters[i];
		if (l->flags & LETTER_AWAY)
			continue;
		const double scale = w->runs[l->run].size / FONT_UNITS;
		const Box area = { 0, -FONT_ASCENT * scale, l->advance > 0 ? l->advance : 1, -FONT_DESCENT * scale };
		const Box standing = { 0, -l->width / 2, l->advance > 0 ? l->advance : 1, l->width / 2 };
		const Transform m = place_of(w, l);
		const Box box = move_box(&m, w->here->style->all.vertical && is_upright(l->glyph) ? &standing : &area);
		add_box(&w->object, &box);
	}
	for (int i = 0; i < w->runs_count; i++) {
		for (int k = 0; k < LINES; k++) {
			if (!w->runs[i].lines[k])
				continue;
			Outline o = { 0 };
			outline_line(w, &w->runs[i], k, &o);
			const Box box = outline_bounds(&o, &unchanged);
			add_box(&w->object, &box);
			if (o.failed)
				fail(w->scene, 413);
			close_outline(&o);
		}
	}
}

/* ---- Drawing ---- */

/* The style of an element of a text */
static void
letter_style(const Words *w, uint32_t node, Style *style)
{
	style_in(w->scene, w->node, w->here->style, node, style);
	/* text-rendering is only for the text as a whole. */
	style->all.crisp = w->here->style->all.crisp_text;
	style->all.fill_even_odd = style->all.clip_even_odd = 0;
}

/* Draw an outline of a run, or add the area that it can cover. */
static void
draw_part(const Words *w, Target *t, const Outline *o, const Place *place)
{
	Scene *s = w->scene;
	if (o->failed)
		fail(s, 413);
	else if (o->count)
		draw_outline(s, t, o, place, &w->object, NULL);
}

static void
draw_line(const Words *w, Target *t, const Run *run, int which, int visible)
{
	if (!run->lines[which])
		return;
	Style style;
	letter_style(w, run->lines[which], &style);
	style.all.visible = (uint8_t) visible;
	Place place = *w->here;
	place.style = &style;
	Outline o = { 0 };
	outline_line(w, run, which, &o);
	draw_part(w, t, &o, &place);
	close_outline(&o);
}

/* All letters are one shape, so that there is no difference where they overlap.
 * Only very long texts are drawn in parts, after so many points. */
enum { MANY_POINTS = 1 << 16 };

/* Make room for the letters of a run, as many as are drawn at once. */
static void
open_letters(const Words *w, const Run *run, Outline *o)
{
	int all = 1, largest = 0;
	for (int i = run->first; i < run->first + run->count; i++) {
		const int steps = steps_of(w->letters[i].glyph);
		largest = steps > largest ? steps : largest;
		all = all + steps < MANY_POINTS ? all + steps : MANY_POINTS;
	}
	open_outline(o, all + largest);
}

static void
draw_run(const Words *w, Target *t, const Run *run)
{
	Scene *s = w->scene;
	Style style;
	letter_style(w, run->node, &style);
	Place place = *w->here;
	place.style = &style;
	draw_line(w, t, run, LINE_OVER, style.all.visible);
	draw_line(w, t, run, LINE_UNDER, style.all.visible);
	Stroke line;
	double dashes[MOST_DASHES];
	const int lined = !t->clip && style.all.stroke.kind != PAINT_NONE && find_stroke(s, &place, &line, dashes);
	const double reach = lined ? stroke_reach(&line) : 0, scale = run->size / FONT_UNITS;
	const Box glyph = {
		FONT_LEFT * scale - reach, -FONT_TOP * scale - reach, FONT_RIGHT * scale + reach, -FONT_BOTTOM * scale + reach,
	};
	Outline o = { 0 };
	open_letters(w, run, &o);
	for (int i = run->first; i < run->first + run->count && !s->status; i++) {
		const Letter *l = &w->letters[i];
		if (l->flags & LETTER_AWAY || !glyph_width(l->glyph))
			continue;
		const Transform m = then(place_of(w, l), shifted(l->inset, 0)), all = then(place.matrix, m);
		const Box box = move_box(&all, &glyph);
		if (!t->canvas) {
			add_box(&t->drawn, &box);
			continue;
		}
		if (no_area(common_area(area_of(&box), t->canvas->open)))
			continue;
		const Transform units = then(m, (Transform) { scale, 0, 0, -scale, 0, 0 });
		add_glyph(&o, l->glyph, &units);
		if (o.used > MANY_POINTS) {
			draw_part(w, t, &o, &place);
			o.count = o.used = 0;
		}
	}
	draw_part(w, t, &o, &place);
	close_outline(&o);
	draw_line(w, t, run, LINE_THROUGH_IT, style.all.visible);
}

void
draw_text(Scene *s, Target *t, uint32_t number, const Place *here)
{
	Words w = { .scene = s, .node = number, .here = here, .splits = 1, .after_space = 1, .object = nowhere };
	Level level = { .node = number, .place = here };
	const Document *d = s->document;
	/* The spaces and lines of the elements around it */
	for (uint32_t i = node_at(d, number)->parent; i; i = node_at(d, i)->parent) {
		const Attribute *spaces = find_attribute(d, node_at(d, i), A_XML_SPACE);
		if (spaces) {
			level.keeps_spaces = range_is(d, spaces->value, "preserve");
			break;
		}
	}
	for (int i = 0; i < LINES; i++)
		if (here->style->all.decorated >> i & 1)
			level.lines[i] = number;
	add_letters(&w, &level);
	if (w.spare_space) {
		w.count--;
		w.runs[w.runs_count - 1].count--;
	}
	if (!s->status)
		place_letters(&w);
	if (!s->status && !is_empty(&w.object)) {
		if (t->canvas) {
			for (int i = 0; i < w.runs_count; i++)
				draw_run(&w, t, &w.runs[i]);
		} else {
			const Box object = t->object;
			for (int i = 0; i < w.runs_count; i++)
				draw_run(&w, t, &w.runs[i]);
			/* This box comes from the font, and not from the outlines. */
			const Box box = move_box(&here->matrix, &w.object);
			t->object = object;
			add_box(&t->object, &box);
		}
	}
	free(w.letters);
	free(w.runs);
}

/* Read the XML of SVG files, and write it again. This accepts some files that
 * aren't quite valid. They never get through as they are, because only what
 * is in the tree is written. */
#include "document.h"
#include <stdlib.h>
#include <string.h>

enum { DAMAGED = 422, TOO_LARGE = 413 };

typedef struct {
	char text[28];
	uint8_t length, holds;
} Name;

static const Name elements[KINDS - E_WORDS - 1] = {
#define X(name, text) { text, sizeof(text) - 1, 0 },
	ELEMENTS(X)
#undef X
};
static const Name attributes[A_OTHER] = {
#define X(name, text, holds) { text, sizeof(text) - 1, holds },
	ATTRIBUTES(X)
#undef X
};

static int
find_name(const Name *names, int count, const char *text, size_t length)
{
	int from = 0, to = count;
	while (from < to)
	LOOP(writes(from, to) keeps(from >= 0 && from <= to && to <= count) lessens(to - from))
	{
		const int i = (from + to) / 2;
		const size_t n = names[i].length;
		const int order = memcmp(text, names[i].text, length < n ? length : n);
		if (!order && length == n)
			return i;
		if (order < 0 || (!order && length < n))
			to = i;
		else
			from = i + 1;
	}
	return -1;
}

int
attribute_named(const char *name, size_t length)
{
	return find_name(attributes, A_OTHER, name, length);
}

int
element_named(Text name)
{
	return find_name(elements, KINDS - E_WORDS - 1, name.data + name.at, name.length - name.at) + E_WORDS + 1;
}

int
attribute_holds(int name)
{
	return name >= 0 && name < A_OTHER ? attributes[name].holds : 0;
}

const Attribute *
find_attribute(const Document *d, const Node *node, int name)
{
	if (node->kind <= E_WORDS || node->first > d->given || node->count > d->given - node->first)
		return NULL;
	for (uint32_t i = 0; i < node->count; i++)
	COUNTS(i, node->count)
		if (d->attributes[node->first + i].name == name)
			return &d->attributes[node->first + i];
	return NULL;
}

/* ---- Reading ---- */

enum { MOST_BINDINGS = 128, MOST_ENTITIES = 128, MOST_RAW = 256, MOST_NESTED = 4, MOST_WORK = 1 << 22 };

/* What the prefix of a name stands for */
enum { NOTHING, SVG, XLINK, SOMETHING };

/* An element which isn't closed yet, or the document around everything */
typedef struct {
	Range name;                 /* as written, with its prefix */
	uint32_t node, last;        /* 0 if it is left out, and its last child so far */
	uint8_t outside;            /* how many bindings there are outside of it */
	uint8_t space;              /* for names without a prefix */
	uint8_t kind;
	uint8_t words;              /* whether its texts are kept */
} Open;

typedef struct {
	int status;                 /* the first problem */
	int depth, seen;            /* whether there was a root */
	uint32_t at, end;           /* of the part that is read now */
	uint32_t work;              /* how much text entities have stood for */
	uint32_t file;              /* how much of the text is the file itself */
	int bindings, entities, raw;
	Open open[MOST_OPEN];
	struct {
		Range prefix;
		int space;
	} binding[MOST_BINDINGS];
	/* The attributes of an element as written, or names and texts of entities */
	struct {
		Range name, value;
	} entity[MOST_ENTITIES], given[MOST_RAW];
} State;

/* What a proof has to know about it */
#define STATE(d, s) (object(s, sizeof(State)) && READ(d, s))
#define READ(d, s) ((s)->at <= (s)->end && (s)->end <= (d)->length && (s)->depth >= 0 && (s)->depth < MOST_OPEN && \
	(s)->bindings >= 0 && (s)->bindings <= MOST_BINDINGS && (s)->entities >= 0 && (s)->entities <= MOST_ENTITIES && \
	(s)->raw >= 0 && (s)->raw <= MOST_RAW)

static int
fail(State *s, int status)
{
	if (!s->status)
		s->status = status;
	return 0;
}

static inline int
peek(const Document *d, const State *s)
{
	return s->at < s->end ? (uint8_t) d->text[s->at] : -1;
}

static inline int
take(const Document *d, State *s, int c)
{
	const int found = peek(d, s) == c;
	s->at += found;
	return found;
}

/* Skip these characters if they come next. */
static int
take_word(const Document *d, State *s, const char *word, uint32_t n)
{
	if (s->end - s->at < n || memcmp(d->text + s->at, word, n))
		return 0;
	s->at += n;
	return 1;
}
#define TAKE(d, s, word) take_word(d, s, word, sizeof(word) - 1)

/* Skip everything up to these characters, and them too. */
static int
take_until(const Document *d, State *s, const char *word, uint32_t n)
{
	for (; s->end - s->at >= n; s->at++)
		if (take_word(d, s, word, n))
			return 1;
	return fail(s, DAMAGED);
}
#define TAKE_UNTIL(d, s, word) take_until(d, s, word, sizeof(word) - 1)

static void
take_spaces(const Document *d, State *s)
{
	while (is_space(peek(d, s)))
		s->at++;
}

static Range
take_name(const Document *d, State *s)
{
	const uint32_t at = s->at;
	for (int c = peek(d, s); is_letter(c) || is_digit(c) || c == ':' || c == '-' || c == '_' || c == '.' || c >= 128; c = peek(d, s))
		s->at++;
	return (Range) { at, s->at - at };
}

static void
put(Document *d, State *s, int c)
{
	if (d->length < d->most_text)
		d->text[d->length++] = (char) c;
	else
		fail(s, TOO_LARGE);
}

static void
put_code(Document *d, State *s, uint32_t code)
{
	if (code < 0x80) {
		put(d, s, code);
		return;
	}
	const int more = code < 0x800 ? 1 : code < 0x10000 ? 2 : 3;
	put(d, s, (0xff00 >> (more + 1) & 0xff) | code >> 6 * more);
	for (int i = more - 1; i >= 0; i--)
		put(d, s, 0x80 | (code >> 6 * i & 0x3f));
}

/* The character of a reference like #65 or #x41, or 0 */
static uint32_t
read_code(const Document *d, Range r)
{
	Text t = text_of(d, r);
	if (!skip(&t, '#'))
		return 0;
	const int base = skip(&t, 'x') ? 16 : 10;
	uint32_t code = 0;
	if (t.at == t.length)
		return 0;
	for (; t.at < t.length; t.at++) {
		const int c = next_of(&t), digit = is_digit(c) ? c - '0' : is_letter(c) ? (c | 32) - 'a' + 10 : 99;
		if (digit >= base || code > 0x10ffff)
			return 0;
		code = code * base + digit;
	}
	const int valid = code >= ' ' ? (code < 0xd800 || (code >= 0xe000 && code < 0xfffe) || (code >= 0x10000 && code <= 0x10ffff)) : is_space(code);
	return valid ? code : 0;
}

/* The text of an entity, or NULL */
static const Range *
find_entity(const Document *d, const State *s, Range name)
{
	for (int i = 0; i < s->entities; i++)
		if (same_range(d, s->entity[i].name, name))
			return &s->entity[i].value;
	return NULL;
}

static uint32_t
read_predefined(const Document *d, Range name)
{
	return range_is(d, name, "lt") ? '<' : range_is(d, name, "gt") ? '>' : range_is(d, name, "amp") ? '&' :
		range_is(d, name, "quot") ? '"' : range_is(d, name, "apos") ? '\'' : read_code(d, name);
}

/* How a text is decoded: without references, as a text or as a value */
enum { DATA, WORDS, VALUE };

/* Put a text behind the others, and replace its references. */
static void
expand(Document *d, State *s, Range r, int how, int nested)
{
	const uint32_t end = r.at + r.length;
	s->work += r.length + 1;
	if (s->work > MOST_WORK || nested > MOST_NESTED)
		fail(s, TOO_LARGE);
	for (uint32_t i = r.at; i < end && !s->status;) {
		int c = (uint8_t) d->text[i++];
		if (c == '&' && how != DATA) {
			Range name = { i, 0 };
			while (i < end && d->text[i] != ';')
				i++;
			name.length = i - name.at;
			i += i < end;
			const uint32_t code = read_predefined(d, name);
			const Range *text = code ? NULL : find_entity(d, s, name);
			if (code)
				put_code(d, s, code);
			else if (text)
				expand(d, s, *text, how, nested + 1);
			else
				fail(s, DAMAGED);
			continue;
		}
		if (c == '\r') {
			i += i < end && d->text[i] == '\n';
			c = '\n';
		}
		put(d, s, how == VALUE && is_space(c) ? ' ' : c);
	}
}

static Range
decode(Document *d, State *s, Range r, int how)
{
	/* Nearly all texts stay as they are. */
	const uint32_t end = r.at + r.length;
	uint32_t i = r.at;
	for (; i < end && d->text[i] != '\r' && (d->text[i] != '&' || how == DATA); i++)
		if (how == VALUE && (d->text[i] == '\n' || d->text[i] == '\t'))
			d->text[i] = ' ';
	if (i == end)
		return r;
	const uint32_t at = d->length;
	expand(d, s, r, how, 0);
	return (Range) { at, d->length - at };
}

static Range
trimmed(const Document *d, Range r)
{
	Text t = text_of(d, r);
	skip_spaces(&t);
	while (t.length > t.at && is_space(t.data[t.length - 1]))
		t.length--;
	return (Range) { t.at, t.length - t.at };
}

/* ---- Harmless values ---- */

/* Whether these letters are in front of this place, in upper or lower case */
static int
word_before(const Document *d, uint32_t from, uint32_t at, const char *word, uint32_t n)
{
	if (at - from < n)
		return 0;
	for (uint32_t i = 0; i < n; i++)
		if ((d->text[at - n + i] | 32) != word[i])
			return 0;
	return 1;
}
#define BEFORE(d, from, at, word) word_before(d, from, at, word, sizeof(word) - 1)

/* Style sheets could load files with functions other than url(), and with
 * rules. A backslash could hide a name. */
static int
harmless(const Document *d, uint32_t from, uint32_t end)
{
	for (uint32_t i = from; i < end; i++) {
		const char c = d->text[i];
		if (c == '\\' || (c == '(' && (BEFORE(d, from, i, "image") || BEFORE(d, from, i, "image-set") || BEFORE(d, from, i, "src"))) ||
			BEFORE(d, from, i, "import"))
			return 0;
	}
	return 1;
}

/* Replace each comment by a space, in the same place. Strings have none. */
static Range
drop_comments(Document *d, Range r)
{
	const uint32_t end = r.at + r.length;
	uint32_t from = r.at, to = r.at;
	char quote = 0;
	while (from < end) {
		const char c = d->text[from];
		if (!quote && c == '/' && from + 1 < end && d->text[from + 1] == '*') {
			from += 2;
			while (from + 1 < end && (d->text[from] != '*' || d->text[from + 1] != '/'))
				from++;
			from = from + 1 < end ? from + 2 : end;
			d->text[to++] = ' ';
			continue;
		}
		if (quote && c == '\\' && from + 1 < end)
			d->text[to++] = d->text[from++];
		else if (quote ? c == quote || c == '\n' : c == '"' || c == '\'')
			quote = quote ? 0 : c;
		d->text[to++] = d->text[from++];
	}
	r.length = to - r.at;
	return r;
}

/* Put a copy of a text behind the others. */
static void
add_copy(Document *d, State *s, Range r)
{
	for (uint32_t i = 0; i < r.length; i++)
		put(d, s, d->text[r.at + i]);
}

/* Leave out what isn't harmless from a style sheet, or from a value with the
 * same syntax. */
static Range
clean(Document *d, State *s, Range r)
{
	/* The text of an entity can be used again, so it has to stay as it is. */
	if (s->entities && r.at < s->file) {
		const uint32_t copy = d->length;
		add_copy(d, s, r);
		r = (Range) { copy, d->length - copy };
	}
	r = drop_comments(d, r);
	const uint32_t end = r.at + r.length, at = d->length;
	uint32_t i = r.at;
	while (i < end && d->text[i] != '(' && d->text[i] != '\\' && d->text[i] != '@')
		i++;
	if (i == end)
		return r;
	int same = 1;
	for (i = r.at; i < end;) {
		/* One declaration, selector or item of a list, and what ends it */
		uint32_t part = i;
		while (part < end && !strchr(";{},", d->text[part]))
			part++;
		part += part < end;
		if (!harmless(d, i, part)) {
			same = 0;
			if (d->text[part - 1] == '{' || d->text[part - 1] == '}')
				put(d, s, d->text[part - 1]);
			i = part;
			continue;
		}
		const uint32_t from = i;
		for (; i < part; i++) {
			put(d, s, d->text[i]);
			if (d->text[i] != '(' || !BEFORE(d, from, i, "url"))
				continue;
			Text link = text_of(d, (Range) { i + 1, end - i - 1 });
			skip_spaces(&link);
			if (!skip(&link, '"'))
				skip(&link, '\'');
			if (next_of(&link) == '#')
				continue;
			/* Instead of another file, it stands for nothing. */
			same = 0;
			put(d, s, '#');
			put(d, s, ')');
			while (i < end && d->text[i] != ')')
				i++;
			i++;
			break;
		}
	}
	if (same) {
		d->length = at;
		return r;
	}
	return (Range) { at, d->length - at };
}

/* Only links within the file, or to a picture that is a part of it */
static int
is_inside(const Document *d, Range r, int kind)
{
	Text t = text_of(d, r);
	if (next_of(&t) == '#')
		return 1;
	if (kind != E_IMAGE && kind != E_FE_IMAGE)
		return 0;
	char start[17] = { 0 };
	for (int i = 0; i < 16 && t.at < t.length; i++, t.at++)
		start[i] = is_letter(next_of(&t)) ? next_of(&t) | 32 : next_of(&t);
	static const char kinds[5][17] = { "data:image/png", "data:image/jpeg", "data:image/jpg", "data:image/gif", "data:image/webp" };
	for (int i = 0; i < 5; i++) {
		const size_t n = strlen(kinds[i]);
		if (!memcmp(start, kinds[i], n) && (start[n] == ';' || start[n] == ','))
			return 1;
	}
	return 0;
}

/* ---- Elements ---- */

static int
space_of(const Document *d, Range uri)
{
	return !uri.length ? NOTHING : range_is(d, uri, "http://www.w3.org/2000/svg") ? SVG :
		range_is(d, uri, "http://www.w3.org/1999/xlink") ? XLINK : SOMETHING;
}

/* How much of a name is a prefix */
static uint32_t
prefix_length(const Document *d, Range name)
{
	for (uint32_t i = 0; i < name.length; i++)
		if (d->text[name.at + i] == ':')
			return i;
	return 0;
}

static int
bound(const Document *d, const State *s, Range prefix)
{
	for (int i = s->bindings - 1; i >= 0; i--)
		if (same_range(d, s->binding[i].prefix, prefix))
			return s->binding[i].space;
	return NOTHING;
}

/* Read the attributes of a start tag up to its end. */
static int
read_given(Document *d, State *s, int *empty)
{
	s->raw = 0;
	for (;;) {
		const uint32_t before = s->at;
		take_spaces(d, s);
		*empty = take(d, s, '/');
		if (take(d, s, '>'))
			return 1;
		const Range name = take_name(d, s);
		take_spaces(d, s);
		if (*empty || !name.length || name.at == before || !take(d, s, '='))
			return fail(s, DAMAGED);
		take_spaces(d, s);
		const int quote = peek(d, s);
		if (quote != '"' && quote != '\'')
			return fail(s, DAMAGED);
		const uint32_t at = ++s->at;
		while (s->at < s->end && d->text[s->at] != quote)
			s->at++;
		if (s->at == s->end)
			return fail(s, DAMAGED);
		for (int i = 0; i < s->raw; i++)
			if (same_range(d, s->given[i].name, name))
				return fail(s, DAMAGED);
		if (s->raw == MOST_RAW)
			return fail(s, TOO_LARGE);
		s->given[s->raw].name = name;
		s->given[s->raw++].value = (Range) { at, s->at++ - at };
	}
}

/* Take note of what prefixes stand for in this element. */
static int
bind(Document *d, State *s, Open *o)
{
	for (int i = 0; i < s->raw; i++) {
		const Range name = s->given[i].name;
		const uint32_t n = prefix_length(d, name);
		if (n ? !range_is(d, ((Range) { name.at, n }), "xmlns") : !range_is(d, name, "xmlns"))
			continue;
		const int space = space_of(d, decode(d, s, s->given[i].value, VALUE));
		s->given[i].name.length = 0;
		if (!n) {
			o->space = space;
		} else if (s->bindings == MOST_BINDINGS) {
			return fail(s, TOO_LARGE);
		} else {
			s->binding[s->bindings].prefix = (Range) { name.at + n + 1, name.length - n - 1 };
			s->binding[s->bindings++].space = space;
		}
	}
	return 1;
}

/* The number of an attribute, A_OTHER if it says something for people or
 * scripts, or -1 if it is left out */
static int
known_attribute(const Document *d, const State *s, Range name)
{
	const uint32_t n = prefix_length(d, name);
	const Text t = text_of(d, name);
	if (!n || range_is(d, ((Range) { name.at, n }), "xml")) {
		const int known = attribute_named(t.data + t.at, t.length - t.at);
		/* Longer names don't fit into `prefix`. */
		return known < 0 && name.length > 5 && name.length <= UINT16_MAX && (!memcmp(t.data + t.at, "data-", 5) || !memcmp(t.data + t.at, "aria-", 5)) ? A_OTHER : known;
	}
	if (!range_is(d, ((Range) { name.at + n + 1, name.length - n - 1 }), "href") || bound(d, s, (Range) { name.at, n }) != XLINK)
		return -1;
	/* The name without a prefix is the newer one. */
	for (int i = 0; i < s->raw; i++)
		if (range_is(d, s->given[i].name, "href"))
			return -1;
	return A_HREF;
}

static void
keep_attribute(Document *d, State *s, int kind, Range name, Range value)
{
	const int known = known_attribute(d, s, name);
	if (known < 0 || !name.length)
		return;
	const int holds = attribute_holds(known);
	value = decode(d, s, value, VALUE);
	if (known != A_OTHER)
		value = trimmed(d, value);
	if (holds & LINK && !is_inside(d, value, kind))
		return;
	if (holds & STYLE)
		value = trimmed(d, clean(d, s, value));
	if (holds & TARGET) {
		const Text t = text_of(d, value);
		const int target = attribute_named(t.data + t.at, t.length - t.at);
		if (target < 0 || target == A_STYLE || attribute_holds(target) & (LINK | TARGET))
			return;
	}
	if (d->given == d->most_given) {
		fail(s, TOO_LARGE);
		return;
	}
	if (known == A_OTHER) {
		/* The name and the value belong together. */
		const uint32_t at = d->length;
		add_copy(d, s, name);
		add_copy(d, s, value);
		value = (Range) { at, d->length - at };
	}
	d->attributes[d->given++] = (Attribute) { value, known, known == A_OTHER ? name.length : 0 };
}

/* Put a node behind the last child of an open element. */
static uint32_t
add_node(Document *d, State *s, Open *parent, int kind, uint32_t first, uint32_t count)
{
	if (d->count == d->most_nodes) {
		fail(s, TOO_LARGE);
		return 0;
	}
	const uint32_t number = d->count++;
	d->nodes[number] = (Node) { .parent = parent->node, .first = first, .count = count, .kind = kind };
	if (parent->last)
		d->nodes[parent->last < number ? parent->last : 0].next = number;
	else
		d->nodes[parent->node < number ? parent->node : 0].child = number;
	parent->last = number;
	return number;
}

static int
open_element(Document *d, State *s)
{
	int empty;
	Open o = { .name = take_name(d, s), .outside = s->bindings, .space = s->open[s->depth].space };
	if (!o.name.length)
		return fail(s, DAMAGED);
	if (!read_given(d, s, &empty) || !bind(d, s, &o))
		return 0;
	Open *parent = &s->open[s->depth];
	const uint32_t n = prefix_length(d, o.name);
	const int space = n ? bound(d, s, (Range) { o.name.at, n }) : o.space;
	const Text local = text_of(d, n ? (Range) { o.name.at + n + 1, o.name.length - n - 1 } : o.name);
	o.kind = space == SVG ? element_named(local) : E_WORDS;
	if (!s->depth) {
		if (o.kind != E_SVG || s->seen)
			return fail(s, DAMAGED);
		s->seen = 1;
	}
	const int only_words = parent->kind == E_STYLE || parent->kind == E_TITLE || parent->kind == E_DESC;
	if (o.kind > E_WORDS && !only_words && (parent->node || !s->depth)) {
		const uint32_t first = d->given;
		for (int i = 0; i < s->raw; i++)
			keep_attribute(d, s, o.kind, s->given[i].name, s->given[i].value);
		o.node = add_node(d, s, parent, o.kind, first, d->given - first);
		o.words = o.kind == E_STYLE || o.kind == E_TITLE || o.kind == E_DESC || o.kind == E_TEXT ||
			(parent->words && (o.kind == E_TSPAN || o.kind == E_TEXT_PATH || o.kind == E_A));
	}
	if (empty) {
		s->bindings = o.outside;
		return !s->status;
	}
	if (s->depth == MOST_OPEN - 1)
		return fail(s, TOO_LARGE);
	s->open[++s->depth] = o;
	return !s->status;
}

/* A style sheet can be split into several texts. What isn't harmless can only
 * be found in the whole. */
static void
close_style(Document *d, State *s, const Open *o)
{
	const uint32_t first = node_at(d, o->node)->child;
	if (!first)
		return;
	Range r = { d->nodes[first].first, d->nodes[first].count };
	if (d->nodes[first].next) {
		const uint32_t at = d->length;
		for (uint32_t i = first; i < d->count; i++)
			expand(d, s, (Range) { d->nodes[i].first, d->nodes[i].count }, DATA, 0);
		r = (Range) { at, d->length - at };
		d->count = first + 1;
		d->nodes[first].next = 0;
	}
	r = trimmed(d, clean(d, s, r));
	d->nodes[first].first = r.at;
	d->nodes[first].count = r.length;
	if (!r.length && o->node < first) {
		d->nodes[o->node].child = 0;
		d->count = first;
	}
}

static int
close_element(Document *d, State *s)
{
	const Range name = take_name(d, s);
	take_spaces(d, s);
	if (!s->depth || !same_range(d, name, s->open[s->depth].name) || !take(d, s, '>'))
		return fail(s, DAMAGED);
	const Open *o = &s->open[s->depth--];
	if (o->kind == E_STYLE && o->node)
		close_style(d, s, o);
	s->bindings = o->outside;
	return !s->status;
}

static void
add_words(Document *d, State *s, Range r, int how)
{
	Open *o = &s->open[s->depth];
	r = decode(d, s, r, how);
	const int blank = !trimmed(d, r).length;
	if (!s->depth && !blank)
		fail(s, DAMAGED);
	if (o->words && o->node && r.length && (!blank || (o->kind != E_TITLE && o->kind != E_DESC)))
		add_node(d, s, o, E_WORDS, r.at, r.length);
}

/* ---- The whole file ---- */

/* The document type can define entities. */
static int
read_type(Document *d, State *s)
{
	int inside = 0;
	while (s->at < s->end) {
		if (TAKE(d, s, "<!--")) {
			if (!TAKE_UNTIL(d, s, "-->"))
				return 0;
		} else if (TAKE(d, s, "<?")) {
			if (!TAKE_UNTIL(d, s, "?>"))
				return 0;
		} else if (inside && TAKE(d, s, "<!ENTITY")) {
			take_spaces(d, s);
			const Range name = take_name(d, s);
			take_spaces(d, s);
			const int quote = peek(d, s);
			/* The others are in other files, or are for this part only. */
			if (!name.length || (quote != '"' && quote != '\''))
				continue;
			const uint32_t at = ++s->at;
			while (s->at < s->end && d->text[s->at] != quote)
				s->at++;
			if (s->entities == MOST_ENTITIES)
				return fail(s, TOO_LARGE);
			s->entity[s->entities].name = name;
			s->entity[s->entities++].value = (Range) { at, s->at - at };
			s->at += s->at < s->end;
		} else {
			const int c = peek(d, s);
			s->at++;
			if (c == '"' || c == '\'') {
				while (s->at < s->end && d->text[s->at] != c)
					s->at++;
				s->at += s->at < s->end;
			} else if (c == '[' || c == ']') {
				inside = c == '[';
			} else if (c == '>' && !inside) {
				return 1;
			}
		}
	}
	return fail(s, DAMAGED);
}

/* Read everything in this part of the text. Elements begin and end in it. */
static int
read_content(Document *d, State *s, Range r, int nested)
{
	const uint32_t at = s->at, end = s->end;
	const int depth = s->depth;
	s->at = r.at;
	s->end = r.at + r.length;
	s->work += r.length + 1;
	if (s->work > MOST_WORK || nested > MOST_NESTED)
		fail(s, TOO_LARGE);
	while (s->at < s->end && !s->status) {
		if (take(d, s, '<')) {
			if (take(d, s, '/')) {
				close_element(d, s);
			} else if (take(d, s, '?')) {
				TAKE_UNTIL(d, s, "?>");
			} else if (!take(d, s, '!')) {
				open_element(d, s);
			} else if (TAKE(d, s, "--")) {
				TAKE_UNTIL(d, s, "-->");
			} else if (TAKE(d, s, "[CDATA[")) {
				const uint32_t from = s->at;
				if (TAKE_UNTIL(d, s, "]]>"))
					add_words(d, s, (Range) { from, s->at - 3 - from }, DATA);
			} else if (!s->seen && TAKE(d, s, "DOCTYPE")) {
				read_type(d, s);
			} else {
				fail(s, DAMAGED);
			}
			continue;
		}
		/* A text up to the next element, or up to an entity which can have
		 * elements too */
		const uint32_t from = s->at;
		const Range *text = NULL;
		Range name = { 0 };
		while (s->at < s->end && d->text[s->at] != '<' && !text) {
			if (d->text[s->at++] == '&') {
				name = take_name(d, s);
				text = read_predefined(d, name) ? NULL : find_entity(d, s, name);
			}
		}
		const uint32_t to = text ? name.at - 1 : s->at;
		if (to > from)
			add_words(d, s, (Range) { from, to - from }, WORDS);
		if (text && !take(d, s, ';'))
			fail(s, DAMAGED);
		else if (text)
			read_content(d, s, *text, nested + 1);
	}
	if (s->depth != depth)
		fail(s, DAMAGED);
	s->at = at;
	s->end = end;
	return !s->status;
}

/* How many places of the table an id can take: the first one, or one of those
 * behind it if they are in use. Only ids that were made to have the same one
 * need more, and then the file is refused. */
enum { MOST_TRIES = 256 };

static uint32_t
slot_of(const Document *d, Range id)
{
	uint32_t hash = 0;
	for (Text t = text_of(d, id); t.at < t.length; t.at++)
		hash = (hash ^ (uint8_t) t.data[t.at]) * 0x01000193;
	return (hash ^ hash >> 15) & (d->slots - 1);
}

uint32_t
node_named(const Document *d, Range id)
{
	if (!id.length)
		return 0;
	uint32_t slot = slot_of(d, id);
	for (int i = 0; i < MOST_TRIES && d->names[slot]; i++) {
		const uint32_t number = d->names[slot];
		const Attribute *a = find_attribute(d, node_at(d, number), A_ID);
		if (a && same_range(d, a->value, id))
			return number;
		slot = (slot + 1) & (d->slots - 1);
	}
	return 0;
}

/* Make the table for node_named(). At most half of it is in use. Returns
 * whether there was enough room for all ids. */
static int
find_names(Document *d)
{
	uint32_t count = 0;
	for (uint32_t i = 0; i < d->given; i++)
		count += d->attributes[i].name == A_ID;
	d->slots = 2;
	while (d->slots < 2 * count)
		d->slots *= 2;
	d->names = calloc(d->slots, sizeof(uint32_t));
	if (!d->names)
		return 0;
	for (uint32_t i = 1; i < d->count; i++) {
		const Attribute *a = find_attribute(d, &d->nodes[i], A_ID);
		if (!a || !a->value.length || node_named(d, a->value))
			continue;
		uint32_t slot = slot_of(d, a->value);
		for (int k = 1; k < MOST_TRIES && d->names[slot]; k++)
			slot = (slot + 1) & (d->slots - 1);
		if (d->names[slot])
			return 0;
		d->names[slot] = i;
	}
	return 1;
}

/* Whether a file is UTF-8 without control characters. Counts what elements and
 * attributes begin with, and what announces an entity. */
static int
check_text(const char *text, size_t length, uint32_t *tags, uint32_t *values, uint32_t *entities)
{
	const uint8_t *t = (const uint8_t *) text;
	for (size_t i = 0; i < length;) {
		const uint8_t c = t[i++];
		if (c < 0x80) {
			*tags += c == '<';
			*values += c == '=';
			*entities += c == '&' || c == '!';
			if (c < ' ' && !is_space(c))
				return 0;
			continue;
		}
		const size_t more = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
		if (c < 0xc2 || c > 0xf4 || length - i < more)
			return 0;
		/* Not longer than necessary, no surrogates, and nothing after U+10FFFF */
		if ((c == 0xe0 && t[i] < 0xa0) || (c == 0xed && t[i] > 0x9f) || (c == 0xf0 && t[i] < 0x90) || (c == 0xf4 && t[i] > 0x8f))
			return 0;
		for (size_t k = 0; k < more; k++)
			if (t[i + k] >> 6 != 2)
				return 0;
		i += more;
	}
	return 1;
}

int
open_document(Document *d, char *text, size_t length)
{
	uint32_t tags = 0, values = 0, entities = 0;
	*d = (Document) { .text = text };
	if (length > MOST_SVG)
		return TOO_LARGE;
	if (!check_text(text, length, &tags, &values, &entities))
		return DAMAGED;
	/* A text can be decoded, put together with others, and cleaned. It never
	 * gets longer, except that entities can repeat something. */
	const uint32_t more = entities ? 1 << 16 : 0;
	d->length = length;
	d->most_text = 4 * length + 64 + more;
	d->most_nodes = 2 * tags + 4 + more / 16;
	d->most_given = values + 4 + more / 16;
	char *longer = realloc(text, d->most_text);
	if (longer)
		d->text = longer;
	d->nodes = malloc(sizeof(Node) * d->most_nodes);
	d->attributes = malloc(sizeof(Attribute) * d->most_given);
	State *s = calloc(1, sizeof(State));
	int status = TOO_LARGE;
	if (longer && d->nodes && d->attributes && s) {
		d->nodes[0] = (Node) { 0 };
		d->count = 1;
		s->file = length;
		const uint32_t start = length >= 3 && !memcmp(d->text, "\xef\xbb\xbf", 3) ? 3 : 0;
		if (read_content(d, s, (Range) { start, d->length - start }, 0) && !s->seen)
			fail(s, DAMAGED);
		status = s->status ? s->status : find_names(d) ? 0 : TOO_LARGE;
	}
	free(s);
	return status;
}

void
close_document(Document *d)
{
	free(d->text);
	free(d->nodes);
	free(d->attributes);
	free(d->names);
	*d = (Document) { 0 };
}

/* ---- Writing ---- */

/* The first pass only counts. */
typedef struct {
	char *data;
	size_t length, room;
} Output;

static void
write_text(Output *o, const char *text, size_t n)
{
	if (o->length <= o->room && n <= o->room - o->length)
		memcpy(o->data + o->length, text, n);
	o->length += n;
}
#define WRITE(o, text) write_text(o, text, sizeof(text) - 1)

/* Write a text without the characters that would end it. */
static void
write_escaped(Output *o, Text t, int quote)
{
	size_t from = t.at;
	for (; t.at < t.length; t.at++) {
		const char c = t.data[t.at];
		const char *as;
		if (c == '&')
			as = "&amp;";
		else if (c == '<')
			as = "&lt;";
		else if (c == '>' && !quote && t.at > from && t.data[t.at - 1] == ']')
			as = "&gt;";
		else if (c == quote)
			as = quote == '"' ? "&quot;" : "&apos;";
		else if (c == '\r')
			as = "&#13;";
		else if (quote && c == '\n')
			as = "&#10;";
		else if (quote && c == '\t')
			as = "&#9;";
		else
			continue;
		write_text(o, t.data + from, t.at - from);
		write_text(o, as, strlen(as));
		from = t.at + 1;
	}
	write_text(o, t.data + from, t.length - from);
}

static void
write_attribute(Output *o, const Document *d, const Attribute *a)
{
	Text value = text_of(d, a->value);
	WRITE(o, " ");
	if (a->name < A_OTHER) {
		write_text(o, attributes[a->name].text, attributes[a->name].length);
	} else {
		const size_t n = a->prefix <= value.length - value.at ? a->prefix : 0;
		write_text(o, value.data + value.at, n);
		value.at += n;
	}
	/* Take the quote which the value doesn't have. */
	int quote = '"';
	for (size_t i = value.at; i < value.length && value.data[i] != '\''; i++)
		if (value.data[i] == '"')
			quote = '\'';
	for (size_t i = value.at; i < value.length; i++)
		if (value.data[i] == '\'')
			quote = '"';
	WRITE(o, "=");
	write_text(o, quote == '"' ? "\"" : "'", 1);
	write_escaped(o, value, quote);
	write_text(o, quote == '"' ? "\"" : "'", 1);
}

static void
write_name(Output *o, const Node *n)
{
	if (n->kind > E_WORDS && n->kind < KINDS)
		write_text(o, elements[n->kind - E_WORDS - 1].text, elements[n->kind - E_WORDS - 1].length);
}

static void
write_nodes(Output *o, const Document *d)
{
	uint32_t open = 0;
	for (uint32_t i = 1; i <= d->count; i++) {
		/* Close the elements which this node isn't in. */
		const uint32_t parent = i < d->count ? d->nodes[i].parent : 0;
		while (open && open != parent) {
			const Node *n = node_at(d, open);
			WRITE(o, "</");
			write_name(o, n);
			WRITE(o, ">");
			open = n->parent < open ? n->parent : 0;
		}
		if (i == d->count)
			break;
		const Node *n = &d->nodes[i];
		if (n->kind == E_WORDS) {
			write_escaped(o, text_of(d, (Range) { n->first, n->count }), 0);
			continue;
		}
		WRITE(o, "<");
		write_name(o, n);
		if (i == 1)
			WRITE(o, " xmlns=\"http://www.w3.org/2000/svg\"");
		for (uint32_t k = 0; k < n->count; k++)
			if (n->first < d->given && k < d->given - n->first)
				write_attribute(o, d, &d->attributes[n->first + k]);
		if (n->child) {
			WRITE(o, ">");
			open = i;
		} else {
			WRITE(o, "/>");
		}
	}
}

char *
write_document(const Document *d, size_t *length)
{
	Output o = { 0 };
	write_nodes(&o, d);
	*length = o.length;
	o.data = malloc(o.length);
	if (o.data) {
		o.room = o.length;
		o.length = 0;
		write_nodes(&o, d);
	}
	return o.data;
}

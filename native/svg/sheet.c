#include "sheet.h"
#include <stdlib.h>
#include <string.h>

/* What a part of a selector asks for, */
enum { ANY, KIND, EXISTS, EQUALS, HAS_WORD, HAS_LANGUAGE, STARTS, ENDS, CONTAINS, FIRST_CHILD, LAST_CHILD, NEVER };
/* and of which element: the one of the part in front of it, one inside of it,
 * its child, or the next one */
enum { SAME, FIRST, INSIDE, CHILD, NEXT };

/* Declarations win against each other in this order. */
enum { ONE_KIND = 1, ONE_CLASS = 1 << 10, ONE_ID = 1 << 20, OF_ELEMENT = 1 << 30, IMPORTANT = 1u << 31 };

/* ---- Syntax ---- */

/* Skip a character, a string, or a pair of brackets with everything in it. */
static void
skip_token(Text *t)
{
	int depth = 0;
	do {
		const int c = next_of(t);
		if (c < 0)
			return;
		t->at++;
		if (c == '"' || c == '\'') {
			while (next_of(t) >= 0 && next_of(t) != c)
				t->at++;
			t->at += t->at < t->length;
		} else if (c == '(' || c == '[' || c == '{') {
			depth++;
		} else if (c == ')' || c == ']' || c == '}') {
			depth--;
		}
	} while (depth > 0);
}

static Range
read_word(Text *t)
{
	const size_t at = t->at;
	for (int c = next_of(t); is_letter(c) || is_digit(c) || c == '-' || c == '_' || c >= 128; c = next_of(t))
		t->at++;
	return (Range) { at, t->at - at };
}

/* The rest of a text without spaces at both ends */
static Range
rest_of(Text t)
{
	skip_spaces(&t);
	while (t.length > t.at && is_space(t.data[t.length - 1]))
		t.length--;
	return (Range) { t.at, t.length - t.at };
}

/* Read "name: value !important;". Returns 0 at the end of the text. The name
 * is empty if it isn't valid. */
static int
read_declaration(Text *t, Range *name, Range *value, int *important)
{
	while (skip_spaces(t), skip(t, ';'))
		;
	if (next_of(t) < 0)
		return 0;
	*name = read_word(t);
	skip_spaces(t);
	if (!skip(t, ':'))
		name->length = 0;
	const size_t from = t->at;
	size_t mark = 0;
	while (next_of(t) >= 0 && next_of(t) != ';') {
		if (next_of(t) == '!')
			mark = t->at;
		skip_token(t);
	}
	Text v = { t->data, from, t->at };
	*important = 0;
	if (mark) {
		Text word = { t->data, mark + 1, t->at };
		skip_spaces(&word);
		static const char expected[] = "important";
		*important = 1;
		for (int i = 0; i < 9; i++, word.at += word.at < word.length)
			*important &= (next_of(&word) | 32) == expected[i];
		v.length = mark;
	}
	*value = rest_of(v);
	return 1;
}

/* ---- Rules ---- */

/* One of 32 bits for a class or an id */
static uint32_t
bit_of(const Document *d, Range r)
{
	uint32_t hash = 0;
	for (Text t = text_of(d, r); t.at < t.length; t.at++)
		hash = (hash + (uint8_t) t.data[t.at]) * 0x9e3779b1;
	return 1u << (hash >> 27);
}

static void
add_part(Sheet *s, Part p)
{
	if (s->used < s->most_used)
		s->parts[s->used] = p;
	s->used++;
}

/* What is in the brackets of [name="value"] */
static int
read_condition(const Document *d, Text *t, Part *p)
{
	skip_spaces(t);
	p->name = read_word(t);
	const Text name = text_of(d, p->name);
	const int known = attribute_named(name.data + name.at, name.length - name.at);
	p->which = known < 0 ? A_OTHER : known;
	p->test = EXISTS;
	skip_spaces(t);
	if (skip(t, ']'))
		return 1;
	static const char signs[] = "=~|^$*";
	const char *sign = next_of(t) > 0 ? strchr(signs, next_of(t)) : NULL;
	if (!sign)
		return 0;
	p->test = EQUALS + (sign - signs);
	t->at++;
	if (p->test != EQUALS && !skip(t, '='))
		return 0;
	skip_spaces(t);
	const int quote = next_of(t);
	if (quote == '"' || quote == '\'') {
		const size_t at = t->at;
		skip_token(t);
		if (t->at - at < 2)
			return 0;
		p->value = (Range) { at + 1, t->at - at - 2 };
	} else {
		p->value = read_word(t);
	}
	skip_spaces(t);
	return skip(t, ']');
}

/* Read one selector up to a comma or the end. Returns its weight, or 0 if it
 * isn't valid. */
static uint32_t
read_selector(Sheet *s, const Document *d, Text *t, uint32_t *hint)
{
	uint32_t ids = 0, classes = 0, kinds = 0;
	int joint = FIRST;
	*hint = 0;
	skip_spaces(t);
	for (;;) {
		Part p = { .joint = joint };
		const int c = next_of(t);
		if (is_letter(c) || c == '*') {
			/* Only in front of the other conditions */
			if (joint == SAME)
				return 0;
			if (!skip(t, '*')) {
				p.test = KIND;
				p.which = element_named(text_of(d, read_word(t)));
				kinds++;
			}
		} else if (skip(t, '#')) {
			p.test = EQUALS;
			p.which = A_ID;
			p.value = read_word(t);
			ids++;
		} else if (skip(t, '.')) {
			p.test = HAS_WORD;
			p.which = A_CLASS;
			p.value = read_word(t);
			classes++;
		} else if (skip(t, '[')) {
			if (!read_condition(d, t, &p))
				return 0;
			classes++;
		} else if (skip(t, ':')) {
			/* An element which isn't drawn alone, or one in a state */
			skip(t, ':');
			const Range word = read_word(t);
			p.test = range_is(d, word, "first-child") ? FIRST_CHILD : range_is(d, word, "last-child") ? LAST_CHILD : NEVER;
			if (next_of(t) == '(')
				skip_token(t);
			classes++;
		} else {
			return 0;
		}
		if (p.which == A_ID || p.which == A_CLASS) {
			if ((p.test == EQUALS || p.test == HAS_WORD) && !p.value.length)
				return 0;
		}
		if (joint != SAME)
			*hint = 0;
		if ((p.test == EQUALS && p.which == A_ID) || (p.test == HAS_WORD && p.which == A_CLASS))
			*hint |= bit_of(d, p.value);
		add_part(s, p);
		/* What the next part is about */
		const size_t at = t->at;
		skip_spaces(t);
		joint = t->at > at ? INSIDE : SAME;
		if (next_of(t) < 0 || next_of(t) == ',')
			break;
		if (skip(t, '>'))
			joint = CHILD;
		else if (skip(t, '+'))
			joint = NEXT;
		skip_spaces(t);
	}
	const uint32_t most = 1023;
	return (ids < most ? ids : most) * ONE_ID + (classes < most ? classes : most) * ONE_CLASS + (kinds < most ? kinds : most) * ONE_KIND + 1;
}

static void
read_rules(Sheet *s, const Document *d, Text t)
{
	while (skip_spaces(&t), next_of(&t) >= 0) {
		const int at_rule = next_of(&t) == '@';
		Text selectors = { t.data, t.at, t.at };
		while (next_of(&t) >= 0 && next_of(&t) != '{' && !(at_rule && next_of(&t) == ';'))
			skip_token(&t);
		selectors.length = t.at;
		Text block = { t.data, t.at + 1, t.at + 1 };
		if (next_of(&t) < 0)
			return;
		skip_token(&t);
		if (at_rule)
			continue;
		block.length = t.at - (t.at > block.at && t.data[t.at - 1] == '}');
		/* All rules of a list are left out if one isn't valid. */
		const uint32_t before = s->count;
		do {
			Rule r = { .first = s->used, .declarations = { block.at, block.length - block.at } };
			r.weight = read_selector(s, d, &selectors, &r.hint);
			r.count = s->used - r.first;
			if (!r.weight) {
				s->count = before;
				break;
			}
			if (s->count < s->most_rules)
				s->rules[s->count] = r;
			s->count++;
		} while (skip(&selectors, ','));
	}
}

static void
read_sheets(Sheet *s, const Document *d)
{
	s->count = s->used = 0;
	for (uint32_t i = 1; i < d->count; i++) {
		const Node *n = node_at(d, i);
		if (n->kind != E_STYLE || !n->child)
			continue;
		const Attribute *type = find_attribute(d, n, A_TYPE), *media = find_attribute(d, n, A_MEDIA);
		if (type && type->value.length) {
			/* In small or large letters */
			Text t = text_of(d, type->value);
			const char *word = "text/css";
			while (*word && next_of(&t) >= 0 && (next_of(&t) | 32) == (*word | 32)) {
				word++;
				t.at++;
			}
			if (*word || !at_end(&t))
				continue;
		}
		if (media && media->value.length && !range_is(d, media->value, "all") && !range_is(d, media->value, "screen"))
			continue;
		const Node *words = node_at(d, n->child);
		read_rules(s, d, text_of(d, (Range) { words->first, words->count }));
	}
}

int
open_sheet(Sheet *s, const Document *d)
{
	*s = (Sheet) { 0 };
	/* The first pass only counts. */
	read_sheets(s, d);
	if (!s->count)
		return 1;
	s->rules = malloc(sizeof(Rule) * s->count);
	s->parts = malloc(sizeof(Part) * s->used);
	if (!s->rules || !s->parts)
		return 0;
	s->most_rules = s->count;
	s->most_used = s->used;
	read_sheets(s, d);
	return 1;
}

void
close_sheet(Sheet *s)
{
	free(s->rules);
	free(s->parts);
	*s = (Sheet) { 0 };
}

/* ---- Matching ---- */

/* The node around this one. Its number is always smaller. */
static uint32_t
node_around(const Document *d, uint32_t number)
{
	const uint32_t parent = node_at(d, number)->parent;
	return parent < number ? parent : 0;
}

/* The next element in front of this one with the same parent, or 0. The node
 * which comes first in front of an element is the last one inside of the node
 * beside it. */
static uint32_t
element_before(const Document *d, uint32_t number)
{
	const uint32_t parent = node_around(d, number);
	uint32_t i = number ? number - 1 : 0;
	while (i > parent) {
		const Node *n = node_at(d, i);
		if (n->parent != parent)
			i = node_around(d, i);
		else if (n->kind > E_WORDS)
			return i;
		else
			i--;
	}
	return 0;
}

/* The next element behind this one with the same parent, or 0 */
static uint32_t
element_behind(const Document *d, uint32_t number)
{
	for (uint32_t i = node_at(d, number)->next, last = number; i > last && i < d->count; i = node_at(d, i)->next) {
		if (node_at(d, i)->kind > E_WORDS)
			return i;
		last = i;
	}
	return 0;
}

static int
value_matches(const Document *d, Range value, Range asked, int test)
{
	const Text a = text_of(d, asked);
	Text v = text_of(d, value);
	const size_t n = a.length - a.at, length = v.length - v.at;
	const char *word = a.data + a.at;
	switch (test) {
	case EXISTS:
		return 1;
	case EQUALS:
		return length == n && !memcmp(v.data + v.at, word, n);
	case STARTS:
		return n && length >= n && !memcmp(v.data + v.at, word, n);
	case ENDS:
		return n && length >= n && !memcmp(v.data + v.length - n, word, n);
	case HAS_LANGUAGE:
		return length >= n && !memcmp(v.data + v.at, word, n) && (length == n || v.data[v.at + n] == '-');
	case CONTAINS:
		for (; n && v.length - v.at >= n; v.at++)
			if (!memcmp(v.data + v.at, word, n))
				return 1;
		return 0;
	case HAS_WORD:
		while (skip_spaces(&v), v.at < v.length) {
			const size_t from = v.at;
			while (v.at < v.length && !is_space(v.data[v.at]))
				v.at++;
			if (v.at - from == n && !memcmp(v.data + from, word, n))
				return 1;
		}
		return 0;
	default:
		return 0;
	}
}

static int
part_matches(const Document *d, const Part *p, uint32_t number)
{
	const Node *n = node_at(d, number);
	switch (p->test) {
	case ANY:
		return 1;
	case KIND:
		return n->kind == p->which;
	case FIRST_CHILD:
		return !element_before(d, number);
	case LAST_CHILD:
		return !element_behind(d, number);
	case NEVER:
		return 0;
	default:
		break;
	}
	if (p->which < A_OTHER) {
		const Attribute *a = find_attribute(d, n, p->which);
		return a && value_matches(d, a->value, p->value, p->test);
	}
	for (uint32_t i = 0; i < n->count; i++) {
		const Attribute *a = attribute_at(d, n, i);
		if (a->name == A_OTHER && same_range(d, (Range) { a->value.at, a->prefix }, p->name))
			return value_matches(d, (Range) { a->value.at + a->prefix, a->value.length - a->prefix }, p->value, p->test);
	}
	return 0;
}

static int
rule_matches(const Sheet *s, const Document *d, const Rule *r, uint32_t number)
{
	if (r->count > s->used || r->first > s->used - r->count)
		return 0;
	uint32_t left = r->count, element = number;
	/* After a failure, go on with an element further outside. The last choice
	 * is the only one that matters, since all others were the closest ones. */
	uint32_t again = 0, left_again = 0;
	while (left) {
		const Part *p = &s->parts[r->first + left - 1];
		if (element && part_matches(d, p, element)) {
			left--;
			if (p->joint == INSIDE || p->joint == CHILD)
				element = node_at(d, element)->parent;
			else if (p->joint == NEXT)
				element = element_before(d, element);
			if (p->joint == INSIDE) {
				again = element;
				left_again = left;
			}
		} else {
			if (!again)
				return 0;
			again = element = node_at(d, again)->parent;
			left = left_again;
		}
	}
	return 1;
}

/* ---- Properties ---- */

static void
give(const Document *d, Properties *p, int name, Range value, uint32_t weight)
{
	int i = 0;
	while (i < p->count && p->given[i].name != name)
		i++;
	if (i == MOST_PROPERTIES)
		return;
	/* A value that isn't valid never replaces a valid one. It can be long, so
	 * it isn't checked for each of the others again. */
	Property *old = &p->given[i];
	int valid = 0;
	if (i == p->count) {
		p->count++;
	} else if (old->weight > weight) {
		old->valid = old->valid || is_valid(d, name, old->value);
		if (old->valid)
			return;
	} else {
		valid = is_valid(d, name, value);
		if (!valid)
			return;
	}
	*old = (Property) { value, weight, name, valid };
}

/* Set the parts of a font, like "italic bold 12px/1.5 sans-serif". */
static void
give_font(const Document *d, Properties *p, Range value, uint32_t weight)
{
	static const struct {
		char name[16];
		int property;
	} words[] = {
		{ "small-caps", A_FONT_VARIANT }, { "italic", A_FONT_STYLE }, { "oblique", A_FONT_STYLE }, { "bold", A_FONT_WEIGHT },
		{ "bolder", A_FONT_WEIGHT }, { "lighter", A_FONT_WEIGHT }, { "ultra-condensed", A_FONT_STRETCH },
		{ "extra-condensed", A_FONT_STRETCH }, { "condensed", A_FONT_STRETCH }, { "semi-condensed", A_FONT_STRETCH },
		{ "semi-expanded", A_FONT_STRETCH }, { "expanded", A_FONT_STRETCH }, { "extra-expanded", A_FONT_STRETCH },
		{ "ultra-expanded", A_FONT_STRETCH },
	};
	static const uint16_t parts[] = { A_FONT_STYLE, A_FONT_VARIANT, A_FONT_WEIGHT, A_FONT_STRETCH, A_FONT_KERNING, A_FONT_SIZE, A_FONT_FAMILY };
	Text t = text_of(d, value);
	Range found[4] = { 0 }, size = { 0 };
	while (!size.length) {
		skip_spaces(&t);
		const size_t at = t.at;
		while (next_of(&t) >= 0 && !is_space(next_of(&t)) && next_of(&t) != '/')
			t.at++;
		const Range word = { at, t.at - at };
		if (!word.length)
			return;
		int property = A_FONT_SIZE;
		if (range_is(d, word, "normal"))
			continue;
		for (size_t i = 0; i < sizeof(words) / sizeof(words[0]); i++)
			if (range_is(d, word, words[i].name))
				property = words[i].property;
		/* Weights are numbers without a unit. */
		if (word.length == 3 && is_digit(t.data[at]) && t.data[at + 1] == '0' && t.data[at + 2] == '0')
			property = A_FONT_WEIGHT;
		if (property == A_FONT_SIZE)
			size = word;
		for (int i = 0; i < 4; i++)
			if (parts[i] == property)
				found[i] = word;
	}
	skip_spaces(&t);
	if (skip(&t, '/')) {
		skip_spaces(&t);
		while (next_of(&t) >= 0 && !is_space(next_of(&t)))
			t.at++;
	}
	const Range family = rest_of(t);
	if (!family.length)
		return;
	for (int i = 0; i < 4; i++)
		give(d, p, parts[i], found[i], weight);
	give(d, p, A_FONT_KERNING, (Range) { 0 }, weight);
	give(d, p, A_FONT_SIZE, size, weight);
	give(d, p, A_FONT_FAMILY, family, weight);
}

static void
give_declarations(const Document *d, Properties *p, Range declarations, uint32_t weight)
{
	Text t = text_of(d, declarations);
	Range name, value;
	int important;
	while (read_declaration(&t, &name, &value, &important)) {
		/* Names can have upper case letters here. */
		char lower[32];
		const Text n = text_of(d, name);
		const size_t length = n.length - n.at;
		if (!length || length > sizeof(lower) || !value.length)
			continue;
		for (size_t i = 0; i < length; i++) {
			const char c = n.data[n.at + i];
			lower[i] = c >= 'A' && c <= 'Z' ? c | 32 : c;
		}
		const int known = attribute_named(lower, length);
		const uint32_t w = weight | (important ? IMPORTANT : 0);
		if (known == A_MARKER) {
			give(d, p, A_MARKER_START, value, w);
			give(d, p, A_MARKER_MID, value, w);
			give(d, p, A_MARKER_END, value, w);
		} else if (known == A_FONT) {
			give_font(d, p, value, w);
		} else if (attribute_holds(known) & PROPERTY) {
			give(d, p, known, value, w);
		}
	}
}

void
find_properties(const Sheet *s, const Document *d, uint32_t number, Properties *p)
{
	const Node *n = node_at(d, number);
	p->count = 0;
	if (n->kind <= E_WORDS)
		return;
	uint32_t bits = 0;
	const Attribute *style = NULL;
	for (uint32_t i = 0; i < n->count; i++) {
		const Attribute *a = attribute_at(d, n, i);
		const int holds = attribute_holds(a->name);
		if (a->name == A_STYLE)
			style = a;
		else if (a->name == A_ID)
			bits |= bit_of(d, a->value);
		else if (a->name == A_CLASS)
			for (Text t = text_of(d, a->value); skip_spaces(&t), t.at < t.length;) {
				const size_t at = t.at;
				while (t.at < t.length && !is_space(t.data[t.at]))
					t.at++;
				bits |= bit_of(d, (Range) { at, t.at - at });
			}
		else if (holds & PROPERTY && !(holds & SHEET) && a->value.length)
			give(d, p, a->name, a->value, 0);
	}
	for (uint32_t i = 0; i < s->count && i < s->most_rules; i++) {
		const Rule *r = &s->rules[i];
		if (!(r->hint & ~bits) && rule_matches(s, d, r, number))
			give_declarations(d, p, r->declarations, r->weight);
	}
	if (style)
		give_declarations(d, p, style->value, OF_ELEMENT);
}

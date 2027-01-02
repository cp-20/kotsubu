#include "sheet.h"
#include <stdlib.h>
#include <string.h>

/* What a part of a selector asks for, */
enum { ANY, KIND, EXISTS, EQUALS, HAS_WORD, HAS_LANGUAGE, STARTS, ENDS, CONTAINS, ROOT, FIRST_CHILD, LAST_CHILD, NEVER };
/* and of which element: the one of the part in front of it, one inside of it,
 * its child, or the next one */
enum { SAME, FIRST, INSIDE, CHILD, NEXT };

/* Declarations win against each other in this order. */
enum { ONE_KIND = 1, ONE_CLASS = 1 << 10, ONE_ID = 1 << 20, OF_ELEMENT = 1 << 30, IMPORTANT = 1u << 31 };

/* What a proof has to know about a text in the document, and what changes when
 * rules are read */
#define PART_OF(d, t) (within((d)->text, (t).data, (d)->text) && (t).at <= (t).length && (t).length <= (d)->length)
#define PARTS_STATE(s) (s)->used; (s)->parts != NULL: whole((s)->parts)
#define SHEET_STATE(s) (s)->count, PARTS_STATE(s); (s)->rules != NULL: whole((s)->rules)

/* ---- Syntax ---- */

/* Skip a character, a string, or a pair of brackets with everything in it. */
static void
skip_token(Text *t)
PROMISE(needs(TEXT(t)) writes(t->at) gives(MOVES_ON(t) && (t->at > before(t->at) || t->at == t->length)))
{
	int depth = 0, quote = 0;
	do
	LOOP(writes(t->at, depth, quote) keeps(READING(t) && depth >= 0 && depth <= t->at - entered(t->at)) lessens(REST(t)))
	{
		const int c = next_of(t);
		if (c < 0)
			return;
		t->at++;
		/* An escaped quote or bracket is just a character, even in a name. */
		if (c == '\\') {
			t->at += t->at < t->length;
		} else if (quote) {
			if (c == quote)
				quote = 0;
		} else if (c == '"' || c == '\'') {
			quote = c;
		} else if (c == '(' || c == '[' || c == '{') {
			depth++;
		} else if (c == ')' || c == ']' || c == '}') {
			depth--;
		}
	} while (depth > 0 || quote);
}

/* The rest of a name, or all of it */
static Range
read_word(Text *t)
PROMISE(
	needs(TEXT(t))
	writes(t->at)
	gives(MOVES_ON(t) && returned.at == before(t->at) && returned.length == t->at - returned.at)
)
{
	const size_t at = t->at;
	for (int c = next_of(t); is_letter(c) || is_digit(c) || c == '-' || c == '_' || c >= 128; c = next_of(t))
	LOOP(writes(t->at, c) keeps(READING(t) && (c < 0 || t->at < t->length)) lessens(REST(t)))
		t->at++;
	return (Range) { at, t->at - at };
}

Range
next_term(Text *t)
{
	skip_spaces(t);
	const size_t at = t->at;
	while (next_of(t) >= 0 && !is_space(next_of(t)))
	LOOP(writes(t->at) keeps(READING(t)) lessens(REST(t)))
		t->at++;
	return (Range) { at, t->at - at };
}

uint32_t
after_keyframes(Text t)
{
	skip_spaces(&t);
	if (!skip(&t, '@') || (next_of(&t) == '-' && !SKIP_LETTERS(&t, "-webkit-")) || !SKIP_LETTERS(&t, "keyframes"))
		return 0;
	/* A name can be quoted. The block contains a rule for each step. */
	while (next_of(&t) >= 0 && next_of(&t) != '{' && next_of(&t) != ';')
	LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
		skip_token(&t);
	skip_token(&t);
	return t.at;
}

/* The rest of a text without spaces at both ends */
static Range
rest_of(Text t)
PROMISE(needs(t.at <= t.length && t.length <= MOST_TEXT && object(t.data, t.length)) writes())
{
	skip_spaces(&t);
	while (t.length > t.at && is_space(t.data[t.length - 1]))
	LOOP(writes(t.length) keeps(t.length >= t.at && t.length <= entered(t.length)) lessens(t.length))
		t.length--;
	return (Range) { t.at, t.length - t.at };
}

/* Read "name: value !important;". Returns 0 at the end of the text. The name
 * is empty if it isn't valid. */
static int
read_declaration(Text *t, Range *name, Range *value, int *important)
PROMISE(
	needs(TEXT(t) && object(name, sizeof(Range)) && object(value, sizeof(Range)) && object(important, sizeof(int)))
	writes(t->at, *name, *value, *important)
	gives(FINDS(t))
)
{
	while (skip_spaces(t), skip(t, ';'))
	LOOP(writes(t->at) keeps(READING(t)) lessens(REST(t)))
		;
	if (next_of(t) < 0)
		return 0;
	*name = read_word(t);
	skip_spaces(t);
	if (!skip(t, ':'))
		name->length = 0;
	const size_t from = t->at;
	size_t mark = 0;
	while (next_of(t) >= 0 && next_of(t) != ';')
	LOOP(
		writes(t->at, mark)
		keeps(READING(t) && (mark == 0 || (mark >= from && mark < t->at)))
		lessens(REST(t))
	)
	{
		if (next_of(t) == '!')
			mark = t->at;
		skip_token(t);
	}
	Text v = { t->data, from, t->at };
	*important = 0;
	if (mark) {
		Text word = { t->data, mark + 1, t->at };
		skip_spaces(&word);
		*important = SKIP_LETTERS(&word, "important");
		v.length = mark;
	}
	*value = rest_of(v);
	return 1;
}

/* ---- Rules ---- */

/* Whether this text is somewhere in a value */
static int
contains(const Document *d, Range value, const char *asked, size_t n)
PROMISE(needs(TREE(d) && n <= MOST_TEXT && object(asked, n)) writes())
{
	Text v = text_of(d, value);
	for (; n && v.length - v.at >= n; v.at++)
	LOOP(writes(v.at) keeps(READING(&v)) lessens(REST(&v)))
		if (!memcmp(v.data + v.at, asked, n))
			return 1;
	return 0;
}

/* One of 32 bits for a class or an id */
static uint32_t
bit_of_name(const Document *d, Range r)
PROMISE(needs(TREE(d)) writes())
{
	const Text t = text_of(d, r);
	uint32_t hash = 0;
	for (size_t i = t.at; i < t.length; i++)
	COUNTS(i, t.length, hash)
		hash = (hash + (uint8_t) t.data[i]) * 0x9e3779b1;
	return 1u << (hash >> 27);
}

/* The bits of all words in a value */
static uint32_t
bits_of_names(const Document *d, Range value)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, value);
	Range term;
	uint32_t bits = 0;
	while (term = next_term(&t), term.length)
	LOOP(writes(t.at, term, bits) keeps(READING(&t)) lessens(REST(&t)))
		bits |= bit_of_name(d, term);
	return bits;
}

static void
add_condition(Sheet *s, Part p)
PROMISE(needs(SHEET(s)) writes(PARTS_STATE(s)))
{
	if (s->used < s->most_used)
		s->parts[s->used] = p;
	s->used++;
}

/* The signs for EQUALS and those behind it. All others have a "=" too. */
static const char signs[] = "=~|^$*";

/* Read how to compare a value. Returns 0 if there is no such sign. */
static int
read_sign(Text *t)
PROMISE(needs(TEXT(t)) writes(t->at) gives(MOVES_ON(t)))
{
	const int c = next_of(t);
	size_t i = 0;
	while (i < sizeof(signs) - 1 && signs[i] != c)
	COUNTS(i, sizeof(signs) - 1)
		i++;
	if (i == sizeof(signs) - 1)
		return 0;
	t->at++;
	return !i || skip(t, '=') ? EQUALS + i : 0;
}

/* Read a name, or a text in quotes. */
static int
read_asked(Text *t, Range *value)
PROMISE(
	needs(TEXT(t) && object(value, sizeof(Range)))
	writes(t->at, *value)
	gives(MOVES_ON(t))
)
{
	skip_spaces(t);
	const int c = next_of(t);
	if (c != '"' && c != '\'') {
		*value = read_word(t);
		return value->length != 0;
	}
	const size_t at = t->at;
	skip_token(t);
	*value = (Range) { at + 1, t->at - at - 2 };
	return t->at - at >= 2;
}

/* What is in the brackets of [name="value"] */
static int
read_condition(const Document *d, Text *t, Part *p)
PROMISE(
	needs(TREE(d) && object(t, sizeof(Text)) && PART_OF(d, *t) && object(p, sizeof(Part)))
	writes(t->at, *p)
	gives(MOVES_ON(t))
)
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
	p->test = read_sign(t);
	if (!p->test || !read_asked(t, &p->value))
		return 0;
	skip_spaces(t);
	return skip(t, ']');
}

/* An element which isn't drawn alone, or one in a state */
static int
read_state(const Document *d, Text *t)
PROMISE(
	needs(TREE(d) && object(t, sizeof(Text)) && PART_OF(d, *t))
	writes(t->at)
	gives(MOVES_ON(t))
)
{
	const int pseudo_element = skip(t, ':');
	const Range word = read_word(t);
	if (next_of(t) == '(') {
		skip_token(t);
		return NEVER;
	}
	if (pseudo_element)
		return NEVER;
	if (keyword_is(d, word, "root"))
		return ROOT;
	return keyword_is(d, word, "first-child") ? FIRST_CHILD : keyword_is(d, word, "last-child") ? LAST_CHILD : NEVER;
}

/* Read one condition of a selector. Returns its weight, or 0 if it isn't
 * valid. */
static uint32_t
read_test(const Document *d, Text *t, Part *p)
PROMISE(
	needs(TREE(d) && object(t, sizeof(Text)) && PART_OF(d, *t) && object(p, sizeof(Part)))
	writes(t->at, *p)
	gives(FINDS(t))
)
{
	const int c = next_of(t);
	if (is_letter(c)) {
		/* Only in front of the other conditions */
		if (p->joint == SAME)
			return 0;
		const size_t at = t->at++;
		read_word(t);
		p->test = KIND;
		p->which = element_named(text_of(d, (Range) { at, t->at - at }));
		return ONE_KIND;
	}
	if (c != '#' && c != '.' && c != '[' && c != ':')
		return 0;
	t->at++;
	if (c == '[')
		return read_condition(d, t, p) ? ONE_CLASS : 0;
	if (c == ':') {
		p->test = read_state(d, t);
		return ONE_CLASS;
	}
	p->test = c == '#' ? EQUALS : HAS_WORD;
	p->which = c == '#' ? A_ID : A_CLASS;
	p->value = read_word(t);
	if (!p->value.length)
		return 0;
	return c == '#' ? ONE_ID : ONE_CLASS;
}

/* Read one selector up to a comma or the end. Returns its weight, or 0 if it
 * isn't valid. */
static uint32_t
read_selector(Sheet *s, const Document *d, Text *t, uint32_t *hint)
PROMISE(
	needs(SHEET(s) && TREE(d) && object(t, sizeof(Text)) && PART_OF(d, *t) && object(hint, sizeof(*hint)))
	writes(t->at, *hint, PARTS_STATE(s))
	gives(MOVES_ON(t))
)
{
	uint32_t weight = 0;
	int joint = FIRST;
	*hint = 0;
	skip_spaces(t);
	for (;;)
	LOOP(writes(t->at, joint, weight, *hint, PARTS_STATE(s)) keeps(READING(t)) lessens(REST(t)))
	{
		Part p = { .joint = joint };
		if (joint == SAME || !skip(t, '*')) {
			const uint32_t one = read_test(d, t, &p);
			if (!one)
				return 0;
			/* There can be up to 1023 of each. */
			if ((weight / one & 1023) < 1023)
				weight += one;
		}
		if (joint != SAME)
			*hint = 0;
		if ((p.test == EQUALS && p.which == A_ID) || (p.test == HAS_WORD && p.which == A_CLASS))
			*hint |= bit_of_name(d, p.value);
		add_condition(s, p);
		/* What the next part is about */
		const size_t at = t->at;
		skip_spaces(t);
		joint = t->at > at ? INSIDE : SAME;
		if (next_of(t) < 0 || next_of(t) == ',')
			return weight + 1;
		if (skip(t, '>'))
			joint = CHILD;
		else if (skip(t, '+'))
			joint = NEXT;
		skip_spaces(t);
	}
}

/* Add a rule for each selector in a list, or none of them if one isn't valid. */
static void
add_rules(Sheet *s, const Document *d, Text selectors, Range declarations)
PROMISE(
	needs(SHEET(s) && TREE(d) && PART_OF(d, selectors))
	writes(SHEET_STATE(s))
)
{
	const uint32_t count = s->count;
	do
	LOOP(writes(selectors.at, SHEET_STATE(s)) keeps(READING(&selectors)) lessens(REST(&selectors)))
	{
		Rule r = { .first = s->used, .declarations = declarations };
		r.weight = read_selector(s, d, &selectors, &r.hint);
		r.count = s->used - r.first;
		r.sets = s->variables && contains(d, declarations, "--", 2);
		if (!r.weight) {
			s->count = count;
			return;
		}
		if (s->count < s->most_rules)
			s->rules[s->count] = r;
		s->count++;
	} while (skip(&selectors, ','));
}

static void
read_rules(Sheet *s, const Document *d, Text t)
PROMISE(
	needs(SHEET(s) && TREE(d) && PART_OF(d, t))
	writes(SHEET_STATE(s))
)
{
	while (skip_spaces(&t), next_of(&t) >= 0)
	LOOP(writes(t.at, SHEET_STATE(s)) keeps(READING(&t)) lessens(REST(&t)))
	{
		const int at_rule = next_of(&t) == '@';
		Text selectors = { t.data, t.at, t.at };
		while (next_of(&t) >= 0 && next_of(&t) != '{' && !(at_rule && next_of(&t) == ';'))
		LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
			skip_token(&t);
		selectors.length = t.at;
		const size_t from = t.at + 1;
		if (next_of(&t) < 0)
			return;
		skip_token(&t);
		if (at_rule)
			continue;
		const size_t to = t.at - (t.at > from && t.data[t.at - 1] == '}');
		add_rules(s, d, selectors, (Range) { from, to - from });
	}
}

/* Whether a style element has rules, and they are for pictures */
static int
is_used(const Document *d, const Node *n)
PROMISE(needs(TREE(d) && NODE(d, n)) writes())
{
	const Attribute *type = find_attribute(d, n, A_TYPE), *media = find_attribute(d, n, A_MEDIA);
	if (type && type->value.length) {
		Text t = text_of(d, type->value);
		if (!SKIP_LETTERS(&t, "text/css") || !at_end(&t))
			return 0;
	}
	return !media || !media->value.length || keyword_is(d, media->value, "all") || keyword_is(d, media->value, "screen");
}

static void
read_sheets(Sheet *s, const Document *d)
PROMISE(
	needs(SHEET(s) && TREE(d))
	writes(SHEET_STATE(s))
)
{
	s->count = s->used = 0;
	for (uint32_t i = 1; i < d->count; i++)
	COUNTS(i, d->count, SHEET_STATE(s))
	{
		const Node *n = node_at(d, i);
		if (n->kind != E_STYLE || !n->child || !is_used(d, n))
			continue;
		const Node *words = node_at(d, n->child);
		read_rules(s, d, text_of(d, (Range) { words->first, words->count }));
	}
}

int
open_sheet(Sheet *s, const Document *d)
{
	*s = (Sheet) { 0 };
	s->variables = is_mentioned(d, "var(", 4);
	/* The first pass only counts. */
	read_sheets(s, d);
	if (!s->count)
		return 1;
	/* There is never more than one for each character. */
	if (s->count > MOST_TEXT || s->used > MOST_TEXT)
		return 0;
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
PROMISE(needs(TREE(d)) writes() gives(returned == 0 || returned < number))
{
	const uint32_t parent = node_at(d, number)->parent;
	return parent < number ? parent : 0;
}

/* The next element in front of this one with the same parent, or 0. The node
 * which comes first in front of an element is the last one inside of the node
 * beside it. */
static uint32_t
element_before(const Document *d, uint32_t number, Work *left)
PROMISE(
	needs(TREE(d) && object(left, sizeof(Work)))
	writes(*left)
	gives(returned == 0 || returned < number)
)
{
	const uint32_t parent = node_around(d, number);
	uint32_t i = number ? number - 1 : 0;
	while (i > parent && spend(left, PRICE_NODE))
	LOOP(writes(i, *left) keeps(i <= entered(i)) lessens(i))
	{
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
element_behind(const Document *d, uint32_t number, Work *left)
PROMISE(needs(TREE(d) && object(left, sizeof(Work))) writes(*left))
{
	for (uint32_t i = node_at(d, number)->next, last = number; i > last && i < d->count && spend(left, PRICE_NODE); i = node_at(d, i)->next)
	LOOP(writes(i, last, *left) keeps(1) lessens(UINT32_MAX - last))
	{
		if (node_at(d, i)->kind > E_WORDS)
			return i;
		last = i;
	}
	return 0;
}

/* Whether this is one of the words in a value */
static int
has_term(const Document *d, Range value, Range asked)
PROMISE(needs(TREE(d)) writes())
{
	Text v = text_of(d, value);
	Range term;
	while (term = next_term(&v), term.length)
	LOOP(writes(v.at, term) keeps(READING(&v)) lessens(REST(&v)))
		if (same_range(d, term, asked))
			return 1;
	return 0;
}

static int
value_matches(const Document *d, Range value, Range asked, int test, Work *left)
PROMISE(needs(TREE(d) && object(left, sizeof(Work))) writes(*left))
{
	const Text a = text_of(d, asked), v = text_of(d, value);
	const size_t n = a.length - a.at, length = v.length - v.at;
	/* Only this search can take longer than reading the value. */
	if (!spend(left, test == CONTAINS && length >= n ? (length - n + 1) * (4 + n) : length))
		return 0;
	switch (test) {
	case EXISTS:
		return 1;
	case EQUALS:
		return same_range(d, value, asked);
	case HAS_WORD:
		return has_term(d, value, asked);
	case HAS_LANGUAGE:
		return length >= n && same_range(d, (Range) { v.at, n }, asked) && (length == n || v.data[v.at + n] == '-');
	case STARTS:
		return n && length >= n && same_range(d, (Range) { v.at, n }, asked);
	case ENDS:
		return n && length >= n && same_range(d, (Range) { v.length - n, n }, asked);
	case CONTAINS:
		return contains(d, value, a.data + a.at, n);
	default:
		return 0;
	}
}

static int
attribute_matches(const Document *d, const Part *p, const Node *n, Work *left)
PROMISE(needs(TREE(d) && object(p, sizeof(Part)) && NODE(d, n) && object(left, sizeof(Work))) writes(*left))
{
	spend(left, n->count);
	if (p->which < A_OTHER) {
		const Attribute *a = find_attribute(d, n, p->which);
		return a && value_matches(d, a->value, p->value, p->test, left);
	}
	for (uint32_t i = 0; i < n->count; i++)
	COUNTS(i, n->count)
	{
		const Attribute *a = attribute_at(d, n, i);
		if (a->name == A_OTHER && same_range(d, (Range) { a->value.at, a->prefix }, p->name))
			return value_matches(d, (Range) { a->value.at + a->prefix, a->value.length - a->prefix }, p->value, p->test, left);
	}
	return 0;
}

static int
part_matches(const Document *d, const Part *p, uint32_t number, Work *left)
PROMISE(needs(TREE(d) && object(p, sizeof(Part)) && object(left, sizeof(Work))) writes(*left))
{
	const Node *n = node_at(d, number);
	switch (p->test) {
	case ANY:
		return 1;
	case KIND:
		return n->kind == p->which;
	case ROOT:
		return !n->parent;
	case FIRST_CHILD:
		return !element_before(d, number, left);
	case LAST_CHILD:
		return !element_behind(d, number, left);
	case NEVER:
		return 0;
	default:
		return attribute_matches(d, p, n, left);
	}
}

static int
rule_matches(const Sheet *s, const Document *d, uint32_t rule, uint32_t number, Work *left)
PROMISE(needs(SHEET(s) && TREE(d) && rule < s->most_rules && object(left, sizeof(Work))) writes(*left))
{
	const Rule *r = &s->rules[rule];
	if (r->count > s->most_used || r->first > s->most_used - r->count)
		return 0;
	uint32_t rest = r->count, element = number;
	/* After a failure, go on with an element further outside. The last choice
	 * is the only one that matters, since all others were the closest ones. */
	uint32_t again = 0, rest_again = 0;
	while (rest)
	LOOP(
		writes(rest, element, again, rest_again, *left)
		keeps(rest <= r->count && rest_again <= r->count && (!again || element <= again))
		lessens(again ? again : element ? UINT32_MAX : 0, rest)
	)
	{
		const Part *p = &s->parts[r->first + rest - 1];
		if (!spend(left, PRICE_CONDITION))
			return 0;
		if (element && part_matches(d, p, element, left)) {
			rest--;
			if (p->joint == INSIDE || p->joint == CHILD)
				element = node_around(d, element);
			else if (p->joint == NEXT)
				element = element_before(d, element, left);
			if (p->joint == INSIDE) {
				again = element;
				rest_again = rest;
			}
		} else {
			if (!again)
				return 0;
			again = element = node_around(d, again);
			rest = rest_again;
		}
	}
	return 1;
}

/* ---- Variables ---- */

/* An element, and what its variables depend on */
typedef struct {
	const Sheet *sheet;
	uint32_t number;
	const Scope *scope;
	Work *left;
} Where;

/* Variables can have others in them. */
enum { MOST_INSIDE = 16 };

/* Find what declarations say about a variable. Returns whether they do. The
 * last one wins, or the last important one. */
static int
find_declared(const Document *d, Range declarations, Range name, uint32_t weight, Range *value, uint32_t *best, Work *left)
{
	Text t = text_of(d, declarations);
	Range other, v;
	int important, found = 0;
	while (spend(left, PRICE_DECLARATION) && read_declaration(&t, &other, &v, &important))
	LOOP(writes(t.at, other, v, important, found, *value, *best, *left) keeps(READING(&t)) lessens(REST(&t)))
	{
		const uint32_t w = weight | (important ? IMPORTANT : 0);
		if (w < *best || !same_range(d, other, name))
			continue;
		*value = v;
		*best = w;
		found = 1;
	}
	return found;
}

/* The same for everything that counts for one element, but not for those
 * around it */
static int
find_own(const Where *p, const Document *d, Range name, Range *value)
{
	const Sheet *const s = p->sheet;
	const Node *const n = node_at(d, p->number);
	const Attribute *const style = find_attribute(d, n, A_STYLE);
	uint32_t best = 0;
	int found = 0;
	spend(p->left, PRICE_NODE + (uint64_t) PRICE_RULE * s->count);
	for (uint32_t i = 0; i < s->count && i < s->most_rules && *p->left; i++)
	LOOP(writes(i, found, best, *value, *p->left) keeps(i <= s->most_rules) lessens(s->most_rules - i))
	{
		const Rule *const r = &s->rules[i];
		if (r->sets && rule_matches(s, d, i, p->number, p->left) && spend(p->left, (uint64_t) PRICE_CHARACTER * r->declarations.length))
			found |= find_declared(d, r->declarations, name, r->weight, value, &best, p->left);
	}
	if (style && spend(p->left, (uint64_t) PRICE_CHARACTER * style->value.length))
		found |= find_declared(d, style->value, name, OF_ELEMENT, value, &best, p->left);
	return found;
}

/* Find a variable, and the closest element around this one that sets it. */
static int
find_variable(Where *p, const Document *d, Range name, Range *value)
{
	while (p->number && *p->left)
	LOOP(writes(*p, *value, *p->left) keeps(1) lessens(*p->left))
	{
		if (find_own(p, d, name, value)) {
			if (keyword_is(d, *value, "initial"))
				return 0;
			if (!(keyword_is(d, *value, "inherit") || keyword_is(d, *value, "unset") || keyword_is(d, *value, "revert")))
				return 1;
		}
		if (p->scope && p->scope->link == p->number) {
			p->number = p->scope->use;
			p->scope = p->scope->outside;
		} else {
			p->number = outer_node(d, p->number);
		}
	}
	return 0;
}

/* Put a text behind the others. Without room for it, no work is left. */
static void
add_value(Document *d, const char *text, size_t n, Work *left)
{
	if (n > d->most_text - d->length || !spend(left, n)) {
		*left = 0;
		return;
	}
	memcpy(d->text + d->length, text, n);
	d->length += (uint32_t) n;
}

/* Put a value behind the others, with what its variables stand for. Returns 0
 * if one of them has no value. */
static int
add_replaced(const Where *p, Document *d, Range value, int inside)
{
	Text t = text_of(d, value);
	int last = 0;
	if (inside > MOST_INSIDE)
		return 0;
	while (next_of(&t) >= 0 && *p->left)
	LOOP(writes(t.at, last, d->length, whole(d->text), *p->left) keeps(READING(&t)) lessens(REST(&t)))
	{
		const size_t at = t.at;
		const int c = next_of(&t), whole_name = !(is_letter(last) || is_digit(last) || last == '-' || last == '_');
		last = c;
		if (!whole_name || !SKIP_WORD(&t, "var(")) {
			if (c == '"' || c == '\'')
				skip_token(&t);
			else
				t.at++;
			add_value(d, t.data + at, t.at - at, p->left);
			continue;
		}
		skip_spaces(&t);
		const Range name = read_word(&t);
		skip_spaces(&t);
		const int other = skip(&t, ',');
		const size_t from = t.at;
		while (next_of(&t) >= 0 && next_of(&t) != ')')
		LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
			skip_token(&t);
		const Range instead = rest_of((Text) { t.data, from, t.at });
		skip(&t, ')');
		const uint32_t length = d->length;
		Where place = *p;
		Range found;
		if (find_variable(&place, d, name, &found) && add_replaced(&place, d, found, inside + 1))
			continue;
		d->length = length;
		if (!other || !add_replaced(p, d, instead, inside + 1))
			return 0;
	}
	return *p->left > 0;
}

/* A value without variables. If there is none, the property isn't set at all,
 * and no other value takes its place. */
static Range
without_variables(const Where *p, const Document *document, int name, Range value)
{
	if (!p->sheet->variables || !contains(document, value, "var(", 4))
		return value;
	/* Nothing changes but the text behind everything else. */
	Document *const d = (Document *) document;
	const uint32_t at = d->length;
	d->made = d->made ? d->made : at;
	const int found = add_replaced(p, d, value, 0);
	Range made = rest_of(text_of(d, (Range) { at, d->length - at }));
	if (!found || !made.length || !spend(p->left, (uint64_t) PRICE_CHARACTER * made.length) || !is_valid(d, name, made)) {
		d->length = at;
		add_value(d, "unset", 5, p->left);
		made = (Range) { at, d->length - at };
	}
	/* Most elements have the same values as others. */
	const char *const text = d->text + made.at;
	for (uint32_t i = d->made; i + made.length <= at && spend(p->left, PRICE_PLACE); i++)
	LOOP(writes(i, *p->left) keeps(i >= d->made) lessens(at - i))
		if (!memcmp(d->text + i, text, made.length)) {
			d->length = at;
			return (Range) { i, made.length };
		}
	return made;
}

/* ---- Properties ---- */

/* What these functions have in common */
#define ADDS_TO(d, p) PROMISE( \
	needs(DOCUMENT(d) && object(p, sizeof(Properties)) && PROPERTIES(p)) \
	writes(*p) \
	gives(PROPERTIES(p)) \
)

static void
give(const Document *d, Properties *p, int name, Range value, uint32_t weight)
ADDS_TO(d, p)
{
	int i = 0;
	while (i < p->count && p->given[i].name != name)
	COUNTS(i, p->count)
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

/* What `font` sets: all of these properties */
enum { FONT_STYLE, FONT_VARIANT, FONT_WEIGHT, FONT_STRETCH, FONT_KERNING, FONT_SIZE, FONT_FAMILY, FONT_PARTS };
static const uint16_t font_parts[FONT_PARTS] = {
	A_FONT_STYLE, A_FONT_VARIANT, A_FONT_WEIGHT, A_FONT_STRETCH, A_FONT_KERNING, A_FONT_SIZE, A_FONT_FAMILY,
};
/* The words that can come in front of the size */
static const struct {
	char text[16];
	uint8_t length, part;
} font_words[] = {
#define X(text, part) { text, sizeof(text) - 1, part }
	X("small-caps", FONT_VARIANT), X("italic", FONT_STYLE), X("oblique", FONT_STYLE), X("bold", FONT_WEIGHT),
	X("bolder", FONT_WEIGHT), X("lighter", FONT_WEIGHT), X("ultra-condensed", FONT_STRETCH),
	X("extra-condensed", FONT_STRETCH), X("condensed", FONT_STRETCH), X("semi-condensed", FONT_STRETCH),
	X("semi-expanded", FONT_STRETCH), X("expanded", FONT_STRETCH), X("extra-expanded", FONT_STRETCH),
	X("ultra-expanded", FONT_STRETCH),
#undef X
};

/* Which part of a font a word is. Everything unknown is the size. */
static int
font_part(const Document *d, Range word)
PROMISE(needs(TREE(d)) writes() gives(returned >= 0 && returned < FONT_PARTS))
{
	const size_t count = sizeof(font_words) / sizeof(font_words[0]);
	for (size_t i = 0; i < count; i++)
	COUNTS(i, count)
		if (has_keyword(d, word, font_words[i].text, font_words[i].length))
			return font_words[i].part;
	/* Weights are numbers without a unit. */
	const Text t = text_of(d, word);
	return t.length - t.at == 3 && is_digit(t.data[t.at]) && t.data[t.at + 1] == '0' && t.data[t.at + 2] == '0' ? FONT_WEIGHT : FONT_SIZE;
}

/* Set the parts of a font, like "italic bold 12px/1.5 sans-serif". */
static void
give_font(const Document *d, Properties *p, Range value, uint32_t weight)
ADDS_TO(d, p)
{
	Text t = text_of(d, value);
	Range found[FONT_PARTS] = { 0 };
	while (!found[FONT_SIZE].length)
	LOOP(writes(t.at, whole(found)) keeps(READING(&t)) lessens(REST(&t)))
	{
		skip_spaces(&t);
		const size_t at = t.at;
		while (next_of(&t) >= 0 && !is_space(next_of(&t)) && next_of(&t) != '/')
		LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
			t.at++;
		const Range word = { at, t.at - at };
		if (!word.length)
			return;
		if (!keyword_is(d, word, "normal"))
			found[font_part(d, word)] = word;
	}
	/* The height of the lines doesn't matter. */
	skip_spaces(&t);
	if (skip(&t, '/'))
		next_term(&t);
	found[FONT_FAMILY] = rest_of(t);
	if (!found[FONT_FAMILY].length)
		return;
	for (int i = 0; i < FONT_PARTS; i++)
	LOOP(writes(i, *p) keeps(i >= 0 && i <= FONT_PARTS && PROPERTIES(p)) lessens(FONT_PARTS - i))
		give(d, p, font_parts[i], found[i], weight);
}

/* The property with this name, in small or large letters, or -1 */
static int
property_named(const Document *d, Range name)
PROMISE(needs(TREE(d)) writes())
{
	const Text t = text_of(d, name);
	const size_t length = t.length - t.at;
	char lower[32];
	if (length > sizeof(lower))
		return -1;
	for (size_t i = 0; i < length; i++)
	COUNTS(i, length, whole(lower))
	{
		const char c = t.data[t.at + i];
		lower[i] = c >= 'A' && c <= 'Z' ? c | 32 : c;
	}
	return attribute_named(lower, length);
}

static void
give_declarations(const Document *d, Properties *p, const Where *place, Range declarations, uint32_t weight, Work *left)
PROMISE(
	needs(DOCUMENT(d) && object(p, sizeof(Properties)) && PROPERTIES(p) && object(left, sizeof(Work)))
	writes(*p, *left)
	gives(PROPERTIES(p))
)
{
	Text t = text_of(d, declarations);
	Range name, value;
	int important;
	while (spend(left, PRICE_DECLARATION) && read_declaration(&t, &name, &value, &important))
	LOOP(
		writes(t.at, name, value, important, *p, *left)
		keeps(READING(&t) && PROPERTIES(p))
		lessens(REST(&t))
	)
	{
		const int known = property_named(d, name);
		const uint32_t w = weight | (important ? IMPORTANT : 0);
		if (!value.length || !(attribute_holds(known) & PROPERTY))
			continue;
		value = without_variables(place, d, known, value);
		if (known == A_MARKER) {
			give(d, p, A_MARKER_START, value, w);
			give(d, p, A_MARKER_MID, value, w);
			give(d, p, A_MARKER_END, value, w);
		} else if (known == A_FONT) {
			give_font(d, p, value, w);
		} else {
			give(d, p, known, value, w);
		}
	}
}

/* Take the attributes of an element. Returns the bits of its id and classes,
 * and its own declarations. */
static uint32_t
give_attributes(const Document *d, Properties *p, const Where *place, const Node *n, Range *style, Work *left)
PROMISE(
	needs(DOCUMENT(d) && object(p, sizeof(Properties)) && PROPERTIES(p) && NODE(d, n) && object(style, sizeof(Range)))
	needs(object(left, sizeof(Work)))
	writes(*p, *style, *left)
	gives(PROPERTIES(p))
)
{
	uint32_t bits = 0;
	for (uint32_t i = 0; i < n->count; i++)
	LOOP(writes(i, bits, *p, *style, *left) keeps(i <= n->count && PROPERTIES(p)) lessens(n->count - i))
	{
		const Attribute *a = attribute_at(d, n, i);
		const int holds = attribute_holds(a->name);
		if (!spend(left, PRICE_ATTRIBUTE + (uint64_t) PRICE_CHARACTER * a->value.length))
			break;
		if (a->name == A_STYLE)
			*style = a->value;
		else if (a->name == A_ID)
			bits |= bit_of_name(d, a->value);
		else if (a->name == A_CLASS)
			bits |= bits_of_names(d, a->value);
		else if (holds & PROPERTY && !(holds & SHEET) && a->value.length)
			give(d, p, a->name, without_variables(place, d, a->name, a->value), 0);
	}
	return bits;
}

void
find_properties(const Sheet *s, const Document *d, uint32_t number, const Scope *scope, Properties *p, Work *left)
{
	const Where place = { s, number, scope, left };
	const Node *n = node_at(d, number);
	p->count = 0;
	if (n->kind <= E_WORDS)
		return;
	Range style = { 0 };
	const uint32_t bits = give_attributes(d, p, &place, n, &style, left);
	spend(left, (uint64_t) PRICE_RULE * s->count);
	for (uint32_t i = 0; i < s->count && i < s->most_rules && *left; i++)
	LOOP(writes(i, *p, *left) keeps(i <= s->most_rules && PROPERTIES(p)) lessens(s->most_rules - i))
	{
		const Rule *r = &s->rules[i];
		if (!(r->hint & ~bits) && rule_matches(s, d, i, number, left) && spend(left, PRICE_ATTRIBUTE + (uint64_t) PRICE_CHARACTER * r->declarations.length))
			give_declarations(d, p, &place, r->declarations, r->weight, left);
	}
	give_declarations(d, p, &place, style, OF_ELEMENT, left);
}

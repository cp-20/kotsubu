/* Read the XML of SVG files, and write it again. This accepts some files that
 * aren't quite valid. They never get through as they are, because only what
 * is in the tree is written. */
#include "document.h"
#include "../simd.h"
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
		const size_t n = names[i].length, most = length < n ? length : n;
		size_t k = 0;
		while (k < most && text[k] == names[i].text[k])
		COUNTS(k, most)
			k++;
		const int order = k < most ? (int) (unsigned char) text[k] - (int) (unsigned char) names[i].text[k] : 0;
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
	uint8_t unseen;             /* whether nobody sees its texts, in HTML */
} Open;

typedef struct {
	int status;                 /* the first problem */
	int depth, seen;            /* whether there was a root */
	uint32_t at, end;           /* of the part that is read now */
	uint32_t work;              /* how much text entities have stood for */
	uint32_t file;              /* how much of the text is the file itself */
	int bindings, entities, raw;
	/* The depth of the foreignObject around this place, or 0, whether it has
	 * visible text, and its attributes */
	int foreign, text;
	uint32_t first, count;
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

/* What a proof has to know about it. The ranges in it can be anything, so
 * text_of() checks them. */
#define STATE(d, s) (object(s, sizeof(State)) && READ(d, s))
#define READ(d, s) ((s)->at <= (s)->end && (s)->end <= (d)->length && (s)->depth >= 0 && (s)->depth < MOST_OPEN && \
	(s)->bindings >= 0 && (s)->bindings <= MOST_BINDINGS && (s)->entities >= 0 && (s)->entities <= MOST_ENTITIES && \
	(s)->raw >= 0 && (s)->raw <= MOST_RAW)
/* The place only moves forward, and the text only gets longer: in a function,
 * and in a loop */
#define GOES_ON(s) ((s)->at >= before((s)->at) && (s)->at <= (s)->end)
#define GOING_ON(s) ((s)->at >= entered((s)->at) && (s)->at <= (s)->end)
#define LEFT(s) ((s)->end - (s)->at)
#define GROWS(d) ((d)->length >= before((d)->length) && (d)->length <= (d)->most_text)
#define GROWING(d) ((d)->length >= entered((d)->length) && (d)->length <= (d)->most_text)
/* What changes when a text is added, and when a part of the file is read */
#define TEXT_STATE(d, s) (d)->length, (d)->harmful, whole((d)->text), (s)->status, (s)->work
#define TREE_STATE(d) (d)->html, (d)->harmful, (d)->length, (d)->count, (d)->given, whole((d)->text), whole((d)->nodes), whole((d)->attributes)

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
take_chars(const Document *d, State *s, const char *word, uint32_t n)
PROMISE(
	needs(TREE(d) && STATE(d, s) && n <= 16 && object(word, n))
	writes(s->at)
	gives(s->at == before(s->at) + (returned ? n : 0) && s->at <= s->end)
)
{
	if (s->end - s->at < n || memcmp(d->text + s->at, word, n))
		return 0;
	s->at += n;
	return 1;
}
#define TAKE(d, s, word) take_chars(d, s, word, sizeof(word) - 1)

/* Go on to this character, or to the end if there is none. */
static void
go_to(const Document *d, State *s, int c)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(s->at)
	gives(GOES_ON(s) && (s->at == s->end || d->text[s->at] == c))
)
{
	const vec same = wasm_i8x16_splat((int8_t) c);
	uint32_t at = s->at, found = 0;
	while (!found && s->end - at >= 16)
	LOOP(writes(at, found) keeps(at >= s->at && at <= s->end) lessens(s->end - at, !found))
	{
		found = wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(d->text + at), same));
		at += found ? __builtin_ctz(found) : 16;
	}
	while (at < s->end && d->text[at] != c)
	LOOP(writes(at) keeps(at >= s->at && at <= s->end) lessens(s->end - at))
		at++;
	s->at = at;
}

/* Skip everything up to these characters, and them too. */
static int
take_until(const Document *d, State *s, const char *word, uint32_t n)
PROMISE(
	needs(TREE(d) && STATE(d, s) && n >= 1 && n <= 16 && object(word, n))
	writes(s->at, s->status)
	gives(GOES_ON(s))
)
{
	for (; s->end - s->at >= n; s->at++)
	LOOP(writes(s->at) keeps(GOING_ON(s)) lessens(LEFT(s)))
		if (take_chars(d, s, word, n))
			return 1;
	return fail(s, DAMAGED);
}
#define TAKE_UNTIL(d, s, word) take_until(d, s, word, sizeof(word) - 1)

static void
take_spaces(const Document *d, State *s)
PROMISE(needs(TREE(d) && STATE(d, s)) writes(s->at) gives(GOES_ON(s)))
{
	while (is_space(peek(d, s)))
	LOOP(writes(s->at) keeps(GOING_ON(s)) lessens(LEFT(s)))
		s->at++;
}

static Range
take_name(const Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(s->at)
	gives(GOES_ON(s) && returned.at == before(s->at) && returned.length == s->at - returned.at)
)
{
	const uint32_t at = s->at;
	for (int c = peek(d, s); is_letter(c) || is_digit(c) || c == ':' || c == '-' || c == '_' || c == '.' || c >= 128; c = peek(d, s))
	LOOP(writes(s->at, c) keeps(GOING_ON(s) && (c < 0 || s->at < s->end)) lessens(LEFT(s)))
		s->at++;
	return (Range) { at, s->at - at };
}

static void
add_char(Document *d, State *s, int c)
PROMISE(
	needs(TREE(d) && object(s, sizeof(State)))
	writes(d->length, whole(d->text), s->status)
	gives(GROWS(d))
)
{
	if (d->length < d->most_text)
		d->text[d->length++] = (char) c;
	else
		fail(s, TOO_LARGE);
}

static void
add_code(Document *d, State *s, uint32_t code)
PROMISE(
	needs(TREE(d) && object(s, sizeof(State)))
	writes(d->length, whole(d->text), s->status)
	gives(GROWS(d))
)
{
	if (code < 0x80) {
		add_char(d, s, code);
		return;
	}
	const int more = code < 0x800 ? 1 : code < 0x10000 ? 2 : 3;
	add_char(d, s, (0xff00 >> (more + 1) & 0xff) | code >> 6 * more);
	for (int i = more - 1; i >= 0; i--)
	LOOP(
		writes(i, d->length, whole(d->text), s->status)
		keeps(i >= -1 && i < more && GROWING(d))
		lessens(i + 1)
	)
		add_char(d, s, 0x80 | (code >> 6 * i & 0x3f));
}

/* The character of a reference like #65 or #x41, or 0 */
static uint32_t
read_code(const Document *d, Range r)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, r);
	if (!skip(&t, '#'))
		return 0;
	const int base = skip(&t, 'x') ? 16 : 10;
	uint32_t code = 0;
	if (t.at == t.length)
		return 0;
	for (; t.at < t.length; t.at++)
	LOOP(writes(t.at, code) keeps(READING(&t)) lessens(REST(&t)))
	{
		const int c = next_of(&t), digit = is_digit(c) ? c - '0' : is_letter(c) ? (c | 32) - 'a' + 10 : 99;
		if (digit >= base || code > 0x10ffff)
			return 0;
		code = code * base + digit;
	}
	const int valid = code >= ' ' ? (code < 0xd800 || (code >= 0xe000 && code < 0xfffe) || (code >= 0x10000 && code <= 0x10ffff)) : is_space(code);
	return valid ? code : 0;
}

/* The number of an entity, or -1 */
static int
find_entity(const Document *d, const State *s, Range name)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes()
	gives(returned >= -1 && returned < s->entities)
)
{
	for (int i = 0; i < s->entities; i++)
	COUNTS(i, s->entities)
		if (same_range(d, s->entity[i].name, name))
			return i;
	return -1;
}

static uint32_t
read_predefined(const Document *d, Range name)
PROMISE(needs(TREE(d)) writes())
{
	return range_is(d, name, "lt") ? '<' : range_is(d, name, "gt") ? '>' : range_is(d, name, "amp") ? '&' :
		range_is(d, name, "quot") ? '"' : range_is(d, name, "apos") ? '\'' : read_code(d, name);
}

/* How a text is decoded: without references, as a text or as a value */
enum { DATA, WORDS, VALUE };

/* Put a text behind the others, and replace its references. */
static void
add_expanded(Document *d, State *s, Range r, int how, int nested)
PROMISE(
	needs(TREE(d) && STATE(d, s) && nested >= 0 && nested <= MOST_NESTED + 1)
	writes(TEXT_STATE(d, s))
	gives(GROWS(d))
)
{
	Text t = text_of(d, r);
	s->work += t.length - t.at + 1;
	if (s->work > MOST_WORK || nested > MOST_NESTED) {
		fail(s, TOO_LARGE);
		return;
	}
	for (int c; (c = next_of(&t)) >= 0 && !s->status;)
	LOOP(
		writes(t.at, c, TEXT_STATE(d, s))
		keeps(READING(&t) && GROWING(d))
		lessens(REST(&t))
	)
	{
		t.at++;
		if (c == '&' && how != DATA) {
			Range name = { t.at, 0 };
			while (next_of(&t) >= 0 && next_of(&t) != ';')
			COUNTS(t.at, t.length)
				t.at++;
			name.length = t.at - name.at;
			skip(&t, ';');
			const uint32_t code = read_predefined(d, name);
			const int entity = code ? -1 : find_entity(d, s, name);
			if (code)
				add_code(d, s, code);
			else if (entity >= 0)
				add_expanded(d, s, s->entity[entity].value, how, nested + 1);
			else
				fail(s, DAMAGED);
			continue;
		}
		if (c == '\r') {
			skip(&t, '\n');
			c = '\n';
		}
		add_char(d, s, how == VALUE && is_space(c) ? ' ' : c);
	}
}

static Range
decode(Document *d, State *s, Range r, int how)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TEXT_STATE(d, s))
	gives(GROWS(d))
)
{
	/* Nearly all texts stay as they are. */
	const Text t = text_of(d, r);
	uint32_t i = t.at;
	for (; t.length - i >= 16; i += 16)
	LOOP(writes(i, whole(d->text)) keeps(i >= t.at && i <= t.length) lessens(t.length - i))
	{
		const vec v = wasm_v128_load(d->text + i), references = wasm_i8x16_eq(v, SPLAT8('&'));
		const vec ends = wasm_i8x16_eq(v, SPLAT8('\r'));
		if (wasm_v128_any_true(how == DATA ? ends : wasm_v128_or(ends, references)))
			break;
		const vec spaces = wasm_v128_or(wasm_i8x16_eq(v, SPLAT8('\n')), wasm_i8x16_eq(v, SPLAT8('\t')));
		if (how == VALUE && wasm_v128_any_true(spaces))
			wasm_v128_store(d->text + i, wasm_v128_bitselect(SPLAT8(' '), v, spaces));
	}
	for (; i < t.length; i++)
	COUNTS(i, t.length, whole(d->text))
	{
		const char c = d->text[i];
		if (c == '\r' || (c == '&' && how != DATA))
			break;
		if (how == VALUE && (c == '\n' || c == '\t'))
			d->text[i] = ' ';
	}
	if (i == t.length)
		return r;
	const uint32_t at = d->length;
	add_expanded(d, s, r, how, 0);
	return (Range) { at, d->length - at };
}

static Range
trimmed(const Document *d, Range r)
PROMISE(
	needs(TREE(d))
	writes()
	gives(returned.at <= d->length && returned.length <= d->length - returned.at)
)
{
	Text t = text_of(d, r);
	skip_spaces(&t);
	while (t.length > t.at && is_space(t.data[t.length - 1]))
	LOOP(writes(t.length) keeps(t.length >= t.at && t.length <= entered(t.length)) lessens(t.length))
		t.length--;
	return (Range) { t.at, t.length - t.at };
}

/* ---- Harmless values ---- */

/* Whether these letters are in front of this place, in upper or lower case */
static int
word_before(const Document *d, uint32_t from, uint32_t at, const char *word, uint32_t n)
PROMISE(
	needs(TREE(d) && from <= at && at <= d->length && n <= 16 && object(word, n))
	writes()
)
{
	if (at - from < n)
		return 0;
	for (uint32_t i = 0; i < n; i++)
	COUNTS(i, n)
	{
		const char c = d->text[at - n + i];
		if ((is_letter(c) ? c | 32 : c) != word[i])
			return 0;
	}
	return 1;
}
#define BEFORE(d, from, at, word) word_before(d, from, at, word, sizeof(word) - 1)

/* Style sheets could load files with functions other than url(), and with
 * rules. A backslash could hide a name. */
static int
harmless(const Document *d, uint32_t from, uint32_t end)
PROMISE(needs(TREE(d) && from <= end && end <= d->length) writes())
{
	for (uint32_t i = from; i < end; i++)
	COUNTS(i, end)
	{
		const char c = d->text[i];
		if (c == '\\' || (c == '(' && (BEFORE(d, from, i, "image") || BEFORE(d, from, i, "image-set") || BEFORE(d, from, i, "src"))) ||
			BEFORE(d, from, i, "@import"))
			return 0;
	}
	return 1;
}

/* Replace each comment by a space, in the same place. Strings have none. */
static Range
drop_comments(Document *d, Range r)
PROMISE(
	needs(TREE(d))
	writes(whole(d->text))
	gives(returned.at <= d->length && returned.length <= d->length - returned.at)
)
{
	const Text t = text_of(d, r);
	const uint32_t end = t.length;
	uint32_t from = t.at, to = t.at;
	char quote = 0;
	while (from < end)
	LOOP(
		writes(from, to, quote, whole(d->text))
		keeps(from >= t.at && from <= end && to >= t.at && to <= from)
		lessens(end - from)
	)
	{
		const char c = d->text[from];
		if (!quote && c == '/' && from + 1 < end && d->text[from + 1] == '*') {
			/* The last two characters that have been read */
			char last = 0, now = 0;
			for (from += 2; from < end && !(last == '*' && now == '/'); from++)
			LOOP(writes(from, last, now) keeps(from >= entered(from) && from <= end) lessens(end - from))
			{
				last = now;
				now = d->text[from];
			}
			d->text[to++] = ' ';
			continue;
		}
		if (c == '\\' && from + 1 < end)
			d->text[to++] = d->text[from++];
		else if (quote ? c == quote || c == '\n' : c == '"' || c == '\'')
			quote = quote ? 0 : c;
		d->text[to++] = d->text[from++];
	}
	return (Range) { t.at, to - t.at };
}

/* The end of one declaration, selector or item of a list. A comma inside a
 * quoted value cannot start a new rule. */
static uint32_t
end_of_part(const Document *d, uint32_t at, uint32_t end)
PROMISE(
	needs(TREE(d) && at < end && end <= d->length)
	writes()
	gives(returned > at && returned <= end)
)
{
	char quote = 0;
	while (at < end)
	COUNTS(at, end, quote)
	{
		const char c = d->text[at++];
		if (c == '\\' && at < end)
			at++;
		else if (quote ? c == quote || c == '\n' : c == '"' || c == '\'')
			quote = quote ? 0 : c;
		else if (!quote && (c == ';' || c == '{' || c == '}' || c == ','))
			break;
	}
	return at;
}

/* Put a copy of a text behind the others. */
static void
add_copy(Document *d, State *s, Range r)
PROMISE(
	needs(TREE(d) && object(s, sizeof(State)))
	writes(d->length, whole(d->text), s->status)
	gives(GROWS(d))
)
{
	const Text t = text_of(d, r);
	for (size_t i = t.at; i < t.length; i++)
	LOOP(
		writes(i, d->length, whole(d->text), s->status)
		keeps(i >= t.at && i <= t.length && GROWING(d))
		lessens(t.length - i)
	)
		add_char(d, s, t.data[i]);
}

/* Whether there could be a function, a rule or a hidden name in here, or this
 * character */
static int
suspicious(const Document *d, Range r, char other)
PROMISE(needs(TREE(d)) writes())
{
	const Text t = text_of(d, r);
	size_t i = t.at;
	for (; t.length - i >= 16; i += 16)
	LOOP(writes(i) keeps(i >= t.at && i <= t.length) lessens(t.length - i))
	{
		const vec v = wasm_v128_load(d->text + i);
		const vec same = wasm_i8x16_eq(v, wasm_i8x16_splat(other)), function = wasm_i8x16_eq(v, SPLAT8('('));
		const vec rule = wasm_i8x16_eq(v, SPLAT8('@')), hidden = wasm_i8x16_eq(v, SPLAT8('\\'));
		if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(same, function), wasm_v128_or(rule, hidden))))
			return 1;
	}
	for (; i < t.length; i++)
	COUNTS(i, t.length)
	{
		const char c = d->text[i];
		if (c == other || c == '(' || c == '@' || c == '\\')
			return 1;
	}
	return 0;
}

/* The same for animation rules, which are left out in any case */
static int
loads(const Document *d, uint32_t from, uint32_t end)
PROMISE(needs(TREE(d) && from <= end && end <= d->length) writes())
{
	for (uint32_t i = from; i < end; i++)
	COUNTS(i, end)
		if (d->text[i] == '(' && BEFORE(d, from, i, "url"))
			return 1;
	return !harmless(d, from, end);
}

/* Leave out what isn't harmless from a style sheet, or from a value with the
 * same syntax. */
static Range
keep_harmless(Document *d, State *s, Range r)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(d->length, d->harmful, whole(d->text), s->status)
	gives(GROWS(d))
)
{
	/* Comments have a star. */
	if (!suspicious(d, r, '*'))
		return r;
	/* The text of an entity can be used again, so it has to stay as it is. */
	if (s->entities && r.at < s->file) {
		const uint32_t copy = d->length;
		add_copy(d, s, r);
		r = (Range) { copy, d->length - copy };
	}
	r = drop_comments(d, r);
	if (!suspicious(d, r, '('))
		return r;
	const uint32_t end = r.at + r.length, at = d->length;
	int same = 1;
	for (uint32_t i = r.at; i < end;)
	LOOP(
		writes(i, same, d->length, d->harmful, whole(d->text), s->status)
		keeps(i >= r.at && i <= end && GROWING(d))
		lessens(end - i)
	)
	{
		/* Nothing can animate without its keyframes. Keep the static styles. */
		if (d->text[i] == '@' || is_space(d->text[i])) {
			const uint32_t after = after_keyframes((Text) { d->text, i, end });
			if (after > i) {
				same = 0;
				d->harmful |= loads(d, i, after);
				i = after;
				continue;
			}
		}
		const uint32_t part = end_of_part(d, i, end);
		if (!harmless(d, i, part)) {
			same = 0;
			d->harmful = 1;
			const char last = d->text[part - 1];
			if (last == '{' || last == '}')
				add_char(d, s, last);
			i = part;
			continue;
		}
		const uint32_t from = i;
		for (; i < part; i++)
		LOOP(
			writes(i, same, d->length, d->harmful, whole(d->text), s->status)
			keeps(i >= from && i <= part && GROWING(d))
			lessens(part - i)
		)
		{
			const char c = d->text[i];
			add_char(d, s, c);
			if (c != '(' || !BEFORE(d, from, i, "url"))
				continue;
			Text link = text_of(d, (Range) { i + 1, end - i - 1 });
			skip_spaces(&link);
			if (!skip(&link, '"'))
				skip(&link, '\'');
			if (next_of(&link) == '#')
				continue;
			/* Instead of another file, it stands for nothing. */
			same = 0;
			d->harmful = 1;
			add_char(d, s, '#');
			add_char(d, s, ')');
			while (i < end && d->text[i] != ')')
			COUNTS(i, end)
				i++;
			i += i < end;
			break;
		}
	}
	if (same) {
		d->length = at;
		return r;
	}
	return (Range) { at, d->length - at };
}

/* What a picture in a link can begin with */
enum { TYPES = 6, LONGEST_TYPE = 20 };
static const Name types[TYPES] = {
#define X(text) { text, sizeof(text) - 1, 0 }
	X("data:image/png"), X("data:image/jpeg"), X("data:image/jpg"), X("data:image/gif"), X("data:image/webp"), X(DRAWING_TYPE),
#undef X
};

/* Only links within the file, or to a picture that is a part of it */
static int
is_inside(const Document *d, Range r, int kind)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, r);
	if (next_of(&t) == '#')
		return 1;
	if (kind != E_IMAGE && kind != E_FE_IMAGE)
		return 0;
	char start[LONGEST_TYPE] = { 0 };
	for (int i = 0; i < LONGEST_TYPE && t.at < t.length; i++)
	COUNTS(i, LONGEST_TYPE, t.at, whole(start))
	{
		const int c = next_of(&t);
		start[i] = is_letter(c) ? c | 32 : c;
		t.at++;
	}
	for (int i = 0; i < TYPES; i++)
	COUNTS(i, TYPES)
	{
		const char next = start[types[i].length];
		if ((next == ';' || next == ',') && !memcmp(start, types[i].text, types[i].length))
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
PROMISE(needs(TREE(d)) writes())
{
	const Text t = text_of(d, name);
	for (size_t i = t.at; i < t.length; i++)
	COUNTS(i, t.length)
		if (t.data[i] == ':')
			return i - t.at;
	return 0;
}

static int
bound(const Document *d, const State *s, Range prefix)
PROMISE(needs(TREE(d) && STATE(d, s)) writes())
{
	for (int i = s->bindings - 1; i >= 0; i--)
	LOOP(writes(i) keeps(i >= -1 && i < s->bindings) lessens(i + 1))
		if (same_range(d, s->binding[i].prefix, prefix))
			return s->binding[i].space;
	return NOTHING;
}

/* Read the attributes of a start tag up to its end. */
static int
read_given(const Document *d, State *s, int *empty)
PROMISE(
	needs(TREE(d) && STATE(d, s) && object(empty, sizeof(int)))
	writes(s->at, s->status, s->raw, bytes(s->given, sizeof(s->given)), *empty)
	gives(GOES_ON(s) && s->raw >= 0 && s->raw <= MOST_RAW)
)
{
	s->raw = 0;
	for (;;)
	LOOP(
		writes(s->at, s->status, s->raw, bytes(s->given, sizeof(s->given)), *empty)
		keeps(GOING_ON(s) && s->raw >= 0 && s->raw <= MOST_RAW)
		lessens(LEFT(s))
	)
	{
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
		go_to(d, s, quote);
		if (s->at == s->end)
			return fail(s, DAMAGED);
		for (int i = 0; i < s->raw; i++)
		COUNTS(i, s->raw)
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
PROMISE(
	needs(TREE(d) && STATE(d, s) && object(o, sizeof(Open)))
	writes(TEXT_STATE(d, s), s->bindings, bytes(s->binding, sizeof(s->binding)), bytes(s->given, sizeof(s->given)), o->space)
	gives(GROWS(d) && s->bindings >= 0 && s->bindings <= MOST_BINDINGS)
)
{
	for (int i = 0; i < s->raw; i++)
	LOOP(
		writes(i, TEXT_STATE(d, s), s->bindings, bytes(s->binding, sizeof(s->binding)), bytes(s->given, sizeof(s->given)), o->space)
		keeps(i >= 0 && i <= s->raw && GROWING(d) && s->bindings >= 0 && s->bindings <= MOST_BINDINGS)
		lessens(s->raw - i)
	)
	{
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
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes()
	gives(returned >= -1 && returned <= A_OTHER)
)
{
	const uint32_t n = prefix_length(d, name);
	const Text t = text_of(d, name);
	const size_t length = t.length - t.at;
	if (!n || range_is(d, ((Range) { name.at, n }), "xml")) {
		const int known = attribute_named(t.data + t.at, length);
		/* Longer names don't fit into `prefix`. */
		return known < 0 && length > 5 && length <= UINT16_MAX && (!memcmp(t.data + t.at, "data-", 5) || !memcmp(t.data + t.at, "aria-", 5)) ? A_OTHER : known;
	}
	if (!range_is(d, ((Range) { name.at + n + 1, name.length - n - 1 }), "href") || bound(d, s, (Range) { name.at, n }) != XLINK)
		return -1;
	/* The name without a prefix is the newer one. */
	for (int i = 0; i < s->raw; i++)
	COUNTS(i, s->raw)
		if (range_is(d, s->given[i].name, "href"))
			return -1;
	return A_HREF;
}

/* Whether an attribute that is left out can't run or load anything. Nobody
 * knows all of them, so this doesn't look at references in the value. */
static int
is_inert(const Document *d, Range name, Range value)
PROMISE(needs(TREE(d)) writes())
{
	const uint32_t n = prefix_length(d, name);
	const Text t = text_of(d, name), v = text_of(d, value);
	if (n)
		return !range_is(d, ((Range) { name.at, n }), "xml") && !range_is(d, ((Range) { name.at + n + 1, name.length - n - 1 }), "href");
	for (size_t i = v.at; i < v.length; i++)
	COUNTS(i, v.length)
		if (v.data[i] == ':' || v.data[i] == '(' || v.data[i] == '&' || v.data[i] == '\\')
			return 0;
	return !(REST(&t) > 2 && same_letters(t.data + t.at, "on", 2));
}

/* Whether a link only leads to a page on the web */
static int
is_page(const Document *d, Range value, int kind)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, value);
	return kind == E_A && (SKIP_LETTERS(&t, "https://") || SKIP_LETTERS(&t, "http://"));
}

static void
keep_attribute(Document *d, State *s, int kind, Range name, Range value)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TEXT_STATE(d, s), d->given, whole(d->attributes))
	gives(GROWS(d) && d->given <= d->most_given)
)
{
	if (!name.length)
		return;
	const int known = known_attribute(d, s, name);
	if (known < 0) {
		d->harmful |= !is_inert(d, name, value);
		return;
	}
	const int holds = attribute_holds(known);
	value = decode(d, s, value, VALUE);
	/* A selector like [class^="a"] sees the spaces around a class too. */
	if (known != A_OTHER && known != A_CLASS)
		value = trimmed(d, value);
	if (holds & LINK && !is_inside(d, value, kind)) {
		d->harmful |= !is_page(d, value, kind);
		return;
	}
	if (holds & STYLE)
		value = trimmed(d, keep_harmless(d, s, value));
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

/* Put a node behind the last child of the element that is open now. */
static uint32_t
add_node(Document *d, State *s, int kind, uint32_t first, uint32_t count)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(d->count, whole(d->nodes), s->status, bytes(s->open, sizeof(s->open)))
	gives(d->count >= 1 && d->count <= d->most_nodes)
)
{
	if (d->count == d->most_nodes) {
		fail(s, TOO_LARGE);
		return 0;
	}
	const uint32_t number = d->count++, parent = s->open[s->depth].node, last = s->open[s->depth].last;
	d->nodes[number] = (Node) { .parent = parent, .first = first, .count = count, .kind = kind };
	if (last)
		d->nodes[last < number ? last : 0].next = number;
	else
		d->nodes[parent < number ? parent : 0].child = number;
	s->open[s->depth].last = number;
	return number;
}

/* Elements of HTML that only hold text, and those whose text nobody sees. */
static const char plain[][8] = {
	"a", "b", "br", "center", "code", "div", "em", "font", "h1", "h2", "h3", "h4", "h5", "h6", "hr", "i", "label", "li", "ol", "p", "pre", "s",
	"small", "span", "strong", "sub", "sup", "table", "tbody", "td", "th", "thead", "tr", "u", "ul",
}, unseen[][9] = { "head", "script", "style", "template", "title" };

static int
is_plain(const Document *d, Range name)
PROMISE(needs(TREE(d)) writes())
{
	for (size_t i = 0; i < sizeof(plain) / sizeof(plain[0]); i++)
	COUNTS(i, sizeof(plain) / sizeof(plain[0]))
		if (has_keyword(d, name, plain[i], strlen(plain[i])))
			return 1;
	return 0;
}

static int
is_unseen(const Document *d, Range name)
PROMISE(needs(TREE(d)) writes())
{
	for (size_t i = 0; i < sizeof(unseen) / sizeof(unseen[0]); i++)
	COUNTS(i, sizeof(unseen) / sizeof(unseen[0]))
		if (has_keyword(d, name, unseen[i], strlen(unseen[i])))
			return 1;
	return 0;
}

/* Take the attributes of an element. Returns how many there are. */
static uint32_t
keep_attributes(Document *d, State *s, int kind)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TEXT_STATE(d, s), d->given, whole(d->attributes))
	gives(GROWS(d) && d->given <= d->most_given)
)
{
	const uint32_t first = d->given;
	for (int i = 0; i < s->raw; i++)
	LOOP(
		writes(i, TEXT_STATE(d, s), d->given, whole(d->attributes))
		keeps(i >= 0 && i <= s->raw && GROWING(d) && d->given <= d->most_given)
		lessens(s->raw - i)
	)
		keep_attribute(d, s, kind, s->given[i].name, s->given[i].value);
	return d->given - first;
}

/* Look at an element that is left out. `name` is the one without a prefix. */
static void
leave_out(Document *d, State *s, Open *o, Range name, int foreign)
PROMISE(
	needs(TREE(d) && STATE(d, s) && object(o, sizeof(Open)))
	writes(TEXT_STATE(d, s), d->given, whole(d->attributes), o->unseen)
	gives(GROWS(d) && d->given <= d->most_given)
)
{
	if (!foreign) {
		/* Other programs save their own things like that. */
		d->harmful |= o->space != SOMETHING || name.at == o->name.at;
		return;
	}
	const uint32_t given = d->given;
	d->harmful |= o->kind > E_WORDS ? o->kind == E_STYLE : !is_plain(d, name);
	o->unseen |= is_unseen(d, name);
	keep_attributes(d, s, keyword_is(d, name, "a") ? E_A : o->kind);
	d->given = given;
}

static int
open_element(Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TREE_STATE(d), whole(s))
	gives(GROWS(d) && COUNTED(d) && READ(d, s) && s->at >= before(s->at) && s->end == before(s->end))
)
{
	const int depth = s->depth;
	int empty;
	Open o = { .name = take_name(d, s), .outside = s->bindings, .space = s->open[depth].space };
	if (!o.name.length)
		return fail(s, DAMAGED);
	if (!read_given(d, s, &empty) || !bind(d, s, &o))
		return 0;
	const uint32_t n = prefix_length(d, o.name);
	const int space = n ? bound(d, s, (Range) { o.name.at, n }) : o.space;
	const Range local = n ? (Range) { o.name.at + n + 1, o.name.length - n - 1 } : o.name;
	o.kind = space == SVG ? element_named(text_of(d, local)) : E_WORDS;
	if (!depth) {
		if (o.kind != E_SVG || s->seen)
			return fail(s, DAMAGED);
		s->seen = 1;
	}
	const int parent = s->open[depth].kind;
	const int only_words = parent == E_STYLE || parent == E_TITLE || parent == E_DESC;
	const int kept = o.kind > E_WORDS && !only_words && (s->open[depth].node || !depth);
	if (kept && o.kind == E_FOREIGN_OBJECT) {
		/* It becomes a node when it ends, if it has visible text. */
		const uint32_t first = d->given, count = keep_attributes(d, s, o.kind);
		if (empty || s->open[depth].words) {
			d->given = first;
		} else {
			s->foreign = depth + 1;
			s->text = 0;
			s->first = first;
			s->count = count;
		}
	} else if (!kept) {
		const int space_outside = o.space;
		o.unseen = s->open[depth].unseen;
		o.space = space;
		leave_out(d, s, &o, local, s->foreign);
		o.space = space_outside;
	} else {
		const uint32_t first = d->given, count = keep_attributes(d, s, o.kind);
		o.node = add_node(d, s, o.kind, first, count);
		o.words = o.kind == E_STYLE || o.kind == E_TITLE || o.kind == E_DESC || o.kind == E_TEXT ||
			(s->open[depth].words && (o.kind == E_TSPAN || o.kind == E_TEXT_PATH || o.kind == E_A));
	}
	if (empty) {
		s->bindings = o.outside;
		return !s->status;
	}
	if (depth == MOST_OPEN - 1)
		return fail(s, TOO_LARGE);
	s->open[++s->depth] = o;
	return !s->status;
}

/* A style sheet can be split into several texts. What isn't harmless can only
 * be found in the whole. */
static void
close_style(Document *d, State *s, uint32_t node)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TREE_STATE(d), s->status, s->work)
	gives(GROWS(d) && COUNTED(d))
)
{
	const uint32_t first = node_at(d, node)->child;
	if (!first || first >= d->count)
		return;
	Range r = { d->nodes[first].first, d->nodes[first].count };
	if (d->nodes[first].next) {
		const uint32_t at = d->length;
		for (uint32_t i = first; i < d->count; i++)
		LOOP(
			writes(i, TEXT_STATE(d, s))
			keeps(i >= first && i <= d->count && GROWING(d))
			lessens(d->count - i)
		)
			add_expanded(d, s, (Range) { d->nodes[i].first, d->nodes[i].count }, DATA, 0);
		r = (Range) { at, d->length - at };
		d->count = first + 1;
		d->nodes[first].next = 0;
	}
	r = trimmed(d, keep_harmless(d, s, r));
	d->nodes[first].first = r.at;
	d->nodes[first].count = r.length;
	if (!r.length && node < first) {
		d->nodes[node].child = 0;
		d->count = first;
	}
}

static int
close_element(Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TREE_STATE(d), s->at, s->status, s->work, s->depth, s->bindings, s->foreign, bytes(s->open, sizeof(s->open)))
	gives(GROWS(d) && COUNTED(d) && READ(d, s) && s->at >= before(s->at))
)
{
	const Range name = take_name(d, s);
	take_spaces(d, s);
	if (!s->depth || !same_range(d, name, s->open[s->depth].name) || !take(d, s, '>'))
		return fail(s, DAMAGED);
	const int depth = s->depth--;
	if (s->open[depth].kind == E_STYLE && s->open[depth].node)
		close_style(d, s, s->open[depth].node);
	if (depth == s->foreign) {
		const uint32_t node = s->text ? add_node(d, s, E_FOREIGN_OBJECT, s->first, s->count) : 0;
		if (node)
			d->nodes[node].html = d->html = 1;
		else
			d->given = s->first;
		s->foreign = 0;
	}
	if (s->bindings > s->open[depth].outside)
		s->bindings = s->open[depth].outside;
	return !s->status;
}

/* Whether somebody could read a text: not only spaces, also not those that
 * keep words together */
static int
is_readable(const Document *d, Range r)
PROMISE(needs(TREE(d)) writes())
{
	Text t = text_of(d, r);
	while (skip_spaces(&t), t.length - t.at >= 2 && !memcmp(t.data + t.at, "\xc2\xa0", 2))
	LOOP(writes(t.at) keeps(READING(&t)) lessens(REST(&t)))
		t.at += 2;
	return t.at < t.length;
}

static void
add_text(Document *d, State *s, Range r, int how)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TREE_STATE(d), s->status, s->work, s->text, bytes(s->open, sizeof(s->open)))
	gives(GROWS(d) && COUNTED(d))
)
{
	r = decode(d, s, r, how);
	s->text |= s->foreign && !s->open[s->depth].unseen && is_readable(d, r);
	if (!s->depth && trimmed(d, r).length)
		fail(s, DAMAGED);
	/* Even a space on its own can separate words on either side of a comment. */
	if (s->open[s->depth].words && s->open[s->depth].node && r.length)
		add_node(d, s, E_WORDS, r.at, r.length);
}

/* ---- The whole file ---- */

/* Skip a value in quotes, behind the first one. Returns what is in it. */
static Range
take_quoted(const Document *d, State *s, int quote)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(s->at)
	gives(GOES_ON(s))
)
{
	const uint32_t at = s->at;
	go_to(d, s, quote);
	const Range r = { at, s->at - at };
	s->at += s->at < s->end;
	return r;
}

/* The document type can define entities. */
static int
read_type(const Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(s->at, s->status, s->entities, bytes(s->entity, sizeof(s->entity)))
	gives(GOES_ON(s) && s->entities >= 0 && s->entities <= MOST_ENTITIES)
)
{
	int inside = 0;
	while (s->at < s->end)
	LOOP(
		writes(inside, s->at, s->status, s->entities, bytes(s->entity, sizeof(s->entity)))
		keeps(GOING_ON(s) && s->entities >= 0 && s->entities <= MOST_ENTITIES)
		lessens(LEFT(s))
	)
	{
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
			s->at++;
			if (s->entities == MOST_ENTITIES)
				return fail(s, TOO_LARGE);
			s->entity[s->entities].name = name;
			s->entity[s->entities++].value = take_quoted(d, s, quote);
		} else {
			const int c = peek(d, s);
			s->at++;
			if (c == '"' || c == '\'')
				take_quoted(d, s, c);
			else if (c == '[' || c == ']')
				inside = c == '[';
			else if (c == '>' && !inside)
				return 1;
		}
	}
	return fail(s, DAMAGED);
}

/* Read at least one character of a text, and go on up to the next element, or
 * up to an entity which can have elements too. Returns the number of this
 * entity, or -1. */
static int
read_text(Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s) && s->at < s->end)
	writes(TREE_STATE(d), s->at, s->status, s->work, s->text, bytes(s->open, sizeof(s->open)))
	gives(GROWS(d) && COUNTED(d) && s->at > before(s->at) && s->at <= s->end && returned >= -1 && returned < s->entities)
)
{
	const uint32_t from = s->at;
	uint32_t to = from;
	int entity = -1;
	do
	LOOP(
		writes(s->at, to, entity)
		keeps(GOING_ON(s) && s->at < s->end && entity == -1)
		lessens(LEFT(s))
	)
	{
		if (d->text[s->at++] == '&') {
			to = s->at - 1;
			const Range name = take_name(d, s);
			entity = read_predefined(d, name) ? -1 : find_entity(d, s, name);
		}
	} while (entity < 0 && s->at < s->end && d->text[s->at] != '<');
	if (entity < 0)
		to = s->at;
	if (to > from)
		add_text(d, s, (Range) { from, to - from }, WORDS);
	return entity;
}

/* Read what is behind a '<'. */
static void
read_markup(Document *d, State *s)
PROMISE(
	needs(TREE(d) && STATE(d, s))
	writes(TREE_STATE(d), whole(s))
	gives(GROWS(d) && COUNTED(d) && READ(d, s) && s->at >= before(s->at) && s->end == before(s->end))
)
{
	if (take(d, s, '/')) {
		close_element(d, s);
	} else if (take(d, s, '?')) {
		/* All but the first line can be instructions to load something. */
		d->harmful |= !TAKE(d, s, "xml ");
		TAKE_UNTIL(d, s, "?>");
	} else if (!take(d, s, '!')) {
		open_element(d, s);
	} else if (TAKE(d, s, "--")) {
		TAKE_UNTIL(d, s, "-->");
	} else if (TAKE(d, s, "[CDATA[")) {
		const uint32_t from = s->at;
		if (TAKE_UNTIL(d, s, "]]>"))
			add_text(d, s, (Range) { from, s->at - 3 - from }, DATA);
	} else if (!s->seen && TAKE(d, s, "DOCTYPE")) {
		read_type(d, s);
	} else {
		fail(s, DAMAGED);
	}
}

/* Read everything in this part of the text. Elements begin and end in it. */
static int
read_content(Document *d, State *s, Range r, int nested)
PROMISE(
	needs(TREE(d) && STATE(d, s) && nested >= 0 && nested <= MOST_NESTED + 1)
	writes(TREE_STATE(d), whole(s))
	gives(GROWS(d) && COUNTED(d) && READ(d, s) && s->at == before(s->at) && s->end == before(s->end))
)
{
	const uint32_t at = s->at, end = s->end;
	const int depth = s->depth;
	const Text t = text_of(d, r);
	s->work += t.length - t.at + 1;
	if (s->work > MOST_WORK || nested > MOST_NESTED)
		return fail(s, TOO_LARGE);
	s->at = t.at;
	s->end = t.length;
	while (s->at < s->end && !s->status)
	LOOP(
		writes(TREE_STATE(d), whole(s))
		keeps(GROWING(d) && COUNTED(d) && READ(d, s) && s->at >= t.at && s->end == t.length)
		lessens(LEFT(s))
	)
	{
		if (take(d, s, '<')) {
			read_markup(d, s);
			continue;
		}
		const int entity = read_text(d, s);
		if (entity >= 0 && !take(d, s, ';'))
			fail(s, DAMAGED);
		else if (entity >= 0)
			read_content(d, s, s->entity[entity].value, nested + 1);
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

/* Where the search for an id begins in the table */
static uint32_t
slot_of(const Document *d, Range id)
PROMISE(
	needs(TREE(d) && d->slots >= 1)
	writes()
	gives(returned < d->slots)
)
{
	const Text t = text_of(d, id);
	uint32_t hash = 0;
	for (size_t i = t.at; i < t.length; i++)
	COUNTS(i, t.length, hash)
		hash = (hash ^ (uint8_t) t.data[i]) * 0x01000193;
	return (hash ^ hash >> 15) & (d->slots - 1);
}

uint32_t
node_named(const Document *d, Range id)
{
	if (!id.length)
		return 0;
	uint32_t slot = slot_of(d, id);
	for (int i = 0; i < MOST_TRIES && d->names[slot]; i++)
	LOOP(writes(i, slot) keeps(i >= 0 && i <= MOST_TRIES && slot < d->slots) lessens(MOST_TRIES - i))
	{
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
PROMISE(
	needs(TREE(d))
	writes(pointer(d->names), d->slots, heap)
	gives(returned ? TABLE(d) : BLOCK(d->names))
)
{
	uint32_t count = 0;
	for (uint32_t i = 0; i < d->given; i++)
	LOOP(writes(i, count) keeps(i <= d->given && count <= i) lessens(d->given - i))
		count += d->attributes[i].name == A_ID;
	d->slots = 2;
	while (d->slots < 2 * count)
	LOOP(writes(d->slots) keeps(d->slots >= 2 && d->slots <= 4 * MOST_TEXT) lessens(4 * MOST_TEXT - d->slots))
		d->slots *= 2;
	d->names = calloc(d->slots, sizeof(uint32_t));
	if (!d->names)
		return 0;
	for (uint32_t i = 1; i < d->count; i++)
	COUNTS(i, d->count, whole(d->names))
	{
		const Attribute *a = find_attribute(d, &d->nodes[i], A_ID);
		if (!a || !a->value.length || node_named(d, a->value))
			continue;
		uint32_t slot = slot_of(d, a->value);
		for (int k = 1; k < MOST_TRIES && d->names[slot]; k++)
		LOOP(writes(k, slot) keeps(k >= 1 && k <= MOST_TRIES && slot < d->slots) lessens(MOST_TRIES - k))
			slot = (slot + 1) & (d->slots - 1);
		if (d->names[slot])
			return 0;
		d->names[slot] = i;
	}
	return 1;
}

/* How many of these characters are the same as this one */
INLINE uint32_t
count_of(vec v, char c)
PROMISE(writes() gives(returned <= 16))
{
	return __builtin_popcount(wasm_i8x16_bitmask(wasm_i8x16_eq(v, wasm_i8x16_splat(c))));
}

/* Whether a file is UTF-8 without control characters. Counts what elements and
 * attributes begin with, and what announces an entity. */
static int
check_text(const char *text, size_t length, uint32_t *tags, uint32_t *values, uint32_t *entities)
PROMISE(
	needs(length <= MOST_SVG && object(text, length) && object(tags, sizeof(*tags)) && object(values, sizeof(*values)) &&
		object(entities, sizeof(*entities)) && !*tags && !*values)
	writes(*tags, *values, *entities)
	gives(*tags <= length && *values <= length)
)
{
	const uint8_t *t = (const uint8_t *) text;
	/* The vectors stop at everything that isn't usual, and go on behind it. */
	size_t next_vector = 0;
	for (size_t i = 0; i < length;)
	LOOP(
		writes(i, next_vector, *tags, *values, *entities)
		keeps(i <= length && *tags <= i && *values <= i)
		lessens(length - i)
	)
	{
		if (i >= next_vector && length - i >= 16) {
			const vec v = wasm_v128_load(t + i);
			const vec spaces = wasm_v128_or(wasm_v128_or(wasm_i8x16_eq(v, SPLAT8('\t')), wasm_i8x16_eq(v, SPLAT8('\n'))), wasm_i8x16_eq(v, SPLAT8('\r')));
			if (!wasm_v128_any_true(wasm_v128_andnot(wasm_i8x16_gt(SPLAT8(' '), v), spaces))) {
				*tags += count_of(v, '<');
				*values += count_of(v, '=');
				*entities += count_of(v, '&') + count_of(v, '!');
				i += 16;
				continue;
			}
			next_vector = i + 16;
		}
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
		const uint8_t next = t[i];
		if ((c == 0xe0 && next < 0xa0) || (c == 0xed && next > 0x9f) || (c == 0xf0 && next < 0x90) || (c == 0xf4 && next > 0x8f))
			return 0;
		for (size_t k = 0; k < more; k++)
		COUNTS(k, more)
			if (t[i + k] >> 6 != 2)
				return 0;
		i += more;
	}
	return 1;
}

/* Make room for everything that a file can contain. Returns whether there was
 * enough memory. */
static int
make_room(Document *d, size_t length, uint32_t tags, uint32_t values, uint32_t entities)
PROMISE(
	needs(object(d, sizeof(Document)) && length <= MOST_SVG && object(d->text, length) && tags <= length && values <= length)
	writes(*d, heap)
	frees(d->text)
	gives(returned ? ARRAYS(d) && !d->names : BLOCK(d->text) && BLOCK(d->nodes) && BLOCK(d->attributes) && !d->names)
)
{
	/* A text can be decoded, put together with others, and cleaned. It never
	 * gets longer, except that entities can repeat something. Variables in
	 * values take the rest. */
	const uint32_t more = entities ? 1 << 16 : 0;
	*d = (Document) {
		.text = d->text, .length = length, .count = 1,
		.most_text = 4 * length + 4096 + more, .most_nodes = 2 * tags + 4 + more / 16, .most_given = values + 4 + more / 16,
	};
	char *longer = realloc(d->text, d->most_text);
	if (longer)
		d->text = longer;
	d->nodes = malloc(sizeof(Node) * d->most_nodes);
	d->attributes = malloc(sizeof(Attribute) * d->most_given);
	if (!longer || !d->nodes || !d->attributes)
		return 0;
	d->nodes[0] = (Node) { 0 };
	return 1;
}

/* Read the whole text. Returns an HTTP status, or 0. */
static int
read_tree(Document *d)
PROMISE(
	needs(TREE(d) && !d->names)
	writes(TREE_STATE(d), pointer(d->names), d->slots, heap)
	gives(COUNTED(d) && (returned ? BLOCK(d->names) : TABLE(d)))
)
{
	State *s = calloc(1, sizeof(State));
	if (!s)
		return TOO_LARGE;
	s->file = d->length;
	/* Skip the mark that UTF-8 can begin with. */
	const uint32_t start = d->length >= 3 && !memcmp(d->text, "\xef\xbb\xbf", 3) ? 3 : 0;
	if (read_content(d, s, (Range) { start, d->length - start }, 0) && !s->seen)
		fail(s, DAMAGED);
	const int status = s->status;
	d->expanded = s->work;
	free(s);
	return status ? status : find_names(d) ? 0 : TOO_LARGE;
}

int
open_document(Document *d, char *text, size_t length)
{
	uint32_t tags = 0, values = 0, entities = 0;
	*d = (Document) { .text = text };
	int status = TOO_LARGE;
	if (length <= MOST_SVG && !check_text(text, length, &tags, &values, &entities))
		status = DAMAGED;
	else if (length <= MOST_SVG && make_room(d, length, tags, values, entities))
		status = read_tree(d);
	if (status)
		close_document(d);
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
	char last;                  /* Two adjacent texts can form "]]>" together. */
} Output;

/* What a proof has to know about it, and what changes */
#define OUTPUT(o) (object(o, sizeof(Output)) && ((o)->room == 0 || object((o)->data, (o)->room)))
#define WRITTEN(o) (o)->length, (o)->last; (o)->room != 0: whole((o)->data)

static void
write_text(Output *o, const char *text, size_t n)
PROMISE(needs(OUTPUT(o) && object(text, n)) writes(WRITTEN(o)))
{
	if (o->length < o->room && n <= o->room - o->length)
		memcpy(o->data + o->length, text, n);
	if (n)
		o->last = text[n - 1];
	o->length += n;
}
#define WRITE(o, text) write_text(o, text, sizeof(text) - 1)

/* Write a character so that it is never taken for something else. */
static void
write_reference(Output *o, char c)
PROMISE(needs(OUTPUT(o)) writes(WRITTEN(o)))
{
	switch (c) {
	case '&':
		WRITE(o, "&amp;");
		break;
	case '<':
		WRITE(o, "&lt;");
		break;
	case '>':
		WRITE(o, "&gt;");
		break;
	case '"':
		WRITE(o, "&quot;");
		break;
	case '\'':
		WRITE(o, "&apos;");
		break;
	case '\r':
		WRITE(o, "&#13;");
		break;
	case '\n':
		WRITE(o, "&#10;");
		break;
	case '\t':
		WRITE(o, "&#9;");
		break;
	}
}

/* Write a text without the characters that would end it, or a value between
 * two of these quotes. */
static void
write_escaped(Output *o, Text t, int quote)
PROMISE(
	needs(OUTPUT(o) && t.at <= t.length && t.length <= MOST_TEXT && object(t.data, t.length))
	writes(WRITTEN(o))
)
{
	size_t from = t.at;
	char last = o->last;
	for (size_t i = t.at; i < t.length; i++)
	LOOP(
		writes(i, from, last, WRITTEN(o))
		keeps(from >= t.at && from <= i && i <= t.length)
		lessens(t.length - i)
	)
	{
		const char c = t.data[i], previous = last;
		last = c;
		if (c != '&' && c != '<' && c != '\r' && (quote ? c != quote && c != '\n' && c != '\t' : c != '>' || previous != ']'))
			continue;
		write_text(o, t.data + from, i - from);
		write_reference(o, c);
		from = i + 1;
	}
	write_text(o, t.data + from, t.length - from);
}

static void
write_attribute(Output *o, const Document *d, const Attribute *a)
PROMISE(
	needs(OUTPUT(o) && TREE(d) && ATTRIBUTE(d, a))
	writes(WRITTEN(o))
)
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
	int single = 0, twice = 0;
	for (size_t i = value.at; i < value.length; i++)
	COUNTS(i, value.length, single, twice)
	{
		const char c = value.data[i];
		single |= c == '\'';
		twice |= c == '"';
	}
	if (twice && !single) {
		WRITE(o, "='");
		write_escaped(o, value, '\'');
		WRITE(o, "'");
	} else {
		WRITE(o, "=\"");
		write_escaped(o, value, '"');
		WRITE(o, "\"");
	}
}

static void
write_name(Output *o, int kind)
PROMISE(needs(OUTPUT(o)) writes(WRITTEN(o)))
{
	if (kind > E_WORDS && kind < KINDS)
		write_text(o, elements[kind - E_WORDS - 1].text, elements[kind - E_WORDS - 1].length);
}

/* Close elements up to the one with this number, which stays open. */
static void
write_ends(Output *o, const Document *d, uint32_t open, uint32_t parent)
PROMISE(needs(OUTPUT(o) && TREE(d)) writes(WRITTEN(o)))
{
	while (open && open != parent)
	LOOP(writes(open, WRITTEN(o)) keeps(open <= entered(open)) lessens(open))
	{
		const Node *n = node_at(d, open);
		WRITE(o, "</");
		write_name(o, n->kind);
		WRITE(o, ">");
		open = n->parent < open ? n->parent : 0;
	}
}

/* Write a text, or the first tag of an element. Returns whether something has
 * to follow in this element. */
static int
write_node(Output *o, const Document *d, uint32_t i)
PROMISE(needs(OUTPUT(o) && TREE(d)) writes(WRITTEN(o)))
{
	const Node *n = node_at(d, i);
	if (n->kind == E_WORDS)
		write_escaped(o, text_of(d, (Range) { n->first, n->count }), 0);
	if (n->kind == E_WORDS || n->kind == E_FOREIGN_OBJECT)
		return 0;
	WRITE(o, "<");
	write_name(o, n->kind);
	if (i == 1)
		WRITE(o, " xmlns=\"http://www.w3.org/2000/svg\"");
	for (uint32_t k = 0; k < n->count; k++)
	COUNTS(k, n->count, WRITTEN(o))
		write_attribute(o, d, attribute_at(d, n, k));
	if (!n->child) {
		WRITE(o, "/>");
		return 0;
	}
	WRITE(o, ">");
	return 1;
}

static void
write_nodes(Output *o, const Document *d)
PROMISE(needs(OUTPUT(o) && TREE(d)) writes(WRITTEN(o)))
{
	/* The element which the last node is in, or itself */
	uint32_t open = 0;
	for (uint32_t i = 1; i < d->count; i++)
	COUNTS(i, d->count, open, WRITTEN(o))
	{
		const uint32_t parent = node_at(d, i)->parent;
		write_ends(o, d, open, parent);
		open = write_node(o, d, i) ? i : parent;
	}
	write_ends(o, d, open, 0);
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

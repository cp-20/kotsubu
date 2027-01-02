/* The content of an SVG file as a tree. It only has elements and attributes
 * which are known to be harmless, and no links to other files. */
#pragma once
#include <string.h>
#include "names.h"
#include "values.h"

/* The kinds of nodes: the whole document, a text, and all elements */
enum {
	E_DOCUMENT, E_WORDS,
#define X(name, text) E_##name,
	ELEMENTS(X)
#undef X
	KINDS,
};

/* The names of attributes. The value of A_OTHER starts with the name. */
enum {
#define X(name, text, holds) A_##name,
	ATTRIBUTES(X)
#undef X
	A_OTHER,
};

enum { MOST_OPEN = 512 };

/* What the URL of an SVG file inside of an SVG file begins with */
#define DRAWING_TYPE "data:image/svg+xml"

typedef struct {
	uint32_t at, length;        /* in the text of the document */
} Range;

/* Nodes are numbered in the order of the file. 0 is the document itself. It
 * also stands for no node, since it isn't next to another one or in one. */
typedef struct {
	uint32_t parent, next, child;
	uint32_t first, count;      /* its attributes, or its range in the text */
	uint8_t kind;
	uint8_t html;               /* whether it has text in HTML, which can't be drawn */
} Node;

typedef struct {
	Range value;
	uint16_t name;
	uint16_t prefix;            /* how much of the value is a name, for A_OTHER */
} Attribute;

typedef struct {
	char *text;                 /* the file. Values are decoded in their place. */
	Node *nodes;
	Attribute *attributes;
	uint32_t *names;            /* a hash table of all nodes with an id */
	uint32_t length, count, given;              /* how many there are, */
	uint32_t most_text, most_nodes, most_given; /* and how many fit */
	uint32_t slots;             /* of the table, a power of two */
	uint32_t expanded;          /* how long it is with all entities */
	uint32_t made;              /* where the values begin that variables are in, or 0. See sheet.c. */
	uint8_t html;               /* whether any node has text in HTML */
	uint8_t harmful;            /* whether the file had something that could run, or load another file */
} Document;

/* What a proof has to know about a document while it is read: Its arrays stay
 * where they are. What is in them can be anything, so node_at(), attribute_at()
 * and text_of() check that. */
#define TREE(d) (object(d, sizeof(Document)) && ARRAYS(d))
#define ARRAYS(d) ( \
	(d)->most_text >= 1 && (d)->most_text <= MOST_TEXT && object((d)->text, (d)->most_text) && \
	(d)->most_nodes >= 1 && (d)->most_nodes <= MOST_TEXT && object((d)->nodes, sizeof(Node) * (d)->most_nodes) && \
	(d)->most_given >= 1 && (d)->most_given <= MOST_TEXT && object((d)->attributes, sizeof(Attribute) * (d)->most_given) && \
	COUNTED(d))
#define COUNTED(d) ((d)->length <= (d)->most_text && (d)->count >= 1 && (d)->count <= (d)->most_nodes && (d)->given <= (d)->most_given)
/* A complete one also has the table of names. */
#define DOCUMENT(d) (TREE(d) && TABLE(d))
#define TABLE(d) ((d)->slots >= 1 && (d)->slots <= 4 * MOST_TEXT && object((d)->names, sizeof(uint32_t) * (d)->slots))
/* These point to a node and to an attribute of it. */
#define NODE(d, n) within((d)->nodes, n, (d)->nodes + (d)->count - 1)
#define ATTRIBUTE(d, a) within((d)->attributes, a, (d)->attributes + (d)->most_given - 1)
/* Nothing, or a block that free() accepts */
#define BLOCK(p) ((p) == NULL || object(p, 0))

/* Read a file. Takes over `text`, which malloc() has returned. Returns an HTTP
 * status, or 0. Call close_document() in any case. */
int open_document(Document *d, char *text, size_t length)
PROMISE(
	needs(object(d, sizeof(Document)) && object(text, length))
	writes(*d, heap)
	frees(text)
	gives(returned ? !d->text && !d->nodes && !d->attributes && !d->names : ARRAYS(d) && TABLE(d))
);
void close_document(Document *d)
PROMISE(
	needs(object(d, sizeof(Document)) && BLOCK(d->text) && BLOCK(d->nodes) && BLOCK(d->attributes) && BLOCK(d->names))
	writes(*d, heap)
	frees(d->text, d->nodes, d->attributes, d->names)
	gives(!d->text && !d->nodes && !d->attributes && !d->names)
);
/* The document as a file again, without needless spaces. Free it with free(). */
char *write_document(const Document *d, size_t *length)
PROMISE(
	needs(TREE(d) && object(length, sizeof(*length)))
	writes(*length, heap)
	gives(returned == NULL || object(returned, *length))
);

/* A node with this number. It is the document if there is no such node. */
static inline const Node *
node_at(const Document *d, uint32_t number)
PROMISE(
	needs(TREE(d))
	writes()
	gives(NODE(d, returned))
)
{
	return &d->nodes[number < d->count ? number : 0];
}

/* The next node with the same parent, or 0. It is always a later one, so
 * NODES_LEFT(number) gets smaller each time. */
#define NODES_LEFT(i) ((i) ? UINT32_MAX - (i) + (uint64_t) 1 : 0)
static inline uint32_t
next_node(const Document *d, uint32_t number)
PROMISE(
	needs(TREE(d))
	writes()
	gives(returned == 0 || (returned > number && returned < d->count))
)
{
	const uint32_t next = node_at(d, number)->next;
	return next > number && next < d->count ? next : 0;
}

/* The one around it, or 0. It is always an earlier one. */
static inline uint32_t
outer_node(const Document *d, uint32_t number)
PROMISE(
	needs(TREE(d))
	writes()
	gives(returned == 0 || returned < number)
)
{
	const uint32_t outer = node_at(d, number)->parent;
	return outer < number ? outer : 0;
}

/* A part of the text of the document. It is empty if it isn't in there. */
static inline Text
text_of(const Document *d, Range r)
PROMISE(
	needs(TREE(d))
	writes()
	gives(returned.at <= returned.length && returned.length <= d->length && within(d->text, returned.data, d->text))
)
{
	const int inside = r.at <= d->length && r.length <= d->length - r.at;
	return (Text) { d->text, inside ? r.at : 0, inside ? r.at + r.length : 0 };
}

/* An attribute of a node. It is any other one if there are fewer. */
static inline const Attribute *
attribute_at(const Document *d, const Node *n, uint32_t i)
PROMISE(
	needs(TREE(d) && NODE(d, n))
	writes()
	gives(ATTRIBUTE(d, returned))
)
{
	return &d->attributes[n->first < d->given && i < d->given - n->first ? n->first + i : 0];
}

/* Whether a part of the text is this one */
static inline int
range_has(const Document *d, Range r, const char *word, size_t n)
PROMISE(needs(TREE(d) && n <= 64 && object(word, n)) writes())
{
	const Text t = text_of(d, r);
	return t.length - t.at == n && !memcmp(t.data + t.at, word, n);
}
#define range_is(d, r, word) range_has(d, r, "" word, sizeof("" word) - 1)

static inline int
has_keyword(const Document *d, Range r, const char *word, size_t n)
PROMISE(needs(TREE(d) && n <= 64 && object(word, n)) writes())
{
	const Text t = text_of(d, r);
	return REST(&t) == n && same_letters(t.data + t.at, word, n);
}
#define keyword_is(d, r, word) has_keyword(d, r, "" word, sizeof("" word) - 1)

static inline int
same_range(const Document *d, Range a, Range b)
PROMISE(needs(TREE(d)) writes())
{
	const Text t = text_of(d, a), u = text_of(d, b);
	return t.length - t.at == u.length - u.at && !memcmp(t.data + t.at, u.data + u.at, t.length - t.at);
}

/* The value of an attribute, or NULL */
const Attribute *find_attribute(const Document *d, const Node *node, int name)
PROMISE(
	needs(TREE(d) && NODE(d, node))
	writes()
	gives(returned == NULL || ATTRIBUTE(d, returned))
);
/* The number of an attribute, or -1 */
int attribute_named(const char *name, size_t length)
PROMISE(
	needs(length <= MOST_TEXT && object(name, length))
	writes()
	gives(returned >= -1 && returned < A_OTHER)
);
int attribute_holds(int name)
PROMISE(needs(1) writes());
/* The kind of an element, or E_WORDS if there is none with this name */
int element_named(Text name)
PROMISE(
	needs(name.at <= name.length && name.length <= MOST_TEXT && object(name.data, name.length))
	writes()
	gives(returned >= E_WORDS && returned < KINDS)
);
/* The first node with this id, or 0 */
uint32_t node_named(const Document *d, Range id)
PROMISE(needs(DOCUMENT(d)) writes());
/* Whether this word of small letters is anywhere in the text of the document.
 * This one is in draw.c. */
int is_mentioned(const Document *d, const char *word, size_t n)
PROMISE(needs(TREE(d) && n >= 3 && n <= 64 && object(word, n)) writes() gives(returned == 0 || returned == 1));
/* The position after a CSS animation rule, or zero for any other rule. This
 * one is in sheet.c. */
uint32_t after_keyframes(Text t)
PROMISE(
	needs(t.at <= t.length && t.length <= MOST_TEXT && object(t.data, t.length))
	writes()
	gives(returned <= t.length)
);

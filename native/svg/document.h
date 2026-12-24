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

typedef struct {
	uint32_t at, length;        /* in the text of the document */
} Range;

/* Nodes are numbered in the order of the file. 0 is the document itself. It
 * also stands for no node, since it isn't next to another one or in one. */
typedef struct {
	uint32_t parent, next, child;
	uint32_t first, count;      /* its attributes, or its range in the text */
	uint8_t kind;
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
} Document;

/* What a proof has to know about a document */
#define DOCUMENT(d) (object(d, sizeof(Document)) && \
	(d)->most_text >= 1 && (d)->most_text <= MOST_TEXT && object((d)->text, (d)->most_text) && \
	(d)->most_nodes >= 1 && (d)->most_nodes <= MOST_TEXT && object((d)->nodes, sizeof(Node) * (d)->most_nodes) && \
	(d)->most_given >= 1 && (d)->most_given <= MOST_TEXT && object((d)->attributes, sizeof(Attribute) * (d)->most_given) && \
	COUNTED(d))
#define COUNTED(d) ((d)->length <= (d)->most_text && (d)->count >= 1 && (d)->count <= (d)->most_nodes && (d)->given <= (d)->most_given)

/* Read a file. Takes over `text`, which malloc() has returned. Returns an HTTP
 * status, or 0. Call close_document() in any case. */
int open_document(Document *d, char *text, size_t length);
void close_document(Document *d);
/* The document as a file again, without needless spaces. Free it with free(). */
char *write_document(const Document *d, size_t *length);

/* A node with this number. It is the document if there is no such node. */
static inline const Node *
node_at(const Document *d, uint32_t number)
PROMISE(
	needs(DOCUMENT(d))
	writes()
	gives(within(d->nodes, returned, d->nodes + d->count - 1))
)
{
	return &d->nodes[number < d->count ? number : 0];
}

/* A part of the text of the document. It is empty if it isn't in there. */
static inline Text
text_of(const Document *d, Range r)
PROMISE(
	needs(DOCUMENT(d))
	writes()
	gives(returned.at <= returned.length && returned.length <= d->length && within(d->text, returned.data, d->text))
)
{
	const int inside = r.at <= d->length && r.length <= d->length - r.at;
	return (Text) { d->text, inside ? r.at : 0, inside ? r.at + r.length : 0 };
}

static inline const Attribute *
attribute_at(const Document *d, const Node *n, uint32_t i)
{
	return &d->attributes[n->first < d->given && i < d->given - n->first ? n->first + i : 0];
}

static inline int
range_is(const Document *d, Range r, const char *word)
{
	const Text t = text_of(d, r);
	const size_t n = strlen(word);
	return t.length - t.at == n && !memcmp(t.data + t.at, word, n);
}

static inline int
same_range(const Document *d, Range a, Range b)
{
	const Text t = text_of(d, a), u = text_of(d, b);
	return t.length - t.at == u.length - u.at && !memcmp(t.data + t.at, u.data + u.at, t.length - t.at);
}

/* The value of an attribute, or NULL */
const Attribute *find_attribute(const Document *d, const Node *node, int name);
/* The number of an attribute, or -1 */
int attribute_named(const char *name, size_t length);
int attribute_holds(int name);
/* The kind of an element, or E_WORDS if there is none with this name */
int element_named(Text name);
/* The first node with this id, or 0 */
uint32_t node_named(const Document *d, Range id);

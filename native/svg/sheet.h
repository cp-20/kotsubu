/* The style sheets in an SVG file, and which properties an element gets from
 * them. */
#pragma once
#include "document.h"
#include "work.h"

/* One condition of a selector */
typedef struct {
	Range name, value;
	uint16_t which;             /* the kind of an element, or an attribute */
	uint8_t test, joint;
} Part;

/* A rule with one selector. Lists of selectors make several rules. */
typedef struct {
	uint32_t first, count;      /* its parts, in the order of the text */
	Range declarations;
	uint32_t weight;            /* A larger one wins. */
	uint32_t hint;              /* The element has to have these bits. */
	int sets;                   /* whether it can set variables */
} Rule;

typedef struct {
	Rule *rules;
	Part *parts;
	uint32_t count, used;           /* how many rules and parts there are, */
	uint32_t most_rules, most_used; /* and how many fit */
	int variables;                  /* whether any value has a variable */
} Sheet;

/* A use element, and the one that it stands for. Variables in there come from
 * around the use element. */
typedef struct Scope {
	uint32_t use, link;
	const struct Scope *outside;
} Scope;

/* What a proof has to know about it. Rules can say anything about their parts,
 * so rule_matches() checks that. */
#define SHEET(s) (object(s, sizeof(Sheet)) && RULES(s))
#define RULES(s) ((s)->most_rules <= MOST_TEXT && (s)->most_used <= MOST_TEXT && \
	((s)->rules == NULL ? (s)->most_rules == 0 : object((s)->rules, sizeof(Rule) * (s)->most_rules)) && \
	((s)->parts == NULL ? (s)->most_used == 0 : object((s)->parts, sizeof(Part) * (s)->most_used)))

/* The next characters up to a space, or nothing at the end */
Range next_term(Text *t)
PROMISE(
	needs(TEXT(t))
	writes(t->at)
	gives(MOVES_ON(t) && returned.length <= t->at - before(t->at) && returned.at == t->at - returned.length)
);

/* What an element says about its properties, not what it inherits. An empty
 * value stands for the initial one. */
enum { MOST_PROPERTIES = 80 };
typedef struct {
	Range value;
	uint32_t weight;
	uint16_t name;
	uint8_t valid;              /* if that is known already */
} Property;
typedef struct {
	int count;
	Property given[MOST_PROPERTIES];
} Properties;
#define PROPERTIES(p) ((p)->count >= 0 && (p)->count <= MOST_PROPERTIES)

/* Read all style sheets of a document. Returns whether there was enough memory.
 * Call close_sheet() in any case. */
int open_sheet(Sheet *s, const Document *d)
PROMISE(
	needs(TREE(d) && object(s, sizeof(Sheet)))
	writes(*s, heap)
	gives(RULES(s))
);
void close_sheet(Sheet *s)
PROMISE(
	needs(SHEET(s))
	writes(*s, heap)
	frees(s->rules, s->parts)
);
/* This takes some of the work that is `left`. Values with variables are added
 * to the text of the document. */
void find_properties(const Sheet *s, const Document *d, uint32_t number, const Scope *scope, Properties *p, Work *left)
PROMISE(
	needs(SHEET(s) && DOCUMENT(d) && object(p, sizeof(Properties)) && object(left, sizeof(Work)))
	writes(*p, *left, d->length, d->made, whole(d->text))
	gives(PROPERTIES(p))
);
/* Whether a property can have such a value. This one is in style.c. */
int is_valid(const Document *d, int name, Range value)
PROMISE(needs(DOCUMENT(d)) writes());

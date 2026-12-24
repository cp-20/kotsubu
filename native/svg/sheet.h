/* The style sheets in an SVG file, and which properties an element gets from
 * them. */
#pragma once
#include "document.h"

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
} Rule;

typedef struct {
	Rule *rules;
	Part *parts;
	uint32_t count, used;           /* how many rules and parts there are, */
	uint32_t most_rules, most_used; /* and how many fit */
} Sheet;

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

/* Read all style sheets of a document. Returns whether there was enough memory.
 * Call close_sheet() in any case. */
int open_sheet(Sheet *s, const Document *d);
void close_sheet(Sheet *s);
void find_properties(const Sheet *s, const Document *d, uint32_t number, Properties *p);
/* Whether a property can have such a value. This one is in style.c. */
int is_valid(const Document *d, int name, Range value);

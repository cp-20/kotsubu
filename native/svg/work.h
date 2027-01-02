/* What drawing costs, so that no file can keep a computer busy for long. Small
 * files can ask for a lot: with links to elements which have more links, with
 * large pictures on top of each other, or with slow filters. */
#pragma once
#include <stdint.h>
#include "../contracts.h"

/* What is left for a file. It is refused when this gets to 0. */
typedef uint64_t Work;

/* All prices are about as many nanoseconds as a laptop needs. Files that aren't
 * made for this take a small part of it: at most 1 % of it for 120 pictures
 * from the web, and for the 1820 of resvg's tests. */
#define MOST_WORK ((Work) 4000000000)

enum {
	/* Elements and their styles */
	PRICE_NODE = 10,            /* to look at a node */
	PRICE_ELEMENT = 1500,       /* to begin with an element */
	PRICE_LINK = 100,           /* to follow a link */
	PRICE_CHARACTER = 20,       /* to read a value each time that a style is found */
	PRICE_ATTRIBUTE = 100,
	PRICE_DECLARATION = 100,    /* in a style, on top of its characters */
	PRICE_PLACE = 3,            /* to look for a value there */
	PRICE_RULE = 5,             /* of a style sheet, for each element */
	PRICE_CONDITION = 30,       /* to check a part of a selector */
	PRICE_LETTER = 500,         /* of a text, without its shape */
	PRICE_LEVEL = 50,           /* for each element around it */
	/* Outlines */
	PRICE_STEP = 60,            /* to go to the next line of an outline */
	PRICE_EDGE = 20,            /* of an area */
	PRICE_ROW = 12,             /* that an edge goes through */
	PRICE_STOP = 1000,          /* of a gradient */
	/* Pixels */
	PRICE_CANVAS = 500,         /* to get memory for some, */
	PRICE_LAYER = 2,            /* and to clear them, and add them to others */
	PRICE_COLOR = 1,
	PRICE_LINEAR = 10,          /* gradient */
	PRICE_RADIAL = 30,
	PRICE_SPREAD = 40,          /* more if it repeats */
	PRICE_SMOOTH = 80,          /* a pixel from those of another picture */
	PRICE_BLEND = 40,           /* with something else than BLEND_NORMAL */
	/* A PNG, JPEG, GIF or WebP file. These have to be right also for files that are
	 * made to be slow, because each use of a picture can read its file again. */
	PRICE_PICTURE = 50000,      /* to begin with one */
	PRICE_BYTE = 150,
	PRICE_LINE = 100,           /* a row or column, */
	PRICE_LOADED = 20,          /* a pixel, */
	SCANS_LOADED = 5,           /* and 1 more for so many scans of a JPEG file */
	PRICE_CODES = 36000,        /* to read a group of codes in a WebP file again */
	PRICE_DRAWING = 10000,      /* to begin with an SVG file, besides its characters */
	/* Pixels in filters */
	PRICE_FUNCTION = 10000,     /* to make a table for a component */
	PRICE_FILTER = 10,          /* for most filters, */
	PRICE_WEIGHT = 1,           /* for each weight of a matrix, */
	PRICE_OCTAVE = 35,          /* for each octave of noise, */
	PRICE_LIGHT = 90,           /* and for a light */
};

/* Pay for something. Returns whether there is something left after it. */
static inline int
spend(Work *left, uint64_t price)
PROMISE(needs(object(left, sizeof(Work))) writes(*left) gives(returned ? *left > 0 : *left == 0))
{
	*left = price < *left ? *left - price : 0;
	return *left > 0;
}

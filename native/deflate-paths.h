/* The best choice of literals and matches for a small amount of data */
#pragma once
#include "deflate-blocks.h"

enum {
	/* The most bytes: enough for 128 x 128 pixels with alpha */
	PATH_ROOM = 66000,
	/* and the ones that can be read behind them */
	PATH_DATA = PATH_ROOM + 2 * VECTOR,
	PLACE_BITS = 12,
	/* The most matches to choose from at one place, and in all. There is hardly more than one
	 * for each place on average. */
	PATH_OPTIONS = 6, ALL_OPTIONS = 2 * PATH_ROOM,
	/* A match of so many bytes is always taken. */
	REACH = 64,
};

/* A match, or a literal if the distance is 0 */
typedef struct {
	uint16_t distance;
	uint8_t length;                /* minus SHORTEST */
	uint8_t symbol;                /* for the distance */
} Step;

typedef struct {
	Step steps[PATH_ROOM];         /* the choice for each place, if the path gets there */
	Step options[ALL_OPTIONS + PATH_OPTIONS];
	uint8_t counts[PATH_ROOM];     /* options at each place */
	/* The price of everything from here on. No match goes further than the last ones. */
	uint32_t best[PATH_ROOM + LONGEST + 4];
	/* The low bits of the place where the same three or four bytes were seen last, plus 1, and
	 * of the ones before that. A wrong one does no harm, because the bytes are compared. */
	uint16_t three[1 << PLACE_BITS], four[1 << PLACE_BITS], earlier[1 << 16];
} Paths;

/* The bytes from one place up to another one are the same as those before them by this distance.
 * A match has to be such a copy, or the file is wrong. The proofs look at any place. */
anything(any_copied);
#define COPIES(data, from, to, distance) whichever(any_copied, 1 << 30, (size_t) any_copied < (from) || (size_t) any_copied >= (to) || \
	(data)[any_copied] == (data)[any_copied - (distance)])

/* Choose steps from 0 to n. The data has rows with one byte and then pixels of `unit` bytes.
 * `uses` tells about how often each symbol is needed: the numbers of the last round but one. */
void find_path(Paths *p, const uint8_t *data, size_t n, unsigned unit, size_t row, Uses *uses)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && n >= 1 && n <= PATH_ROOM && unit >= 1 && unit <= 4 && row >= 1 && row <= 1 << 16)
	needs(object(uses, sizeof(Uses)))
	writes(whole(p), *uses)
);

/* How many bytes a step takes */
static inline size_t
step_length(const Step *s)
{
	return s->distance ? s->length + SHORTEST : 1;
}

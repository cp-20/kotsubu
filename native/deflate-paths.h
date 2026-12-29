/* The best choice of literals and matches for a small amount of data */
#pragma once
#include "deflate-blocks.h"
#include "lines.h"

enum {
	/* The most bytes: enough for 128 x 128 pixels with alpha */
	PATH_ROOM = 66000,
	/* and the ones that can be read behind them */
	PATH_DATA = PATH_ROOM + 2 * VECTOR,
	PLACE_BITS = 12,
	/* The most matches to choose from at one place, and in all. There is hardly more than one
	 * for each place on average. */
	PATH_OPTIONS = 6, ALL_OPTIONS = 2 * PATH_ROOM, MOST_OPTIONS = ALL_OPTIONS + PATH_OPTIONS,
	/* choose_steps() can load what is behind the options of a place. */
	OPTION_ROOM = MOST_OPTIONS + 8,
	BEST_ROOM = PATH_ROOM + LONGEST + 4,
	/* A match of so many bytes is always taken, and if it has to be quick, one of so many. */
	REACH = 64, QUICK_REACH = 16,
};

/* A match, or a literal if the distance is 0 */
typedef struct {
	uint16_t distance;
	uint8_t length;                /* minus SHORTEST */
	uint8_t symbol;                /* for the distance */
} Step;

/* The low bits of the place where the same three or four bytes were seen last, plus 1, and
 * of the ones before that. A wrong one does no harm, because the bytes are compared. */
typedef struct {
	uint16_t three[1 << PLACE_BITS], four[1 << PLACE_BITS], earlier[1 << 16];
} Seen;

/* Each of these has memory of its own. */
typedef struct Paths {
	int quick;                     /* less time for a bit more bytes */
	Step *steps;                   /* PATH_ROOM: the choice for each place, if the path gets there */
	Step *options;                 /* OPTION_ROOM */
	uint8_t *counts;               /* PATH_ROOM: options at each place */
	/* BEST_ROOM: the price of everything from here on. No match goes further than the last ones. */
	uint32_t *best;
	Seen *seen;
	only_proof(uint32_t *before;)  /* PATH_ROOM + 1: the options in front of each place, or NOT_AN_END inside of a long match */
} Paths;

/* In promises */
#define STEPS(p) object((p)->steps, PATH_ROOM * sizeof(Step))
#define OPTIONS(p) (object((p)->options, OPTION_ROOM * sizeof(Step)) && object((p)->counts, PATH_ROOM) && object((p)->before, 4 * (PATH_ROOM + 1)))
#define PATHS(p) (STEPS(p) && OPTIONS(p) && object((p)->best, 4 * BEST_ROOM) && object((p)->seen, sizeof(Seen)))
#define NEW_PATHS(p) whole((p)->steps), whole((p)->options), whole((p)->counts), whole((p)->before), whole((p)->best), whole((p)->seen)

/* Returns 0 if there is no memory. */
int make_paths(Paths *p)
PROMISE(
	needs(object(p, sizeof(Paths)))
	writes(*p, heap)
	gives(!returned || PATHS(p))
);
void free_paths(Paths *p)
PROMISE(
	needs(object(p, sizeof(Paths)) && OWNED(p->steps) && OWNED(p->options) && OWNED(p->counts) && OWNED(p->best) && OWNED(p->seen) && OWNED(p->before))
	writes(heap)
	frees(p->steps, p->options, p->counts, p->best, p->seen, p->before)
);

/* Arguments and facts only for the proofs */
#ifdef CBMC
#define LISTED(...) , __VA_ARGS__
#else
#define LISTED(...)
#endif

/* The bytes from one place up to another one are the same as those before them by this distance.
 * A match has to be such a copy, or the file is wrong. The proofs look at any place. */
anything(any_copied);
#define COPIES(data, from, to, distance) whichever(any_copied, 1 << 30, (size_t) any_copied < (from) || (size_t) any_copied >= (to) || \
	(data)[any_copied] == (data)[any_copied - (distance)])
/* The vector has the 16 bytes from this place on. The proofs look at one of them. */
#define HAS_BYTES(v, data, i) whichever(any_copied, 1 << 30, (size_t) any_copied < (i) || (size_t) any_copied >= (i) + VECTOR || \
	LANE(v, (size_t) any_copied - (i)) == (data)[any_copied])
#define LANE(v, n) ((n) < 4 ? LANE_4(v, 0, n) : (n) < 8 ? LANE_4(v, 4, (n) - 4) : (n) < 12 ? LANE_4(v, 8, (n) - 8) : LANE_4(v, 12, (n) - 12))
#define LANE_4(v, i, n) ((n) == 0 ? (v).b[i] : (n) == 1 ? (v).b[(i) + 1] : (n) == 2 ? (v).b[(i) + 2] : (v).b[(i) + 3])

/* The most places that the data can have, with what is in front of it */
#define MOST_PLACES (1 << 18)
/* This step from byte i ends at `end` or before, and is a copy of something from `oldest` on if it is a match. */
#define STEP_RIGHT(s, i, data, oldest, end) ((s).distance == 0 || ((s).distance <= (i) - (oldest) && (s).distance <= 1 << 15 && (i) + SHORTEST + (s).length <= (end) && \
	COPIES(data, i, (i) + SHORTEST + (s).length, (s).distance)))
anything(any_step);
/* The steps of n bytes, the first of which is byte `from` */
#define STEPS_RIGHT(steps, data, from, oldest, n) whichever(any_step, (int) (n), STEP_RIGHT((steps)[any_step], (from) + (size_t) any_step, data, oldest, (from) + (n)))

/* Choose steps from 0 to n. The data has rows with one byte and then pixels of `unit` bytes.
 * `uses` tells about how often each symbol is needed: the numbers of the last round but one. */
void find_path(Paths *p, const uint8_t *data, size_t n, unsigned unit, size_t row, Uses *uses)
PROMISE(
	needs(object(p, sizeof(Paths)) && PATHS(p) && object(data, PATH_DATA) && n >= 1 && n <= PATH_ROOM && unit >= 1 && unit <= 4 && row >= 1 && row <= 1 << 16)
	needs(object(uses, sizeof(Uses)))
	writes(NEW_PATHS(p), *uses)
	gives(STEPS_RIGHT(p->steps, data, 0, 0, n))
);

/* Forget all places. */
void forget_places(Paths *p)
PROMISE(needs(object(p, sizeof(Paths)) && object(p->seen, sizeof(Seen))) writes(whole(p->seen)));

/* The same for the bytes from `from` to `to` of more data, which is no longer than PATH_ROOM either. Matches can start at
 * `oldest` or later, also in the parts before. If `known`, `uses` tells what to expect. Returns at how many places there was a search. */
size_t find_part(Paths *p, const uint8_t *data, size_t from, size_t to, size_t oldest, unsigned unit, size_t row, Uses *uses, int known)
PROMISE(
	needs(object(p, sizeof(Paths)) && PATHS(p) && to <= MOST_PLACES && object(data, to + 2 * VECTOR) && oldest <= from && from < to && to - from <= PATH_ROOM)
	needs(unit >= 1 && unit <= 4 && row >= 1 && row <= 1 << 16 && object(uses, sizeof(Uses)))
	writes(NEW_PATHS(p), *uses)
	gives(STEPS_RIGHT(p->steps, data, from, oldest, to - from))
);

/* How many bytes a step takes */
static inline size_t
step_length(const Step *s)
{
	return s->distance ? s->length + SHORTEST : 1;
}

/* Blocks of frames that refer to others */
#pragma once
#include "frame.h"

/* How a vector is found: it's one of the most likely ones, or one of the next ones in
 * their order, or it belongs to the movement of the whole frame, or it's new. */
enum { NEAREST, NEXT, GLOBAL, NEW };
/* What changes a prediction with one vector: nothing, those of the blocks above and on
 * the left, or a transformation that follows from their vectors */
enum { STRAIGHT, OVERLAPPED, WARPED };
/* How two predictions are combined: with their mean, by the time from their frames, with
 * a mask that has an edge, or with one that depends on their difference. The last two are
 * for one that is mixed with a prediction from the pixels around it, and the first of
 * these also has an edge. */
enum { MEAN, BY_TIME, EDGE, DIFFERENCE, INNER_EDGE, INNER };
/* Predictions from the pixels around a block in the order of the last ones */
enum { INNER_DC, INNER_V, INNER_H, INNER_SMOOTH };
/* Flags of a block for the ones after it */
enum {
	/* Has it the usual references, new vectors, the ones of the whole frame? */
	USUAL = 1, HAS_NEW = 2, IS_GLOBAL = 4,
	/* Are two predictions combined with a mask, or with their mean? */
	HAS_MASK = 8, IS_EVEN = 16,
	/* Has it the segment of the frame before? */
	OLD_SEGMENT = 32,
};

/* How many numbers there are from one row to the next one: in pairs and masks, in copies of
 * pixels with everything that filters need around a block, and in small predictions */
enum { MOST_WIDE = 128, EDGES = 144, OTHERS = 80 };

struct Room {
	int16_t pairs[2][128 * MOST_WIDE];
	/* A reference can be twice as large. */
	int16_t rows[(2 * 128 + 8) * MOST_WIDE];
	uint16_t edges[136 * EDGES], other[64 * OTHERS];
	/* For luma, how much of 64 the first prediction counts */
	uint8_t mask[128 * MOST_WIDE];
	Odds odds;
};

/* Vectors, or pairs of them, for a block in the order of their probability */
typedef struct {
	Vector list[8][2];
	int weights[8];
	int count;
	/* The ones for the movement of the whole frame */
	Vector global[2];
	/* What the odds depend on */
	int near_new, near_global, near_any;
} Candidates;

/* Section 7.10.2. The references of the block have to be known. */
void find_candidates(const Decoder *d, const Tile *t, const Block *b, Candidates *c);
/* Section 7.10.3: is there a block above or on the left that also refers to others? */
int has_overlap(const Decoder *d, const Block *b);

/* The centers of blocks around with the same reference, and where their vectors lead to */
typedef struct {
	int list[8][4];
	/* Those with a vector that isn't too different, and all of them */
	int count, seen;
} Samples;

/* Section 7.10.4. Returns how many there are. */
int find_samples(const Decoder *d, const Tile *t, const Block *b, Samples *s);
/* Section 7.11.3.8: a transformation that fits to these vectors */
void find_warp(Block *b, const Samples *s);
/* The four numbers of section 7.11.3.6, and if they are small enough */
int find_shear(const int32_t *warp, int *shear);
/* Section 7.9: vectors at all places, from the ones that the references have */
void find_flows(Decoder *d);

/* The motion of the unit above a block or on its left, and of one that belongs to no other
 * frame if there is nothing in the tile */
const Motion *motion_above(const Decoder *d, const Block *b);
const Motion *motion_left(const Decoder *d, const Block *b);

/* Section 5.11.18, up to the skip flag: segment, and the usual references. Returns 0 or 422. */
int read_later_start(Decoder *d, Tile *t, Block *b);
/* Is it predicted from other frames? */
int read_inter(Decoder *d, Tile *t, const Block *b);
/* Section 5.11.23, and then everything about these predictions. Returns 0 or 422. */
int read_later_block(Decoder *d, Tile *t, Block *b);

/* Has a reference another size than the frame? */
static inline int
is_scaled(const Decoder *d, int reference)
{
	return d->scales[reference][0] != 1 << 14 || d->scales[reference][1] != 1 << 14;
}

/* Wedges exist for blocks with 8 to 32 pixels. */
static inline int
has_wedges(const Block *b)
{
	return smaller(b->lw, b->lh) > 0 && larger(b->lw, b->lh) < 4;
}

/* Find the blocks of a sequential scan at several places at once.
 *
 * Every code starts where the one before it ends. So a processor has to wait
 * for one lookup before it can start the next, although it could do several of
 * them at once. Reading at several places of the data keeps it busy. These
 * lanes start at guessed places. They read something wrong first, but soon come
 * to the start of a block, and are right from there on. What a lane has found
 * is only used from a block on that the lane in front of it has also come to.
 * So the result is the same as from reading one code after the other.
 *
 * This only finds where blocks start, and their first coefficients. Everything
 * that is unusual or wrong is left to the reader of single codes.
 *
 * What the lanes find goes to the memory that lanes_place() gives them. Where to
 * is always a number, not an address. It depends on the data and on guesses, so
 * it can be wrong. Whatever uses such a number first limits it to the memory
 * that there is. */
#pragma once
#include "jpeg-steps.h"

/* ---- The state ---- */

enum {
	DATA_ROOM = 1 << 16,           /* bytes in which all places are */
	DATA_MARGIN = 512,             /* more than a turn reads */
	FETCHED = 64,                  /* bytes that are copied at once */
	LANE_OVERLAP = 1024,
	/* the largest part of the data for a lane at first */
	LANE_BYTES = (DATA_ROOM - DATA_MARGIN - LANE_OVERLAP - FETCHED) / LANES,
	LANE_BLOCKS = 4096,            /* the most blocks that it can find */
	LIST_ROOM = 256,               /* The kernel writes numbers of other kinds behind those of blocks. */
	SLOT = 128,                    /* bytes for the values of a block */
	IN_SLOT = 64 * SLOT - 1,       /* the bits of a lane that tell where to put a value */
	SLOT_BLOCKS = 1024,            /* the most blocks of a lane that have them */
	LEAST_NUMBERS = LANES * (SLOT_BLOCKS + LIST_ROOM) + LIST_ROOM,
	MOST_NUMBERS = LANES * (LANE_BLOCKS + LIST_ROOM) + LIST_ROOM,
	MOST_PIECES = 4 * LANES,
	MOST_MARKS = 512,
	MOST_SPANS = MOST_MARKS + MOST_PIECES,
	PIECE_CUTS = 64,               /* the most restart markers in a piece */
	MCU_BLOCKS = 10,
	/* Even the shortest codes need less. This ends what makes no progress. */
	MOST_TURNS = 4096,
	NONE = -1,
};

/* These only decide how fast it is. The test has small files, so it takes other
 * numbers. */
typedef struct {
	int blocks, bytes, interval;   /* The lanes are not worth it for less of a scan, or between restart markers, */
	int short_blocks[2];           /* or for shorter blocks, with narrow and wide tables: bytes of eight of them, */
	int long_blocks;               /* or for longer ones with 4 x 4 samples: bytes of one */
	int loss;                      /* This much ends them, see lanes_loss(). */
	uint32_t least, share;         /* bytes to find any MCUs, and to give a lane a part of what another one has */
	uint32_t first, most;          /* bytes for a lane, up to LANE_BYTES */
	uint32_t list, marks, cuts;    /* up to those above */
	int pieces;
} LaneLimits;
#ifndef LANE_LIMITS
static const LaneLimits lane_limits = {
	.blocks = 4096, .bytes = 16384, .interval = 64, .short_blocks = { 9, 22 }, .long_blocks = 40, .loss = 7700000, .least = 1024, .share = 2048, .first = 1024, .most = LANE_BYTES,
	.list = LANE_BLOCKS, .marks = MOST_MARKS, .cuts = PIECE_CUTS, .pieces = MOST_PIECES,
};
#else
static LaneLimits lane_limits;
#endif

/* The data is read in pieces, by one of the lanes each. It has a list with its
 * number at the start of each block. Bits are counted from the start of the
 * data in memory. */
typedef struct {
	uint32_t list;                 /* where its list starts, see lane_lists */
	uint32_t n;                    /* the last block, which isn't complete */
	uint32_t stop;                 /* the bit of the next restart marker, or the end */
	uint32_t first, limit;         /* where this and the next piece start */
	int sure;                      /* that was no guess */
	int found;                     /* the one before has come to one of its blocks */
	int met;                       /* it has come to this block of the next one, or NONE */
	uint32_t seen, other;          /* compared blocks of this and the next one */
	uint32_t mark;                 /* the next restart marker */
	uint32_t cuts, cut[PIECE_CUTS]; /* blocks behind restart markers */
	int before, next;              /* the pieces on both sides, or NONE */
} LanePiece;

/* MCUs one behind the other. There is one more number behind them. */
typedef struct {
	uint32_t list;
	int left;
	int restart;                   /* there is a marker in front of them */
} Span;

typedef struct { uint32_t first, then; } LaneTables;

/* All readers share these, but only during a call. At constant addresses, V8
 * has less to check. */
static struct {
	/* For each part of an MCU, which codes and which pair of tables it has. A
	 * part has four bits here. */
	uint8_t dc[16], ac[16], tables[16];
	uint32_t parts;                /* blocks of an MCU */
	uint32_t flat;                 /* Blocks with at most so many bits only need their first coefficient. */
	int values;                    /* bytes for the values of a block, or 0 if they aren't needed */
	uint8_t last;                  /* the last coefficient that matters */
	uint32_t room;                 /* numbers in all lists */
	size_t first;                  /* where the data starts in the file */
	/* This changes with the next MCUs. */
	size_t pos;                    /* what follows the data in the file */
	uint32_t filled;               /* bytes of the data */
	int over;                      /* the marker behind the data was found */
	uint32_t mark[MOST_MARKS + 1]; /* bytes in front of restart markers */
	uint32_t marks;
	uint32_t start;                /* the bit where the next MCU starts */
	int restart;                   /* there is a marker in front of it */
	uint32_t density;              /* bits of a block, but rather too few */
	uint32_t most;                 /* bytes for a lane */
	LanePiece piece[MOST_PIECES];
	int pieces;
	uint32_t active;               /* the lanes that have one, as bits */
	uint32_t lost;                 /* those which can't go on */
	/* What the last MCUs took: rounds, those that had to be repeated, and
	 * rounds of a lane with a value that is in no table */
	uint32_t rounds, repeated, odd;
	Span span[MOST_SPANS];
	int spans;
} lanes;
static int lane_piece[LANES];
/* The numbers now, before the last round, and at the start of a turn. Which
 * ones are too low */
static uint64_t lane_x[LANES], lane_before[LANES], lane_was[LANES];
static uint32_t lane_least[LANES];
/* Where the first block of an MCU belongs in the lists, and where there is no
 * more room for it. From where on there are no values in the slots yet */
static uint32_t lane_to[LANES], lane_room[LANES], lane_clean[LANES];
/* The numbers at the end of each round of a turn */
static uint64_t lane_log[ROUNDS][LANES] __attribute__((aligned(16)));

/* This memory is only there while a scan is read: a list for each lane, and one
 * for lanes that have nothing to do. */
static uint64_t *lane_lists;
/* If there are values, each number in there has a slot. The value of coefficient
 * k of a block is 127 - k bytes behind the start of its slot. What the kernel
 * writes for others behind the last one is at 15 or more. In front of that is
 * what doesn't fit, see large_value(). There is one more slot at both ends. */
static uint8_t *lane_slots;
/* The tables for up to two pairs of codes, and the codes of the scan. Behind narrow
 * tables is how much first coefficients change, see first_changes(). */
static uint32_t *lane_steps;
static const Codes *lane_codes;

/* By the kind and the number of a block: the addresses of the tables for the
 * first lookup of a round and the others, and the bits that a round sets at its
 * end. The first lookup of a block can start with none of its coefficients. */
static LaneTables lane_tables[4 * 64] __attribute__((aligned(16)));
static uint64_t lane_masks[4 * 64 + 1] __attribute__((aligned(16)));
static uint8_t lane_part[64];
/* For each pair of codes, by the next bits: a code of another coefficient. It has its
 * length, from bit 4 on the size of the value, and from bit 8 on how many zeros are in
 * front of that. Zero is for longer codes and the end of a block. */
enum { SINGLE_BITS = 10, AT_SIZE = 4, AT_RUN = 8 };
static uint16_t lane_single[2][1 << SINGLE_BITS];
/* The data ends at DATA_ROOM. Loading a word at any place needs some more. */
static uint8_t lane_bytes[DATA_ROOM + 16] __attribute__((aligned(16)));
#define FIRST_PLACE (DATA_ROOM * 8u - 1 - AHEAD)
#define PLACE_MASK (DATA_ROOM * 8u - 1)

/* In promises: what has been read of a file with so many bytes. A marker isn't at
 * its start. */
#define LANE_DATA(size) (lanes.first <= lanes.pos && lanes.pos <= (size) && (!lanes.over || lanes.pos > lanes.first))
/* The memory of the lanes, */
#define LANE_LISTS (lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS && object(lane_lists, sizeof(uint64_t) * lanes.room))
#define LANE_SLOTS (!lanes.values || object(lane_slots, SLOT * (lanes.room + 2)))
#define LANE_STEPS object(lane_steps, STEPS_BYTES(!!lanes.values))
#define LANE_CODES object(lane_codes, MOST_CODES * sizeof(Codes))
/* and what is true about the numbers that aren't limited where they are used.
 * A lane writes only from here on, up to LIST_ROOM numbers. */
#define LANE_FITS(i) (lane_to[i] <= lanes.room - LIST_ROOM)
#define LANES_FIT (LANE_FITS(0) && LANE_FITS(1) && LANE_FITS(2) && LANE_FITS(3))
/* Any number in the lists, whether it's outside of the room for a lane that writes from `to` on, and of
 * those for all lanes. Then a round doesn't change it. */
#define ANY_NUMBER ((uint32_t) any_number < lanes.room ? (uint32_t) any_number : 0)
#define THE_NUMBER lane_lists[ANY_NUMBER]
/* Reading values only takes PLAIN from numbers. */
#define PLAIN_ONLY(was) (!((THE_NUMBER ^ was(THE_NUMBER)) & ~HALF_AT(PLAIN, lanes.values)))
/* The room of the lane that the program follows is apart from those of the others. */
#define ROOM_APART(k) ((k) == IS_FOLLOWED || (lane_to[k] - lane_to[IS_FOLLOWED] >= LIST_ROOM && lane_to[IS_FOLLOWED] - lane_to[k] >= LIST_ROOM))
#define ROOMS_APART (!LANE_FOLLOWED || (ROOM_APART(0) && ROOM_APART(1) && ROOM_APART(2) && ROOM_APART(3)))
#define OUTSIDE(to) (ANY_NUMBER - (to) >= LIST_ROOM)
#define OUTSIDE_ALL (OUTSIDE(lane_to[0]) && OUTSIDE(lane_to[1]) && OUTSIDE(lane_to[2]) && OUTSIDE(lane_to[3]))
#define STAYS_OUTSIDE(to) (!OUTSIDE(to) || THE_NUMBER == before(THE_NUMBER))
#define STAYS_OUTSIDE_ALL (!OUTSIDE_ALL || THE_NUMBER == before(THE_NUMBER))
#define STAYED_OUTSIDE_ALL (!OUTSIDE_ALL || THE_NUMBER == entered(THE_NUMBER))
#define LANE_NUMBERS (lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && lanes.density >= 1 && lanes.marks <= MOST_MARKS && \
	lanes.filled <= DATA_ROOM - DATA_MARGIN)
/* Each lane has its own part of the lists. One that rests only writes behind all of them. So no lane
 * writes over what another one has found. */
#define LANE_MOST (lanes.values ? (uint32_t) SLOT_BLOCKS : (uint32_t) LANE_BLOCKS)
#define LIST_FROM(i) ((uint32_t) (i) * (LANE_MOST + LIST_ROOM))
#define LIST_FULL(i) (LIST_FROM(i) + LANE_MOST - ROUNDS - 2)
#define LANE_ROOMS (lanes.room == LIST_FROM(LANES) + LIST_ROOM && PARTS_FOLLOW)
/* The first block of each MCU is the first part of it, and so on. */
#define PARTS_FOLLOW every(n, 64, lane_part[n] <= n && lane_part[n] < MCU_BLOCKS && lane_part[lane_part[n] & 63] == lane_part[n])
#define LANE_ACTIVE(i) (lanes.active >> (i) & 1)
#define OWN_PIECE(i) lanes.piece[lane_piece[i] & (MOST_PIECES - 1)]
/* Where its next number goes */
#define NEXT_PLACE(i) (OWN_PIECE(i).list + OWN_PIECE(i).n)
#define LANE_RESTS(i) (!LANE_ACTIVE(i) && lane_to[i] == lanes.room - LIST_ROOM)
/* The list of its piece is there, and has at most `more` blocks too many. */
#define PIECE_FITS(i, more) (LANE_ACTIVE(i) && lane_piece[i] >= 0 && lane_piece[i] < lanes.pieces && OWN_PIECE(i).list >= LIST_FROM(i) && \
	OWN_PIECE(i).list <= LIST_FULL(i) && OWN_PIECE(i).n <= LIST_FULL(i) + (more) - OWN_PIECE(i).list)
#define LANE_OWNS(i) (lane_room[i] == LIST_FULL(i) && (LANE_RESTS(i) || (LANE_ACTIVE(i) && lane_piece[i] >= 0 && lane_piece[i] < lanes.pieces && \
	OWN_PIECE(i).list >= LIST_FROM(i) && OWN_PIECE(i).list <= lane_to[i] && lane_to[i] <= LIST_FULL(i))))
/* Its piece can have come to the end of the list. */
#define LANE_NEAR(i, more) (lane_room[i] == LIST_FULL(i) && (LANE_RESTS(i) || (PIECE_FITS(i, more) && OWN_PIECE(i).list <= lane_to[i] && lane_to[i] <= LIST_FULL(i) + (more))))
#define OTHERS_OWN(i) (LANE_ROOMS && lanes.pieces >= LANES && lanes.pieces <= MOST_PIECES && ((i) == 0 || LANE_OWNS(0)) && ((i) == 1 || LANE_OWNS(1)) && ((i) == 2 || LANE_OWNS(2)) && ((i) == 3 || LANE_OWNS(3)))
#define LANES_OWN OTHERS_OWN(NONE)
/* What a lane has found stays: what is in front of its room, before and after. Nobody writes into the parts of others. */
#define IN_PART(i) (ANY_NUMBER >= LIST_FROM(i) && ANY_NUMBER < LIST_FROM((i) + 1))
/* Only this can change it. */
#define STAYS_UNLESS(...) ((__VA_ARGS__) || THE_NUMBER == before(THE_NUMBER))
#define LANE_FOUND_STAYS(i) (!IN_PART(i) || ANY_NUMBER >= before(lane_to[i]) || ANY_NUMBER >= lane_to[i] || THE_NUMBER == before(THE_NUMBER))
#define FOUND_STAYS (LANE_FOUND_STAYS(0) && LANE_FOUND_STAYS(1) && LANE_FOUND_STAYS(2) && LANE_FOUND_STAYS(3))
/* In a loop over the lanes with an event: lanes that still have one have only gone on. */
#define FOUND_YET(i, events) (!IN_PART(i) || ANY_NUMBER >= entered(lane_to[i]) || (!((events) >> (i) & 1) && ANY_NUMBER >= lane_to[i]) || THE_NUMBER == entered(THE_NUMBER))
#define ALL_FOUND_YET(events) (FOUND_YET(0, events) && FOUND_YET(1, events) && FOUND_YET(2, events) && FOUND_YET(3, events))
/* Lane i has the event, and the others stay where they are. */
#define ROOM_STAYS(i, k) ((i) == (k) || (lane_to[k] == before(lane_to[k]) && lane_x[k] == before(lane_x[k])))
#define ROOMS_STAY(i) (ROOM_STAYS(i, 0) && ROOM_STAYS(i, 1) && ROOM_STAYS(i, 2) && ROOM_STAYS(i, 3))
#define ROOM_YET(events, k) (!((events) >> (k) & 1) || lane_to[k] == entered(lane_to[k]))
#define ROOMS_YET(events) (ROOM_YET(events, 0) && ROOM_YET(events, 1) && ROOM_YET(events, 2) && ROOM_YET(events, 3))
/* The bytes of all tables */
#define STEPS_BYTES(wide) ((sizeof(uint32_t) * 8 * TABLE << 2 * (wide)) + ((wide) ? 0 : sizeof(int16_t) * 2 * TABLE))
/* All variables above, and what only the promises know */
#define LANE_STATICS whole(&lanes), whole(lane_piece), whole(lane_x), whole(lane_before), whole(lane_was), whole(lane_least), whole(lane_to), \
	whole(lane_room), whole(lane_clean), whole(lane_log), pointer(lane_lists), pointer(lane_slots), pointer(lane_steps), pointer(lane_codes), \
	whole(lane_tables), whole(lane_masks), whole(lane_part), whole(lane_single), whole(lane_bytes), LANE_SEEN, SAID_ROUNDS, SAID_TABLES, SAID_TURN

/* Where a lane is that reads one code after the other: its next bits, as many as there were from the bit `loaded` on, the
 * number of the first of them, and how many coefficients of the block are left */
typedef struct {
	uint64_t bits;
	uint32_t bit, left, loaded;
} Singles;

#ifdef CBMC
#include "proofs/memory/lane-squares.h"
#else
#define SAYS_IF(...) ((void) 0)
#define SAYS_NEXT_ROUND(...) ((void) 0)
#define SAID_HERE(...) ((void) 0)
#define SAYS_CODES_AT(...) ((void) 0)
#define SAYS_AGAIN(...) ((void) 0)
#define SAYS_REPEATED(...) ((void) 0)
#define SAYS_LEFT(...) ((void) 0)
#define SAYS_NOBODY() ((void) 0)
#define SAYS_NOT_HERE() ((void) 0)
#define SAYS_ROUND(...) ((void) 0)
#define SAYS_NEXT_TURN(...) ((void) 0)
#define SAYS_TAKEN(...) ((void) 0)
#define SAYS_CONTINUES(...) ((void) 0)
#define SAYS_OVER(...) ((void) 0)
#define SAYS_GOES_ON(...) ((void) 0)
#define SAYS_BEGAN(...) ((void) 0)
#define SAYS_RESTS(...) ((void) 0)
#define SAYS_ALL_DONE(...) ((void) 0)
#define SAYS_UNSURE() ((void) 0)
#define SAYS_BUILT(...) ((void) 0)
#define SAYS_SINGLED(...) ((void) 0)
#define KNOW_SLOT(...) ((void) 0)
#define SAYS_UNBUILT(...) ((void) 0)
#define SAYS_ONES(...) ((void) 0)
#define SAYS_TABLES(...) ((void) 0)
#endif

/* A loop over the lanes. It's as fast as without one. */
#ifdef CBMC
#define EACH_LANE(...) EACH_LANE_KEEPS(1, ##__VA_ARGS__)
/* This is also true in front of each lane, and at the end. */
#define EACH_LANE_KEEPS(condition, ...) for (int i = 0; i < LANES; i++) LOOP( \
	writes(i, ##__VA_ARGS__) \
	keeps(i >= 0 && i <= LANES && LANES_FIT) \
	keeps(condition) \
	lessens(LANES - i) \
)
#else
#define EACH_LANE_KEEPS(condition, ...) EACH_LANE()
#define EACH_LANE(...) _Pragma("clang loop unroll(full)") for (int i = 0; i < LANES; i++)
#endif

/* The most blocks that a lane has room for, and that it finds */
INLINE uint32_t
lanes_blocks(void)
{
	return lanes.values ? SLOT_BLOCKS : LANE_BLOCKS;
}

INLINE uint32_t
lanes_list(void)
{
	const uint32_t room = lanes_blocks();
	return room < lane_limits.list ? room : lane_limits.list;
}

/* Where the list of a lane starts */
INLINE uint32_t
list_start(int i)
{
	return i * (lanes_blocks() + LIST_ROOM);
}

/* How much of some memory is in front of the first multiple of SLOT. Lists,
 * slots and tables start there. */
INLINE size_t
to_slot(const uint8_t *memory)
PROMISE(writes() gives(returned < SLOT))
{
	return -(uintptr_t) memory & (SLOT - 1);
}

/* One of the numbers in the lists, and its slot. That is always one which
 * exists. */
INLINE uint64_t *
number_at(uint32_t at)
{
	return &lane_lists[at < lanes.room ? at : 0];
}

INLINE uint8_t *
slot_at(uint32_t at)
{
	return lane_slots + ((at < lanes.room ? at : 0) + 1) * SLOT;
}

/* Where a lane can write its next numbers: here, if it's possible */
INLINE uint32_t
room_at(uint32_t at)
{
	const uint32_t last = lanes.room - LIST_ROOM;
	return at < last ? at : last;
}

/* Pieces, and how a lane sees its own one */
INLINE LanePiece *
lanes_piece(int k)
{
	return &lanes.piece[k & (MOST_PIECES - 1)];
}

INLINE LanePiece *
piece_of(int i)
{
	return lanes_piece(lane_piece[i]);
}

/* The codes of a part of an MCU, and one of its tables */
INLINE const Codes *
dc_of(int part)
{
	return &lane_codes[lanes.dc[part & 15] & (MOST_CODES - 1)];
}

INLINE const Codes *
ac_of(int part)
{
	return &lane_codes[lanes.ac[part & 15] & (MOST_CODES - 1)];
}

INLINE uint32_t *
steps_of(int part, int kind)
{
	const int wide = !!lanes.values;
	return lane_steps + ENTRIES(((lanes.tables[part & 15] & 1) * 4 + kind) * TABLE);
}

INLINE int16_t *
changes_of(int part)
{
	return (int16_t *) (lane_steps + 8 * TABLE) + (lanes.tables[part & 15] & 1) * TABLE;
}

/* The lower half of a lane's number, as it is with narrow tables, and its parts.
 * See jpeg-steps.h. */
INLINE uint32_t
low_of(uint64_t x)
{
	return (uint32_t) x << (lanes.values ? AT_LEFT : 0);
}

INLINE uint32_t
left_of(uint64_t x)
{
	return LEFT_OF(low_of(x));
}

INLINE uint32_t
block_of(uint64_t x)
{
	return BLOCK_OF(low_of(x));
}

INLINE uint32_t
kind_of(uint64_t x)
{
	return KIND_OF(low_of(x));
}

INLINE uint32_t
index_of(uint64_t x)
{
	return INDEX_OF(low_of(x));
}

/* The other way round: such a lower half for a number */
INLINE uint64_t
from_low(uint32_t low)
{
	return low >> (lanes.values ? AT_LEFT : 0);
}

/* All bits of the room for shifts */
INLINE uint64_t
lane_shifts(void)
{
	return lanes.values ? ((uint64_t) 1 << WIDE_PLACE) - ((uint64_t) 1 << WIDE_ROOM) : (1 << AT_LEFT) - 1;
}

/* With values, the sum of first coefficients, where it is in the number */
INLINE uint32_t
sum_of(uint64_t x)
{
	return lanes.values ? (uint32_t) x >> WIDE_SUM << WIDE_SUM : 0;
}

INLINE uint32_t
place_of(uint64_t x)
{
	return lanes.values ? x >> WIDE_PLACE : x >> AT_PLACE & PLACE_MASK;
}

INLINE uint64_t
at_place(uint32_t place)
{
	return (uint64_t) place << (lanes.values ? WIDE_PLACE : AT_PLACE);
}

INLINE uint64_t
lane_at(uint32_t bit, int part, uint64_t sum)
{
	return at_place((FIRST_PLACE - bit) & PLACE_MASK) | lane_shifts() | sum_of(sum) | from_low(PLAIN | (uint32_t) part << AT_BLOCK | LEFT_MASK);
}

INLINE uint32_t
bit_of(uint64_t x)
{
	return FIRST_PLACE - place_of(x);
}

/* Where block n of a piece starts */
INLINE uint32_t
block_bit(const LanePiece *a, uint32_t n)
{
	return bit_of(*number_at(a->list + n));
}

INLINE uint64_t
load_place(uint32_t place)
{
	return eight_bytes(lane_bytes + ((place & PLACE_MASK) >> 3));
}

/* At least 57 bits from this one on. Proof: values; known-bytes; tables */
INLINE uint64_t
lane_bits(uint32_t bit)
PROMISE(writes() gives(!(returned & ((1 << (bit & 7)) - 1))) tells(bit > LANE_TOP - 64 || !((returned ^ LANE_WINDOW(LANE_TOP - 64 - (int) bit)) >> 7)))
{
	return ~eight_bytes(lane_bytes + ((DATA_ROOM - 8 - (bit >> 3)) & (DATA_ROOM - 1))) << (bit & 7);
}

/* The bit in front of a restart marker, or the end of the data behind the last
 * one */
INLINE uint32_t
mark_bit(uint32_t k)
{
	return 8 * (k < lanes.marks && k < MOST_MARKS ? lanes.mark[k] : lanes.filled);
}

/* The block behind one of the restart markers in a piece */
INLINE uint32_t
cut_at(const LanePiece *a, uint32_t c)
{
	return c < a->cuts && c < PIECE_CUTS ? a->cut[c] : ~0u;
}

/* ---- The data ---- */

/* Copy 64 bytes in reverse order, with all bits inverted. Returns how many of them are
 * in front of the first 0xff, or 64. Meaning: values */
INLINE int
fetch_group(uint8_t *out, const uint8_t *from)
PROMISE(
	needs(object(out, FETCHED) && object(from, FETCHED))
	writes(bytes(out, FETCHED))
	gives(returned >= 0 && returned <= FETCHED)
	SCAN_MEANS(
		gives(SCAN_COPIED_ANY(out, from, FETCHED, 0xff, (uint32_t) returned))
		gives(returned == FETCHED || (from[returned] == 0xff && !out[FETCHED - 1 - returned]))
	)
)
{
	const vec ones = SPLAT8(-1), reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
	const vec a = wasm_v128_load(from), b = wasm_v128_load(from + 16), c = wasm_v128_load(from + 32), d = wasm_v128_load(from + 48);
	wasm_v128_store(out + 48, pick(wasm_v128_xor(a, ones), reverse));
	wasm_v128_store(out + 32, pick(wasm_v128_xor(b, ones), reverse));
	wasm_v128_store(out + 16, pick(wasm_v128_xor(c, ones), reverse));
	wasm_v128_store(out, pick(wasm_v128_xor(d, ones), reverse));
	/* Most groups have none. */
	const vec most = wasm_u8x16_max(wasm_u8x16_max(a, b), wasm_u8x16_max(c, d));
	if (__builtin_expect(!wasm_v128_any_true(wasm_i8x16_eq(most, ones)), 1))
		return FETCHED;
#define FOUND(v) ((uint64_t) (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_eq(v, ones)))
	const uint64_t found = FOUND(a) | FOUND(b) << 16 | FOUND(c) << 32 | FOUND(d) << 48;
#undef FOUND
	return found ? __builtin_ctzll(found) : FETCHED;
}

/* The same for the group at data[pos], which goes in front of bytes[out]. What stands there stays, and the program doesn't move. Meaning: z3 */
INLINE int
copy_in_front(uint8_t *bytes, uint32_t out, const uint8_t *data, size_t pos, size_t size)
PROMISE(
	needs(object(bytes, DATA_ROOM + 16) && out >= FETCHED && out <= DATA_ROOM && object(data, size) && pos <= size && size - pos > FETCHED)
	writes(whole(bytes))
	gives(returned >= 0 && returned <= FETCHED)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_OUT(out) && SCAN_HOLDS_ALL(bytes))
		gives(SCAN_HOLDS_ALL(bytes))
		gives(SCAN_COPIED_ANY(bytes + out - FETCHED, data + pos, FETCHED, 0xff, (uint32_t) returned))
		gives(returned == FETCHED || (data[pos + returned] == 0xff && !bytes[out - 1 - returned]))
	)
)
{
	(void) size;
	return fetch_group(bytes + out - FETCHED, data + pos);
}

/* Copy the next group in front of bytes[*out], up to the first 0xff. Returns whether there is one. That one is
 * already in front of the others, in case it belongs to the data. Meaning: z3; separate */
INLINE int
take_group(uint8_t *bytes, uint32_t *out, const uint8_t *data, size_t *pos, size_t size)
PROMISE(
	needs(object(bytes, DATA_ROOM + 16) && object(out, sizeof(*out)) && *out >= FETCHED && *out <= DATA_ROOM)
	needs(object(data, size) && object(pos, sizeof(*pos)) && *pos <= size && size - *pos > FETCHED)
	writes(whole(bytes), *out, *pos)
	gives(returned >= 0 && returned <= 1 && *pos - before(*pos) == before(*out) - *out && (returned ? *pos - before(*pos) < FETCHED : *pos - before(*pos) == FETCHED))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *pos && said_scan.status == SCAN_READING) && SCAN_OUT(*out) && SCAN_HOLDS_ALL(bytes))
		writes(SCAN_READS)
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *pos && said_scan.status == SCAN_READING) && SCAN_OUT(*out) && SCAN_HOLDS_ALL(bytes))
		gives(said_scan.status == before(said_scan.status) && (!returned || (data[*pos] == 0xff && !bytes[*out - 1])))
	)
)
{
	const int n = copy_in_front(bytes, *out, data, *pos, size);
	jpeg_says_run(data, size, n);
	*pos += n;
	*out -= n;
	return n != FETCHED;
}

/* Fetch whole groups, and what follows each 0xff in them, up to a marker or until there are fewer than `low`
 * bytes of room. Meaning: z3 */
INLINE void
fetch_groups(uint32_t *out, uint32_t low, const uint8_t *data, size_t *pos, size_t size)
PROMISE(
	needs(object(out, sizeof(*out)) && *out <= DATA_ROOM && low >= DATA_MARGIN + FETCHED && low <= DATA_ROOM && *out >= low - FETCHED)
	needs(object(data, size) && object(pos, sizeof(*pos)) && *pos <= size)
	writes(whole(lane_bytes), *out, *pos)
	gives(*pos >= before(*pos) && *pos <= size && *out >= low - FETCHED && *out <= before(*out))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *pos && said_scan.status == SCAN_READING) && SCAN_OUT(*out) && LANES_SAID)
		writes(SCAN_READS ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *pos && said_scan.status == SCAN_READING) && SCAN_OUT(*out) && LANES_SAID)
		gives(said_scan.status == before(said_scan.status))
	)
)
{
	while (*out >= low && size - *pos > FETCHED)
	LOOP(
		writes(*out, *pos, whole(lane_bytes) SCAN_ALSO(SCAN_READS ALSO(lanes_say)))
		keeps(*pos >= entered(*pos) && *pos <= size && *out >= low - FETCHED && *out <= entered(*out))
		SCAN_MEANS(
			keeps(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *pos && said_scan.status == SCAN_READING) && SCAN_OUT(*out) && LANES_SAID)
			keeps(said_scan.status == entered(said_scan.status))
		)
		lessens(size - *pos)
	)
	{
		if (__builtin_expect(!take_group(lane_bytes, out, data, pos, size), 1))
			continue;
		/* A zero behind 0xff isn't a part of the data. Anything else there is a marker. */
		if (data[*pos + 1])
			break;
		jpeg_says_end(data, size, *pos + 1);
		*pos += 2;
		--*out;
	}
}

/* Put a byte of the file in front of lane_bytes[out]. It isn't 0xff. Meaning: z3 */
INLINE void
fetch_byte(const uint8_t *data, size_t pos, size_t size, uint32_t out)
PROMISE(
	needs(object(data, size) && pos < size && data[pos] != 0xff && out >= 1 && out <= DATA_ROOM)
	writes(whole(lane_bytes))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos && said_scan.status == SCAN_READING) && SCAN_OUT(out) && LANES_SAID)
		writes(SCAN_READS ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos + 1 && said_scan.status == SCAN_READING) && SCAN_OUT(out - 1) && LANES_SAID)
		gives(said_scan.status == before(said_scan.status))
	)
)
{
	jpeg_says_run(data, size, 1);
	lane_bytes[out - 1] = ~data[pos];
}

/* The same for the 0xff at `pos`, which belongs to the data because the next byte that isn't one is zero. Meaning: z3 */
INLINE void
fetch_ff(const uint8_t *data, size_t pos, size_t next, size_t size, uint32_t out)
PROMISE(
	needs(object(data, size) && pos < next && next < size && !data[next] && out >= 1 && out <= DATA_ROOM)
	writes(whole(lane_bytes))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos && said_scan.status == SCAN_READING) && SCAN_OUT(out) && LANES_SAID)
		needs(SCAN_ONLY_FF(data, pos, next))
		writes(SCAN_READS ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == next + 1 && said_scan.status == SCAN_READING) && SCAN_OUT(out - 1) && LANES_SAID)
		gives(before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG)
	)
)
{
	(void) pos;
	jpeg_says_end(data, size, next);
	lane_bytes[out - 1] = 0;
}

/* List a restart marker, which has its code at `next` and so many bytes in front of it. Meaning: z3 */
INLINE void
list_mark(const uint8_t *data, size_t pos, size_t next, size_t size, uint32_t filled)
PROMISE(
	needs(object(data, size) && pos < next && next < size && (data[next] & 0xf8) == 0xd0 && lanes.marks < lane_limits.marks && filled <= DATA_ROOM)
	writes(lanes.marks, bytes(lanes.mark, sizeof(lanes.mark)))
	gives(lanes.marks <= lane_limits.marks)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos && said_scan.status == SCAN_READING) && SCAN_ONLY_FF(data, pos, next))
		needs(SCAN_KNOWN(SCAN_FILLED == filled) && LANES_SAID)
		writes(said_scan.at, said_scan.first, said_scan.marks, said_scan.marked, said_scan.status ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == next + 1 && said_scan.status == SCAN_READING))
		gives(lanes.marks == before(lanes.marks) + 1 && SCAN_KNOWN(said_scan.marks == before(said_scan.marks) + 1))
		gives(LANES_SAID)
		gives(before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG)
	)
)
{
	(void) pos;
	jpeg_says_end(data, size, next);
	jpeg_says_segment(data, size);
	lanes.mark[lanes.marks++] = filled;
}

/* The marker with its code at `next` ends the data. Meaning: z3 */
INLINE void
end_data(const uint8_t *data, size_t pos, size_t next, size_t size)
PROMISE(
	needs(object(data, size) && pos < next && next < size && data[next] && data[next] != 0xff && (data[next] & 0xf8) != 0xd0)
	writes(lanes.over)
	gives(lanes.over == 1)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos && said_scan.status == SCAN_READING) && SCAN_ONLY_FF(data, pos, next) && LANES_SAID)
		writes(said_scan.at, said_scan.status ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == next && said_scan.status == SCAN_OVER) && LANES_SAID)
		gives(before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG)
	)
)
{
	(void) pos;
	jpeg_says_end(data, size, next);
	jpeg_says_segment(data, size);
	lanes.over = 1;
}

/* The bytes and markers in memory stay where they are, counted from the end. Meaning: z3 */
INLINE void
start_fetching(void)
PROMISE(
	needs(lanes.filled <= DATA_ROOM)
	writes()
	SCAN_MEANS(
		needs(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		writes(said_gone ALSO(lanes_say))
		gives(said_gone == SCAN_GONE(lanes.filled) && LANES_SAID)
	)
)
{
	jpeg_says_gone(lanes.filled);
}

/* The data in memory begins at lane_bytes[out] now, and what follows is at `pos`. Meaning: z3 */
INLINE void
end_fetching(size_t pos, uint32_t out)
PROMISE(
	needs(out >= 16 && out <= DATA_ROOM)
	writes(lanes.pos, lanes.filled, whole(lane_bytes) ALSO(lanes_say))
	gives(lanes.pos == pos && lanes.filled == DATA_ROOM - out)
	SCAN_MEANS(
		needs(SCAN_OUT(out) && LANES_SAID)
		gives(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
	)
)
{
	lanes.pos = pos;
	lanes.filled = DATA_ROOM - out;
	/* What follows is no code. */
	memset(lane_bytes + out - 16, 0, 16);
}

/* Fetch more of the data, until there are this many bytes, or up to a marker
 * that isn't a restart marker. Each restart marker that it passes gets into the
 * list, and none leaves it here. Meaning: closed-tables */
STEP void
lanes_fetch(const uint8_t *data, size_t size, uint32_t enough)
PROMISE(
	needs(object(data, size) && LANE_DATA(size) && LANE_NUMBERS && enough <= DATA_ROOM - DATA_MARGIN - FETCHED)
	writes(lanes.pos, lanes.filled, lanes.over, lanes.marks, whole(lane_bytes), bytes(lanes.mark, sizeof(lanes.mark)))
	gives(LANE_NUMBERS && LANE_DATA(size))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == lanes.pos && said_scan.status == (lanes.over ? SCAN_OVER : SCAN_READING)))
		needs(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		writes(said_scan, said_gone ALSO(lanes_say))
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == lanes.pos && said_scan.status == (lanes.over ? SCAN_OVER : SCAN_READING)))
		gives(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		gives(before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG)
		gives(SCAN_KNOWN(said_scan.passed - lanes.filled == before(said_scan.passed) - before(lanes.filled)))
		gives(SCAN_KNOWN(lanes.marks - before(lanes.marks) == said_scan.marks - before(said_scan.marks)))
		gives(lanes.over || lanes.filled > enough || lanes.marks >= lane_limits.marks || SCAN_ONLY_FF(data, lanes.pos, size))
	)
)
{
	const uint32_t low = DATA_ROOM - enough;
	uint32_t out = DATA_ROOM - lanes.filled;
	size_t pos = lanes.pos;
	start_fetching();
	while (!lanes.over && out >= low && pos < size)
	LOOP(
		writes(out, pos, lanes.over, lanes.marks, whole(lane_bytes), bytes(lanes.mark, sizeof(lanes.mark)) SCAN_ALSO(said_scan ALSO(lanes_say)))
		keeps(lanes.first <= pos && pos <= size && (!lanes.over || pos > lanes.first) && out >= DATA_MARGIN && out <= DATA_ROOM && lanes.marks <= MOST_MARKS)
		SCAN_MEANS(
			keeps(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == pos && said_scan.status == (lanes.over ? SCAN_OVER : SCAN_READING)) && SCAN_OUT(out) && LANES_SAID)
			keeps(entered(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG)
			keeps(SCAN_KNOWN(lanes.marks - entered(lanes.marks) == said_scan.marks - entered(said_scan.marks)))
		)
		lessens(size - pos)
	)
	{
		fetch_groups(&out, low, data, &pos, size);
		if (out < low || pos == size)
			break;
		if (data[pos] != 0xff) {
			fetch_byte(data, pos++, size, out--);
			continue;
		}
		/* Any number of 0xff can precede a marker. */
		const size_t next = behind_fill(data, pos + 1, size);
		if (next == size)
			break;
		if (!data[next])
			fetch_ff(data, pos, next, size, out--);
		else if ((data[next] & 0xf8) == 0xd0) {
			if (lanes.marks >= lane_limits.marks)
				break;
			list_mark(data, pos, next, size, DATA_ROOM - out);
		}
		else {
			end_data(data, pos, next, size);
			pos = next;
			break;
		}
		pos = next + 1;
	}
	end_fetching(pos, out);
}

/* ---- The kernel ---- */

/* The word of a lane, with its next bit at AHEAD. Proof: values; known-bytes; tables */
INLINE uint64_t
lane_word(uint32_t place)
PROMISE(needs(place <= PLACE_MASK + 15) writes() tells(place < 8 || place > PLACE_MASK || !((returned << 8 ^ ~LANE_WINDOW(place - 8)) >> 8)))
{
#if __has_feature(address_sanitizer)
	return __builtin_rotateright64(eight_bytes(lane_bytes + (place >> 3)), place & 7);
#else
	uint64_t w;
	uint32_t k;
	__asm__(GET "%[p]\n" TEE "%[k]\ni32.const 3\ni32.shr_u\ni64.load %[data]:p2align=0\n" GET "%[k]\ni32.const 7\ni32.and\ni64.extend_i32_u\ni64.rotr\n" SET "%[w]\n"
		: [w] "=r"(w), [k] "=&r"(k) : [p] "r"(place), [data] "i"(lane_bytes));
	return w;
#endif
}

/* The next bits of a word, as the number of an entry */
INLINE uint32_t
seen_in(uint64_t w)
{
	return w >> (AHEAD + 1 - WINDOW) & (TABLE - 1);
}

/* A number for a list. Without a sum, its upper quarter has the next bits, which are
 * those of a first coefficient. */
enum { AT_SEEN = 48 };
INLINE uint64_t
listed(uint64_t x)
{
	return lanes.values ? x : x | (uint64_t) seen_in(lane_word(place_of(x))) << AT_SEEN;
}

/* Where a lookup writes its values. They end with the one of the next
 * coefficient. */
INLINE uint8_t *
values_at(int i, uint64_t x)
{
	return lane_slots + (lane_to[i] + 1) * SLOT + (x & IN_SLOT) - (SHOWN - 1);
}

/* ---- Single codes ---- */

/* Remember what doesn't fit of a value that has more than eight bits. It belongs
 * here in its slot, and to the block with this number. The number in the list
 * tells that there are such values. The first byte of the slot is how many. Then come
 * their coefficients, and the upper halves of the values. */
INLINE void
large_value(uint8_t *at, uint32_t number, int value)
{
	uint8_t *const slot = slot_at(number);
	uint64_t *const item = number_at(number);
	const int n = *item & from_low(PLAIN) ? 0 : *slot;
	*item &= ~from_low(PLAIN);
	*slot = n + 1;
	if (n < MOST_LARGE) {
		slot[1 + n] = SLOT - 1 - (at - slot);
		slot[1 + MOST_LARGE + n] = value >> 8;
	}
}

/* Read the next code of a block that a lane is in. `to` is where block 0 is in
 * the lists if values are needed, otherwise NONE. Returns 0 if there is no code,
 * or if the block has too many coefficients. Proof: open-steps; values; z3; object-bits 9; separate; cases WIDE_TABLE; parts 3 */
static int
lane_step(uint64_t *lane, int part, uint32_t to)
PROMISE(
	needs(object(lane, sizeof(*lane)) && LANE_CODES && LANE_LISTS && LANE_SLOTS && (to == (uint32_t) NONE || (lanes.values && to <= lanes.room - LIST_ROOM)) && ONE_LANES_WIDTH)
	needs(!said_here || (BLOCK_KNOWN && said_part == (part & 15) && said_x == *lane && X_BLOCK(*lane, LANES_WIDE) == said_block && PART_KNOWN(LANES_WIDE) && PLACE_KNOWN(LANES_WIDE)))
	writes(*lane; to != (uint32_t) NONE: whole(lane_lists), whole(lane_slots); said_here: SAID_STEPS, said.first, said_x ALSO(place_say))
	gives(!said_here || !returned || (said_x == *lane && PLACE_KNOWN(LANES_WIDE)))
	gives(returned || *lane == before(*lane))
	gives(!said_here || !returned || X_KIND(*lane, LANES_WIDE) != 0 || FRESH_BLOCK(*lane, LANES_WIDE))
	gives(STAYS_UNLESS(ANY_NUMBER - to < 64))
	gives(PLAIN_ONLY(before))
)
{
	const Codes *const ac = ac_of(part);
	const int wide = !!lanes.values;
	uint64_t x = *lane;
	switch (kind_of(x)) {
	case 0: {
		const uint64_t bits = lane_bits(bit_of(x));
		SAID_HERE(says_code(dc_of(part)));
		const unsigned e = long_dc(dc_of(part), bits);
		if (!e)
			return 0;
		SAID_HERE(if (SAID_RUNNING) says_lane_first());
		x -= both_steps(first_change(difference(e, bits), wide), new_step(0, e & 63, 1, KIND, wide));
		break;
	}
	case 3:
		x -= new_step(0, LATER, 0, -2 * KIND, wide);
		break;
	case 2:
		/* Go back to the start of the code. */
		x += at_place(ones_of(ac)) - from_low(KIND);
		__attribute__((fallthrough));
	default: {
		SAID_HERE(says_code(ac));
		const uint32_t e = slow_code(ac, lane_bits(bit_of(x)), 0);
		if (!e)
			return 0;
		SAID_HERE(says_lane_step());
		if (STEP_OF(e) != STEP_END) {
			x -= new_step(0, e & 63, -STEP_OF(e), 0, wide);
			const uint32_t low = WIDE_LOW(x);
			if (to != (uint32_t) NONE && LEFT_OF(low) >= 63) {
				const uint32_t number = to + BLOCK_OF(low);
				uint8_t *const at = slot_at(number) + LEFT_OF(low) + 1;
				*at = VALUE_OF(e);
				if (VALUE_OF(e) != (int8_t) VALUE_OF(e))
					large_value(at, number, VALUE_OF(e));
				/* A lookup can have left a size here. */
				memset(at + 1, 0, (-STEP_OF(e) - 1) & 15);
			}
		}
		else
			x -= new_step(0, e & 63, 0, NEXT_BLOCK - KIND, wide);
	}
	}
	const int left = left_of(x);
	if (left < 63)
		return 0;
	if (left == 63)
		x += from_low(NEXT_BLOCK) - from_low(KIND);
	SAID_HERE(says_mask((int) index_of(x), LANES_WIDE));
	*lane = x | lane_masks[index_of(x)];
	SAID_HERE(says_x(*lane));
	return 1;
}

/* Make the table for single codes. Proof: open-steps; z3 */
INLINE void
single_codes(uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << SINGLE_BITS) && object(c, sizeof(*c)))
	writes(bytes(t, sizeof(*t) << SINGLE_BITS))
	gives(SINGLE_RIGHT(t, c))
)
{
	known(int, ready, CODES_READY(c));
	known(int, right, ready && HAS_LENGTH(c, any_next, any_length) ? any_length <= SINGLE_BITS ? SINGLE_SAYS(ANY_SYMBOL(c), any_length) : 0 : -1);
	known(int, place, (uint16_t) any_next >> (16 - SINGLE_BITS));
	memset(t, 0, sizeof(*t) << SINGLE_BITS);
	int at = 1 << SINGLE_BITS;
	uint8_t k = 0;
	for (int n = 1; n <= SINGLE_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << SINGLE_BITS))
		keeps(n >= 1 && n <= SINGLE_BITS + 1 && at >= 0 && at <= 1 << SINGLE_BITS)
		keeps(LENGTH_NEXT(c, n, k, (1 << SINGLE_BITS) - at, SINGLE_BITS))
		keeps(right < 0 || t[place] == (place < (1 << SINGLE_BITS) - at ? right : 0))
		lessens(SINGLE_BITS + 1 - n)
	)
		for (int i = 0; i < c->counts[n] && at >= 1 << (SINGLE_BITS - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << SINGLE_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << SINGLE_BITS)
			keeps(COMES_NEXT(c, n, i, k, (1 << SINGLE_BITS) - at, SINGLE_BITS))
			keeps(right < 0 || t[place] == (place < (1 << SINGLE_BITS) - at ? right : 0))
			lessens(c->counts[n] - i)
		)
		{
			const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, all = 1 << (SINGLE_BITS - n), from = (1 << SINGLE_BITS) - at;
			at -= all;
			if (!size && run < 15)
				continue;
			for (int j = 0; j < all; j++)
			LOOP(
				writes(j, bytes(t, sizeof(*t) << SINGLE_BITS))
				keeps(j >= 0 && j <= all)
				keeps(right < 0 || t[place] == (place < from + j ? right : 0))
				lessens(all - j)
			)
				t[from + j] = run << AT_RUN | size << AT_SIZE | n;
		}
}

/* Describe the write even if the slot contains bytes of an earlier
 * attempt. Only the marker in the list makes the count of high bytes
 * meaningful. A count over MOST_LARGE asks for a fresh decode. */
anything(any_lane_byte);
#define WATCH_SLOT ((uint32_t) any_lane_byte & (SLOT - 1))
#define SLOT_OFFSET(number) ((((number) < lanes.room ? (number) : 0) + 1) * SLOT)
#define LOOK_SLOT(number, k) lane_slots[SLOT_OFFSET(number) + (k)]
#define HIGH_PLAIN ((uint64_t) PLAIN >> AT_LEFT)
#define HIGH_COUNT(old, number) (old(lane_lists[number]) & HIGH_PLAIN ? 0u : (uint32_t) old(LOOK_SLOT(number, 0)))
#define HIGH_CHANGE(value) ((value) != (int8_t) (value))
#define HIGH_BYTE(k, count, pos, value, fallback) ((k) == 0 ? (uint8_t) ((count) + 1) : \
	(count) < MOST_LARGE && (k) == 1 + (count) ? (uint8_t) (SLOT - 1 - (pos)) : \
	(count) < MOST_LARGE && (k) == 1 + MOST_LARGE + (count) ? (uint8_t) ((value) >> 8) : (fallback))
#define LOW_POS(left, passed) (64u + (left) - (passed))
#define LOW_BYTE(old, k, value) ((k) == LOW_POS(left, passed) ? (uint8_t) (value) : \
	(k) >= 48 + left && (k) <= 63 + left ? 0 : old(LOOK_SLOT(number, k)))
#define HIGH_OR_LOW(old, k, value) (HIGH_CHANGE(value) ? HIGH_BYTE(k, HIGH_COUNT(old, number), LOW_POS(left, passed), value, \
	LOW_BYTE(old, k, value)) : LOW_BYTE(old, k, value))
#define WROTE_SLOT(old, value) (lane_lists[number] == (old(lane_lists[number]) & (HIGH_CHANGE(value) ? ~HIGH_PLAIN : ~0ull)) && \
	LOOK_SLOT(ANY_NUMBER, WATCH_SLOT) == (ANY_NUMBER == number ? HIGH_OR_LOW(old, WATCH_SLOT, value) : old(LOOK_SLOT(ANY_NUMBER, WATCH_SLOT))))
#define LANE_LEVEL(bits, size) EXTENDED(EXTRA(bits, 0, size), size)

/* Write the value of a code, which passes so many of the coefficients that are left. Its bits are the highest ones of `bits`.
 * Proof: z3; separate */
INLINE void
lane_value(uint32_t number, uint32_t left, uint32_t passed, uint64_t bits, int size)
PROMISE(
	needs(lanes.values && LANE_LISTS && LANE_SLOTS && passed >= 1 && passed <= left && left <= 64 && size >= 0 && size <= 15 && number < lanes.room)
	writes(whole(lane_lists), whole(lane_slots))
	gives(ANY_NUMBER == number || THE_NUMBER == before(THE_NUMBER))
	gives(PLAIN_ONLY(before))
	gives(WROTE_SLOT(before, LANE_LEVEL(bits, size)))
)
{
	/* The ones that it passes are zero. */
	uint8_t *const last = slot_at(number) + 63 + left, *const at = last + 1 - passed;
	const int value = extend(bits >> 1 >> (63 - size), size);
	memset(last - 15, 0, 16);
	*at = value;
	if (__builtin_expect(value != (int8_t) value, 0))
		large_value(at, number, value);
}

/* Read the next code of a block if it's short. table: the one for its part. number: where the values of the block go.
 * Returns 0 if the code isn't in the table, or if it has more coefficients than there are left.
 * Proof: any-tables; values; z3; separate; cases WIDE_TABLE */
INLINE int
lane_single_code(Singles *s, int part, int table, uint32_t number, int wide)
PROMISE(
	needs(object(s, sizeof(*s)) && ONE_WIDTH && wide == !!lanes.values && LANE_LISTS && LANE_SLOTS && s->left >= 1 && s->left <= 64 && number < lanes.room)
	needs(table == (lanes.tables[part & 15] & 1))
	needs(!said_here || (LANE_CODES && said_part == (part & 15) && SINGLES_ARE(*s) && PART_KNOWN(wide) && SINGLES_AHEAD(wide)))
	writes(*s; wide: whole(lane_lists), whole(lane_slots); said_here: SAID_STEPS, whole(&said_singles) ALSO(place_say) ALSO(singles_say))
	gives(returned == 0 || returned == 1)
	gives(returned ? s->left < before(s->left) : s->left == before(s->left))
	gives(!said_here || (SINGLES_ARE(*s) && SINGLES_AHEAD(wide)))
	gives(ANY_NUMBER == number || THE_NUMBER == before(THE_NUMBER))
	gives(PLAIN_ONLY(before))
)
{
	const uint16_t *const single = lane_single[table];
	(void) part;
	if (__builtin_expect(s->bit - s->loaded > 57 - SINGLE_BITS - MOST_AC, 0))
		s->bits = lane_bits(s->loaded = s->bit);
	SAID_HERE(says_singles(s->bits, s->bit, s->left, s->loaded); says_code(ac_of(part)); says_lane_single(single, ac_of(part)));
	const uint32_t e = single[s->bits >> (64 - SINGLE_BITS)], passed = (e >> AT_RUN) + 1, size = e >> AT_SIZE & 15, n = e & 15;
	if (!e || passed > s->left)
		return 0;
	SAID_HERE(says_lane_step());
	if (wide)
		lane_value(number, s->left, passed, s->bits << n, size);
	s->left -= passed;
	s->bit += n + size;
	s->bits <<= n + size;
	SAID_HERE(says_singles(s->bits, s->bit, s->left, s->loaded));
	return 1;
}

/* Pass the last coefficients of a block one by one, as far as their codes are short.
 * With that, a block with all of them is complete. Proof: values; closed-tables; separate; cases WIDE_TABLE */
INLINE uint64_t
lane_singles(uint32_t to, uint64_t x, int wide)
PROMISE(
	needs(ONE_WIDTH && wide == !!lanes.values && LANE_LISTS && LANE_SLOTS && to <= lanes.room - LIST_ROOM)
	needs(!said_here || (LANE_CODES && BLOCK_KNOWN && said_x == x && PART_KNOWN(wide) && PLACE_KNOWN(wide)))
	writes(wide: whole(lane_lists), whole(lane_slots); said_here: SAID_STEPS, said_x, whole(&said_singles) ALSO(place_say) ALSO(singles_say) ALSO(fits_say))
	gives(!said_here || (said_x == returned && PLACE_KNOWN(wide)))
	gives(STAYS_OUTSIDE(to))
	gives(PLAIN_ONLY(before))
)
{
	if (kind_of(x) != 1 || left_of(x) < 64)
		return x;
	const int part = lane_part[block_of(x)], table = lanes.tables[part & 15] & 1;
	const uint32_t start = bit_of(x), open = left_of(x) - 63;
	Singles s = { lane_bits(start), start, open, start };
	SAID_HERE(says_singles_at(x, start, s.bits, wide));
	for (int more = 1; more && s.left;)
	LOOP(
		writes(more, s; wide: whole(lane_lists), whole(lane_slots); said_here: SAID_STEPS, whole(&said_singles) ALSO(place_say) ALSO(singles_say))
		keeps((more == 0 || more == 1) && s.left <= open)
		keeps((!OUTSIDE(to) || THE_NUMBER == entered(THE_NUMBER)) && PLAIN_ONLY(entered))
		keeps(!said_here || (SINGLES_ARE(s) && SINGLES_AHEAD(wide)))
		lessens(s.left + more)
	)
		more = lane_single_code(&s, part, table, to + block_of(x), wide);
	const uint64_t next = x - (at_place(s.bit - start) + from_low((open - s.left) << AT_LEFT)) + (s.left ? 0 : from_low(NEXT_BLOCK) - from_low(KIND));
	SAID_HERE(says_singles_end(x, start, next, wide));
	return next;
}

/* Repeat a round that went beyond the end of a block, up to there. x: the lane in
 * front of this round. There is no code for the end of a block with all
 * coefficients. So the tables can already have taken what follows for one of its
 * codes. Proof: closed-tables; separate; cases WIDE_TABLE */
INLINE uint64_t
lane_full(int i, uint64_t x, int wide)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_WIDTH && wide == !!lanes.values && LANE_FITS(i) && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES)
	needs(!said_here || (BLOCK_KNOWN && said_x == x && said_block == X_BLOCK(x, wide) && PART_KNOWN(wide) && PLACE_KNOWN(wide)))
	writes(lanes.lost; wide: whole(lane_lists), whole(lane_slots); said_here: SAID_STEPS, said.first, said_x, whole(&said_singles) ALSO(place_say) ALSO(singles_say) ALSO(fits_say))
	gives(lanes.lost == before(lanes.lost) || (lanes.lost == (before(lanes.lost) | 1u << i) && X_BLOCK(returned, wide) == X_BLOCK(x, wide)))
	gives(!said_here || (lanes.lost >> i & 1) || (said_x == returned && X_BLOCK(returned, wide) != said_block && PLACE_KNOWN(wide)))
	gives(STAYS_OUTSIDE(lane_to[i]))
	gives(PLAIN_ONLY(before))
)
{
	const uint32_t block = block_of(x);
	x = lane_singles(lane_to[i], x, wide);
	for (int codes = 0; __builtin_expect(block_of(x) == block, 0); codes++)
	LOOP(
		writes(codes, x, lanes.lost; wide: whole(lane_lists); wide: whole(lane_slots); said_here: SAID_STEPS, said.first, said_x, whole(&said_singles) ALSO(place_say) ALSO(singles_say) ALSO(fits_say))
		keeps(codes >= 0 && codes <= 3 * 64 && lanes.lost == entered(lanes.lost))
		keeps((!OUTSIDE(lane_to[i]) || THE_NUMBER == entered(THE_NUMBER)) && PLAIN_ONLY(entered))
		keeps(!said_here || (said_x == x && PLACE_KNOWN(wide)))
		lessens(3 * 64 - codes)
	)
	{
		/* Each coefficient takes up to three steps. */
		if (codes == 3 * 64 || !lane_step(&x, lane_part[block], wide ? lane_to[i] : NONE)) {
			lanes.lost |= 1u << i;
			break;
		}
		x = lane_singles(lane_to[i], x, wide);
	}
	return x;
}

/* Whether a lane went beyond the end of its block. Proof: any-tables; z3; separate; cases WIDE_TABLE */
INLINE int
lane_went_beyond(int i)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_LANES_WIDTH && LANE_LISTS)
	needs(!LANE_FOLLOWED || (ROUND_LOOKED(LANES_WIDE) && !LANE_LOST(IS_FOLLOWED)))
	writes()
	gives(returned == 0 || returned == 1)
	gives(!LANE_FOLLOWED || i != said_lane || (returned ? said_left < (int) OPEN : ROUND_REPEATED(LANES_WIDE)))
)
{
	return !(left_of(lane_x[i]) & OPEN);
}

/* Repeat the round of the first lane of `full`. Returns the others. Proof: any-tables; z3; separate; cases WIDE_TABLE; parts 3 */
INLINE uint32_t
lane_repeats(uint32_t full)
PROMISE(
	needs(full >= 1 && full < 1 << LANES && LANES_FIT && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES && ONE_LANES_WIDTH)
	needs(!LANE_FOLLOWED || (CODES_KNOWN(LANES_WIDE) && (full >> IS_FOLLOWED & 1 ? ROUND_LOOKED(LANES_WIDE) && !LANE_LOST(IS_FOLLOWED) : ROUND_REPEATED(LANES_WIDE))))
	writes(lanes.lost, said_here, SAID_PLACE HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say); lanes.values: whole(lane_lists), whole(lane_slots); LANE_FOLLOWED: SAID_STEPS, said.first)
	gives(returned == (full & (full - 1)))
	gives(!LANE_FOLLOWED || (returned >> IS_FOLLOWED & 1 ? ROUND_LOOKED(LANES_WIDE) && !LANE_LOST(IS_FOLLOWED) : ROUND_REPEATED(LANES_WIDE)))
	gives(STAYS_OUTSIDE(lane_to[__builtin_ctz(full)]))
)
{
	const int i = __builtin_ctz(full);
	SAYS_AGAIN(i);
	SAYS_CODES_AT(i, lane_before[i], LANES_WIDE);
	lane_x[i] = lanes.values ? lane_full(i, lane_before[i], 1) : lane_full(i, lane_before[i], 0);
	return full & (full - 1);
}

/* The end of a round for one lane, also if it was repeated. Proof: any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
lane_listed_again(int i, int round)
PROMISE(
	needs(i >= 0 && i < LANES && round >= 0 && round < ROUNDS && LANES_FIT && LANE_LISTS && ONE_LANES_WIDTH)
	needs(!LANE_FOLLOWED || (CODES_KNOWN(LANES_WIDE) && FOLLOWED(i, ROUND_ENDED, ROUND_REPEATED(LANES_WIDE))))
	needs(!LANE_FOLLOWED || said_round == round + (i > said_lane))
	needs(ROOMS_APART)
	writes(said_round HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say), whole(lane_lists), whole(lane_log); i == said_lane: SAID_STEPS, said_from, whole(&said_item))
	gives(FOLLOWED(i + 1, ROUND_ENDED, ROUND_REPEATED(LANES_WIDE)))
	gives(!LANE_FOLLOWED || said_round == round + (i >= said_lane))
	gives(STAYS_OUTSIDE(lane_to[i]))
)
{
	known(int, wide, LANES_WIDE);
	uint64_t x = lane_x[i];
	SAYS_REPEATED(i, X_BLOCK(lane_before[i], wide), X_ONES(lane_before[i], wide), x);
	SAYS_ROUND(i, round + 1);
	lane_log[round][i] = x;
	x |= lane_masks[index_of(x)];
	lane_x[i] = x;
	*number_at(lane_to[i] + index_of(x)) = listed(x);
}

/* Finish the round where a turn has stopped. Proof: closed-tables; separate */
STEP void
lanes_full(int round)
PROMISE(
	needs(round >= 0 && round < ROUNDS && LANES_FIT && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES)
	needs(!LANE_FOLLOWED || (CODES_KNOWN(LANES_WIDE) && ROUND_LOOKED(LANES_WIDE) && said_round == round && !LANE_LOST(IS_FOLLOWED)))
	needs(ROOMS_APART)
	writes(lanes.lost, lanes.repeated, said_round, said_here, SAID_PLACE HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say), whole(lane_log), whole(lane_lists);
		lanes.values: whole(lane_slots); LANE_FOLLOWED: SAID_STEPS, said.first, said_from, whole(&said_item))
	gives(!LANE_FOLLOWED || (said_round == round + 1 && ROUND_ENDED))
	gives(STAYS_OUTSIDE_ALL)
)
{
	lanes.repeated++;
	uint32_t full = 0;
	EACH_LANE_KEEPS(full < 1u << i && FOLLOWED(i, full >> IS_FOLLOWED & 1 || ROUND_REPEATED(LANES_WIDE), 1), full)
		full |= (uint32_t) lane_went_beyond(i) << i;
	while (full)
	LOOP(
		writes(full, lanes.lost, said_here, SAID_PLACE HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say); lanes.values: whole(lane_lists); lanes.values: whole(lane_slots); LANE_FOLLOWED: SAID_STEPS, said.first)
		keeps(full < 1 << LANES && STAYED_OUTSIDE_ALL)
		keeps(!LANE_FOLLOWED || (full >> IS_FOLLOWED & 1 ? ROUND_LOOKED(LANES_WIDE) && !LANE_LOST(IS_FOLLOWED) : ROUND_REPEATED(LANES_WIDE)))
		lessens(full)
	)
		full = lane_repeats(full);
	EACH_LANE_KEEPS(STAYED_OUTSIDE_ALL && FOLLOWED(i, ROUND_ENDED && said_round == round + 1, ROUND_REPEATED(LANES_WIDE) && said_round == round),
		said_round HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say), whole(lane_log), whole(lane_lists); LANE_FOLLOWED: SAID_STEPS, said_from, whole(&said_item))
		lane_listed_again(i, round);
}

/* ---- A turn ---- */

/* The rounds of a turn, for all lanes. In each, a lane loads a word and looks up
 * three times. Then its number goes to the list. If a block ended, that is where
 * the next one starts. This stops in the round where one has all of its
 * coefficients, before the numbers go to the list. (V8 makes a loop slower if it
 * calls another function, however rarely.) */
#if __has_feature(address_sanitizer)
/* This is what the assembly does. The tests with sanitizers and the proofs see it.
 *
 * One look-up. Proof: values; any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
lane_look(int i, uint64_t *lane, uint64_t *word, int part, int look, int kind, int wide)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_WIDTH && wide == !!lanes.values && lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS)
	needs(LANE_FITS(i) && LANE_SLOTS && LANE_STEPS && object(lane, sizeof(*lane)) && object(word, sizeof(*word)) && look >= 0 && look < 3 && kind >= 0 && kind < 4)
	needs(i != said_lane || (LANE_CODES && BLOCK_KNOWN && said_part == (part & 15) && ENTRIES_KNOWN(wide)))
	needs(i != said_lane || (said_x == *lane && said_word == *word && said_look == look && kind == (look ? 1 : X_KIND(*lane, wide)) && LOOK_KNOWN(wide)))
	writes(*lane, *word; wide: whole(lane_slots); i == said_lane: SAID_LOOKS, said_x, said_word, said_look ALSO(place_say) ALSO(look_say))
	gives(i != said_lane || (said_x == *lane && said_word == *word && said_look == look + 1 && LOOK_KNOWN(wide)))
)
{
	KNOW_WIDTH();
	const uint64_t x = *lane, w = *word;
	const uint32_t *const t = steps_of(part, kind), *const e = t + ENTRIES(seen_in(w));
	(void) look;
	SAYS_IF(i == said_lane, says_look(t, dc_of(part), ac_of(part), x, w, said_block, look, wide));
	if (wide)
		memcpy(values_at(i, x), e, SHOWN);
	const uint64_t step = step_of(e, wide);
	*lane = x - step;
	*word = w << (step >> (wide ? WIDE_ROOM : 0) & 63);
	SAYS_IF(i == said_lane, says_looked(*lane, *word, look + 1));
}

/* Those of a round. Proof: values; closed-tables; separate; cases WIDE_TABLE */
INLINE uint64_t
lane_looks(int i, uint64_t x, int wide)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_WIDTH && wide == !!lanes.values && lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS)
	needs(LANE_FITS(i) && LANE_SLOTS && LANE_STEPS)
	needs(i != said_lane || (LANE_CODES && BLOCK_KNOWN && said_x == x && said_block == X_BLOCK(x, wide) && ENTRIES_KNOWN(wide) && PLACE_KNOWN(wide)))
	writes(wide: whole(lane_slots); i == said_lane: SAID_LOOKS, said_x, said_word, said_look ALSO(place_say) ALSO(look_say))
	gives(i != said_lane || (said_x == returned && said_look == 3 && LOOK_KNOWN(wide)))
)
{
	KNOW_WIDTH();
	const int part = lane_part[block_of(x)], kind = kind_of(x);
	uint64_t w = lane_word(place_of(x));
	SAYS_IF(i == said_lane, says_word_at(x, w, wide));
	for (int look = 0; look < 3; look++)
	LOOP(
		writes(look, x, w; wide: whole(lane_slots); i == said_lane: SAID_LOOKS, said_x, said_word, said_look ALSO(place_say) ALSO(look_say))
		keeps(look >= 0 && look <= 3 && (look || x == entered(x)))
		keeps(i != said_lane || (said_x == x && said_word == w && said_look == look && LOOK_KNOWN(wide)))
		lessens(3 - look)
	)
		lane_look(i, &x, &w, part, look, look ? 1 : kind, wide);
	return x;
}

/* The look-ups of a round for one lane. Returns how many coefficients are left. Proof: any-tables; z3; object-bits 9; separate; cases WIDE_TABLE; parts 3 */
INLINE uint32_t
lane_round(int i, int wide)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_WIDTH && wide == !!lanes.values && lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS)
	needs(LANES_FIT && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES)
	needs(!LANE_FOLLOWED || (TABLES_KNOWN(wide) && FOLLOWED(i, ROUND_LOOKED(wide), ROUND_BEGINS(wide))))
	writes(said_left HIDDEN(whole(lane_x), whole(lane_before), whole(&said_old)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say); wide: whole(lane_slots); i == said_lane: SAID_LOOKS, SAID_LOOKED)
	gives(FOLLOWED(i + 1, ROUND_LOOKED(wide), ROUND_BEGINS(wide)))
	gives(returned <= 127 && said_left == (i == said_lane ? (int) returned : before(said_left)))
)
{
	KNOW_WIDTH();
	SAYS_IF(i == said_lane, says_round_at(lane_x[i], wide));
	lane_before[i] = lane_x[i];
	lane_x[i] = lane_looks(i, lane_x[i], wide);
	SAYS_LEFT(i, lane_x[i]);
	return left_of(lane_x[i]);
}

/* The end of a round for one lane: its number goes to the list. Proof: any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
lane_listed(int i, int round, int wide)
PROMISE(
	needs(i >= 0 && i < LANES && round >= 0 && round < ROUNDS && ONE_WIDTH && wide == !!lanes.values && LANES_FIT && LANE_LISTS)
	needs(!LANE_FOLLOWED || (TABLES_KNOWN(wide) && FOLLOWED(i, ROUND_BEGINS(wide), ROUND_LOOKED(wide) && said_left >= (int) OPEN)))
	needs(!LANE_FOLLOWED || said_round == round + (i > said_lane))
	needs(ROOMS_APART)
	writes(said_round HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say), whole(lane_lists); wide: whole(lane_log); i == said_lane: said.status, said.at, said.window, said.k, said_from, whole(&said_item))
	gives(FOLLOWED(i + 1, ROUND_BEGINS(wide), ROUND_LOOKED(wide)))
	gives(!LANE_FOLLOWED || said_round == round + (i >= said_lane))
	gives(STAYS_OUTSIDE(lane_to[i]))
)
{
	KNOW_WIDTH();
	if (wide)
		lane_log[round][i] = lane_x[i];
	SAYS_NEXT_ROUND(i, X_BLOCK(lane_before[i], wide), X_ONES(lane_before[i], wide), lane_x[i]);
	SAYS_ROUND(i, round + 1);
	lane_x[i] |= lane_masks[index_of(lane_x[i])];
	lane_lists[lane_to[i] + index_of(lane_x[i])] = listed(lane_x[i]);
}

INLINE int
lanes_rounds(int round, int wide)
{
	for (; round < ROUNDS; round++)
	LOOP(
		writes(round, said_round, said_left HIDDEN(whole(lane_x), whole(lane_before), whole(&said_old)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say), whole(lane_lists);
			wide: whole(lane_log); wide: whole(lane_slots); LANE_FOLLOWED: SAID_LOOKS, SAID_LOOKED, said_from, whole(&said_item))
		keeps(round >= entered(round) && round <= ROUNDS && STAYED_OUTSIDE_ALL)
		keeps(!LANE_FOLLOWED || (ROUND_BEGINS(wide) && said_round == round))
		lessens(ROUNDS - round)
	)
	{
		uint32_t open = OPEN;
		EACH_LANE_KEEPS((open & OPEN) == open && FOLLOWED(i, ROUND_LOOKED(wide) && said_left >= 0 && (!open || said_left & OPEN), ROUND_BEGINS(wide)),
			open, said_left HIDDEN(whole(lane_x), whole(lane_before), whole(&said_old)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say); wide: whole(lane_slots); LANE_FOLLOWED: SAID_LOOKS, SAID_LOOKED)
			open &= lane_round(i, wide);
		if (!open)
			break;
		EACH_LANE_KEEPS(STAYED_OUTSIDE_ALL && FOLLOWED(i, ROUND_BEGINS(wide) && said_round == round + 1, ROUND_LOOKED(wide) && said_round == round && said_left >= (int) OPEN),
			said_round HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say), whole(lane_lists); wide: whole(lane_log); LANE_FOLLOWED: said.status, said.at, said.window, said.k, said_from, whole(&said_item))
			lane_listed(i, round, wide);
	}
	return round;
}

INLINE int
narrow_rounds(int round)
{
	return lanes_rounds(round, 0);
}

INLINE int
wide_rounds(int round)
{
	return lanes_rounds(round, 1);
}
#else
/* V8 adds more instructions to what LLVM makes of C code here than there are
 * without them. All lanes have to go on side by side, too: the processor can't
 * wait for more than one of them. */
/* the word of a lane, with its next bit at AHEAD */
#define WIDE_WORD GET "%[x]\ni64.const %[place]\ni64.shr_u\ni32.wrap_i64\n" TEE "%[k]\ni32.const 3\ni32.shr_u\n" \
	"i64.load %[data]:p2align=0\n" GET "%[k]\ni32.const 7\ni32.and\ni64.extend_i32_u\ni64.rotr\n" SET "%[w]\n"
/* Where the entry for the next lookup is in its table. V8 needs one more
 * instruction if a number has 32 bits before the others are gone. */
#define WIDE_SEEN GET "%[w]\ni64.const %[down]\ni64.shr_u\ni64.const %[window]\ni64.and\ni32.wrap_i64\n"
/* The same with narrow tables. Each lookup waits for the one before, so what counts is how
 * many instructions are in a row. The next bit is the highest one of the word here. So its
 * next bits need no mask, and only a multiplication by the size of an entry. The eight bits
 * in front of it would come to the end of the word, so they are removed. */
#define NARROW_WORD GET "%[x]\ni64.const %[address]\ni64.shr_u\ni32.wrap_i64\ni64.load %[data]:p2align=0\n" \
	GET "%[x]\ni64.const %[place]\ni64.shr_u\ni64.const -8\ni64.or\ni64.rotr\ni64.const -256\ni64.and\n" SET "%[w]\n"
#define NARROW_SEEN GET "%[w]\ni64.const %[down]\ni64.shr_u\ni32.wrap_i64\n"
/* the tables for the first lookup of a round and for the others */
#define LANE_FIRST GET "%[t]\ni32.wrap_i64\n"
#define LANE_THEN GET "%[then]\n"
#define LANE_OTHERS GET "%[t]\ni64.const 32\ni64.shr_u\ni32.wrap_i64\n" SET "%[then]\n"
/* where a number belongs in the list, and what is known about its kind */
#define LANE_INDEX GET "%[x]\ni32.wrap_i64\ni32.const %[index]\ni32.shr_u\ni32.const %[most]\ni32.and\n" SET "%[k]\n"
#define LANE_TABLES GET "%[k]\ni64.load %[tables]\n" SET "%[t]\n"
/* what a round sets at its end */
#define LANE_MASK GET "%[x]\n" GET "%[k]\ni64.load %[masks]\ni64.or\n" SET "%[x]\n"

/* A step also has the shift for the word. */
#define NARROW_LOOK(table) "i32.const 2\ni32.shl\n" table "i32.add\ni64.load32_u 0\n" SET "%[e]\n" GET "%[x]\n" GET "%[e]\ni64.sub\n" SET "%[x]\n"
#define NARROW_DROP GET "%[w]\n" GET "%[e]\ni64.shl\n" SET "%[w]\n"
/* The start of a round, up to the first lookup. The next word doesn't have to wait
 * for the mask, because that doesn't change the place. list: how the number goes
 * there with the next bits behind it, see listed() */
#define NARROW_BEGINS(list) NARROW_WORD NARROW_SEEN SET "%[seen]\n" LANE_INDEX LANE_TABLES LANE_MASK \
	"i32.const 0\n" GET "%[x]\ni64.store %[before]\n" list GET "%[seen]\n" NARROW_LOOK(LANE_FIRST) NARROW_DROP LANE_OTHERS
#define NARROW_LISTED GET "%[k]\n" GET "%[to]\ni32.add\n" TEE "%[k]\n" GET "%[x]\ni64.store 0\n" GET "%[k]\n" GET "%[seen]\ni32.store16 6\n"

/* The values belong in front of the last ones. The upper half of the step has the
 * shift. */
#define WIDE_LOOK(table) WIDE_SEEN table "i32.add\n" SET "%[k]\n" \
	GET "%[x]\ni32.wrap_i64\ni32.const %[in_slot]\ni32.and\n" GET "%[slot]\ni32.add\n" \
	GET "%[k]\nv128.load 0:p2align=0\nv128.store64_lane 0:p2align=0, 0\n" \
	GET "%[x]\n" GET "%[k]\ni64.load 8\ni64.sub\n" SET "%[x]\n"
#define WIDE_DROP GET "%[w]\n" GET "%[k]\ni64.load32_u 12\ni64.shl\n" SET "%[w]\n"

#define LANE_CONSTANTS [most] "i"(255 << 3), [tables] "i"(lane_tables), [masks] "i"(lane_masks), [data] "i"(lane_bytes)
FITS(1 + 8 + 2 * MOST_SHIFT + WINDOW, 65);
#define NARROW_CONSTANTS [place] "i"(AT_PLACE), [address] "i"(AT_PLACE + 3), [down] "i"(64 - WINDOW), \
	[index] "i"(AT_BLOCK - 3), LANE_CONSTANTS
#define WIDE_CONSTANTS [place] "i"(WIDE_PLACE), [down] "i"(AHEAD + 1 - WINDOW - 4), [window] "i"(((1 << WINDOW) - 1) << 4), \
	[index] "i"(AT_BLOCK - AT_LEFT - 3), [in_slot] "i"(IN_SLOT), LANE_CONSTANTS

INLINE int
narrow_rounds(int round)
{
	/* the address of the list from lane_to on */
	static uint32_t list[LANES];
	uint64_t x[LANES], w[LANES], t, e;
	uint32_t then[LANES], k, seen;
#define BEGINS(listed) __asm__ volatile(NARROW_BEGINS(listed) \
		: [x] "+r"(x[i]), [w] "=&r"(w[i]), [k] "=&r"(k), [e] "=&r"(e), [then] "=&r"(then[i]), [t] "=&r"(t), [seen] "=&r"(seen) \
		: [to] "r"(list[i]), [before] "i"(&lane_before[i]), NARROW_CONSTANTS : "memory")
	EACH_LANE() {
		x[i] = lane_x[i];
		list[i] = (uint32_t) (uintptr_t) (lane_lists + lane_to[i]);
		BEGINS("");
	}
	do {
		EACH_LANE()
			__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN) NARROW_DROP
				: [x] "+r"(x[i]), [w] "+r"(w[i]), [e] "=&r"(e) : [then] "r"(then[i]), NARROW_CONSTANTS);
		EACH_LANE()
			__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN)
				: [x] "+r"(x[i]), [e] "=&r"(e) : [w] "r"(w[i]), [then] "r"(then[i]), NARROW_CONSTANTS);
		uint32_t open = OPEN << AT_LEFT;
		EACH_LANE()
			open &= (uint32_t) x[i];
		if (__builtin_expect(!open, 0)) {
			EACH_LANE()
				lane_x[i] = x[i];
			return round;
		}
		/* After the last round, this lookup is in vain. */
		EACH_LANE()
			BEGINS(NARROW_LISTED);
	} while (++round < ROUNDS);
	EACH_LANE()
		lane_x[i] = lane_before[i];
	return round;
#undef BEGINS
}

INLINE int
wide_rounds(int round)
{
	static uint32_t list[LANES];
	uint64_t x[LANES], w[LANES], t[LANES];
	uint32_t then[LANES], slot[LANES], k;
	EACH_LANE() {
		x[i] = lane_x[i];
		list[i] = (uint32_t) (uintptr_t) (lane_lists + lane_to[i]);
		slot[i] = (uint32_t) (uintptr_t) values_at(i, 0);
		__asm__ volatile(LANE_INDEX LANE_TABLES : [t] "=r"(t[i]), [k] "=&r"(k) : [x] "r"(x[i]), WIDE_CONSTANTS);
	}
	do {
		EACH_LANE() {
			lane_before[i] = x[i];
			__asm__ volatile(WIDE_WORD : [w] "=r"(w[i]), [k] "=&r"(k) : [x] "r"(x[i]), WIDE_CONSTANTS);
		}
		EACH_LANE()
			__asm__ volatile(WIDE_LOOK(LANE_FIRST) WIDE_DROP LANE_OTHERS
				: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k), [then] "=r"(then[i])
				: [t] "r"(t[i]), [slot] "r"(slot[i]), WIDE_CONSTANTS : "memory");
		EACH_LANE()
			__asm__ volatile(WIDE_LOOK(LANE_THEN) WIDE_DROP
				: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k) : [then] "r"(then[i]), [slot] "r"(slot[i]), WIDE_CONSTANTS : "memory");
		EACH_LANE()
			__asm__ volatile(WIDE_LOOK(LANE_THEN)
				: [x] "+r"(x[i]), [k] "=&r"(k) : [w] "r"(w[i]), [then] "r"(then[i]), [slot] "r"(slot[i]), WIDE_CONSTANTS : "memory");
		uint32_t open = OPEN;
		EACH_LANE()
			open &= (uint32_t) x[i];
		if (__builtin_expect(!open, 0))
			break;
		EACH_LANE()
			lane_log[round][i] = x[i];
		EACH_LANE()
			__asm__ volatile(LANE_INDEX LANE_MASK GET "%[k]\n" GET "%[to]\ni32.add\n" GET "%[x]\ni64.store 0\n" LANE_TABLES
				: [x] "+r"(x[i]), [t] "=r"(t[i]), [k] "=&r"(k) : [to] "r"(list[i]), WIDE_CONSTANTS : "memory");
	} while (++round < ROUNDS);
	EACH_LANE()
		lane_x[i] = x[i];
	return round;
}
#endif

/* In promises: what the lanes need for a turn, and what they write. If the program follows one of them, it goes on
 * with it, or it has stopped after the look-ups of a round. */
#define FOR_TURN(wide) \
	needs(LANES_FIT && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES && round >= 0 && round < ROUNDS) \
	needs(!LANE_FOLLOWED || (TABLES_KNOWN(wide) && ROUND_BEGINS(wide) && said_round == round)) needs(ROOMS_APART) \
	writes(said_round, said_left HIDDEN(whole(lane_x), whole(lane_before), whole(&said_old)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say), whole(lane_log), whole(lane_lists); \
		lanes.values: whole(lane_slots); LANE_FOLLOWED: SAID_LOOKS, SAID_LOOKED, said_from, whole(&said_item)) \
	gives(returned >= round && returned <= ROUNDS && STAYS_OUTSIDE_ALL) \
	gives(!LANE_FOLLOWED || (said_round == returned && (returned == ROUNDS ? ROUND_BEGINS(wide) : ROUND_LOOKED(wide))))

/* The rounds of a turn are over. The program is still with its lane, unless that is lost. */
#define ROUNDS_OVER(round) (!LANE_FOLLOWED || (ROUND_ENDED && (LANE_LOST(IS_FOLLOWED) || said_round == (round))))

/* Proof: closed-tables; separate; no-tables */
STEP int
narrow_turn(int round)
PROMISE(FOR_TURN(0) needs(!lanes.values))
{
	return narrow_rounds(round);
}

/* The same with wide tables. Then the values go to the slots. Proof: closed-tables; separate; no-tables */
STEP int
wide_turn(int round)
PROMISE(FOR_TURN(1) needs(lanes.values))
{
	return wide_rounds(round);
}

anything(any_lift);
#define LIFT_BIT(i) (1u << ((i) & 15))
/* With values: which of 16 numbers aren't plain, as bits. The watched
 * number can be in any of the sixteen places. Proof: values */
INLINE unsigned
not_plain(const uint64_t *x)
PROMISE(needs(object(x, 16 * sizeof(*x))) writes() gives(returned < 1 << 16)
	gives(!!(returned & LIFT_BIT(any_lift)) == !(x[any_lift & 15] & HIGH_PLAIN)))
{
#define FLAGS(i) wasm_i32x4_shl(wasm_i32x4_shuffle(wasm_v128_load(x + (i)), wasm_v128_load(x + (i) + 2), 0, 2, 4, 6), 31 - (AT_PLAIN - AT_LEFT))
	const vec a = wasm_i16x8_narrow_i32x4(FLAGS(0), FLAGS(4)), b = wasm_i16x8_narrow_i32x4(FLAGS(8), FLAGS(12));
#undef FLAGS
	return ~wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(a, b)) & 0xffff;
}

/* Read the value that lane i has passed on its way to x. It has left the size,
 * either where the value belongs or, if that was too far, in front of up to
 * eight zeros. slot: where the last coefficient of the lane's first block is */
#define ODD_SLOT(i) ((lane_to[i] + 1) * SLOT + 1)
INLINE void
odd_value(uint32_t slot, int i, uint64_t x, uint32_t least)
PROMISE(
	needs(i >= 0 && i < LANES && lanes.values && LANES_FIT && LANE_LISTS && LANE_SLOTS && slot == ODD_SLOT(i))
	writes(whole(lane_lists), whole(lane_slots))
	gives(STAYS_OUTSIDE(lane_to[i]) && PLAIN_ONLY(before))
)
{
	uint8_t *const at = lane_slots + slot + (x & IN_SLOT);
	/* Behind the coefficients that are needed, this can be anything, and so can the
	 * value. Processors can't predict which ones these are. But a size that is up to
	 * eight places in front of the value can be where one is needed. */
	const uint32_t low = WIDE_LOW(x);
	const int needed = LEFT_OF(low) >= least;
	int size = *at & 15;
	if (__builtin_expect(!size && LEFT_OF(low) + SHOWN >= least, 0)) {
		const unsigned found = wasm_i8x16_bitmask(wasm_i8x16_ne(wasm_v128_load(at), wasm_i8x16_const_splat(0)));
		uint8_t *const from = at + (found ? __builtin_ctz(found) : 32);
		size = *from & 15;
		*from = 0;
	}
	const uint64_t w = lane_word((x >> WIDE_PLACE) + size) << (63 - AHEAD);
	const int value = (~(int) ((int64_t) w >> 63) & ((1 << size) - 1)) - (int) (w >> 1 >> (63 - size));
	*at = value;
	if (__builtin_expect((value != (int8_t) value) & needed, 0))
		large_value(at, lane_to[i] + BLOCK_OF(low), value);
}

/* Read the values that are in no table. Proof: any-tables; separate */
STEP void
lanes_odd_values(int rounds)
PROMISE(
	needs(rounds >= 0 && rounds <= ROUNDS && lanes.values && LANES_FIT && LANE_LISTS && LANE_SLOTS)
	needs(ROUNDS_OVER(rounds))
	writes(lanes.odd, whole(lane_lists), whole(lane_slots) ALSO(items_say) ALSO(lost_say))
	gives(STAYS_OUTSIDE_ALL && ROUNDS_OVER(rounds))
)
{
	const uint32_t least = FOLLOWING(lanes.last & 63) + 63;
	for (int round = 0; round < rounds; round += 16)
	LOOP(
		writes(round, lanes.odd, whole(lane_lists), whole(lane_slots))
		keeps(round >= 0 && round <= ROUNDS && !(round & 15) && STAYED_OUTSIDE_ALL && PLAIN_ONLY(entered))
		lessens(ROUNDS - round)
	)
	{
		const uint64_t *const log = lane_log[round];
		/* So many at once, because processors guess the end of each loop wrong. */
		uint64_t odd = not_plain(log) | (uint64_t) not_plain(log + 16) << 16 | (uint64_t) not_plain(log + 32) << 32 |
			(uint64_t) not_plain(log + 48) << 48;
		if (rounds - round < 16)
			odd &= (1ull << (rounds - round) * LANES) - 1;
		lanes.odd += __builtin_popcountll(odd);
		for (; odd; odd &= odd - 1)
		LOOP(writes(odd, whole(lane_lists), whole(lane_slots)) keeps(STAYED_OUTSIDE_ALL && PLAIN_ONLY(entered)) lessens(odd))
		{
			const int k = __builtin_ctzll(odd);
			odd_value(ODD_SLOT(k % LANES), k % LANES, log[k], least);
		}
	}
}

/* Clear slots, except for the first coefficients, which don't matter here. The
 * others are in the same line of the cache. */
INLINE void
clear_slots(uint32_t from, uint32_t to)
PROMISE(
	needs(lanes.values && lanes.room <= MOST_NUMBERS && LANE_SLOTS && to <= lanes.room)
	writes(whole(lane_slots))
)
{
	const vec zero = wasm_i8x16_const_splat(0);
	const int few = lanes.values == 32;
	for (uint32_t at = from; at < to; at++)
	LOOP(writes(at, whole(lane_slots)) keeps(at >= from && (at <= to || at == from)) lessens(to - at))
	{
		uint8_t *const p = lane_slots + (at + 1) * SLOT;
		wasm_v128_store(p + SLOT - 17, zero);
		wasm_v128_store(p + SLOT - 33, zero);
		if (few)
			continue;
		wasm_v128_store(p + SLOT - 49, zero);
		wasm_v128_store(p + SLOT - 64, zero);
	}
}

/* Clear those that a turn can reach. */
STEP void
lanes_clear(void)
PROMISE(
	needs(lanes.values && lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS && LANES_FIT && LANE_SLOTS)
	writes(whole(lane_clean), whole(lane_slots))
)
{
	EACH_LANE(whole(lane_clean), whole(lane_slots))
	{
		const uint32_t end = lane_to[i] + ROUNDS + MCU_BLOCKS + 1;
		clear_slots(lane_clean[i], end);
		lane_clean[i] = lane_clean[i] > end ? lane_clean[i] : end;
	}
}

/* Take over what a turn has found. Returns the lanes that need a closer look,
 * as bits. Proof: open-steps; separate */
STEP uint32_t
lanes_check(void)
PROMISE(
	needs(LANE_LISTS && LANES_FIT && LANES_OWN && OWN_ORDER && OWN_ROUNDS)
	writes(whole(lane_was), whole(lane_to), whole(lane_x) ALSO(begins_say) ALSO(items_say) ALSO(lost_say); said_sure: said_round, said_lost, whole(&said_passed))
	gives(LANES_FIT && LANES_OWN && OWN_TURN && OWN_NEXT(returned))
	gives(lane_to[0] >= before(lane_to[0]) && lane_to[1] >= before(lane_to[1]) && lane_to[2] >= before(lane_to[2]) && lane_to[3] >= before(lane_to[3]))
)
{
	uint32_t events = lanes.lost;
	EACH_LANE_KEEPS(LANES_OWN && lane_to[0] >= entered(lane_to[0]) && lane_to[1] >= entered(lane_to[1]) && lane_to[2] >= entered(lane_to[2]) && lane_to[3] >= entered(lane_to[3]) && (lanes.lost & ~events) == 0 && (i > OWN_LANE ? OWN_TURN && OWN_NEXT(events) : OWN_ROUNDS),
		events, whole(lane_was), whole(lane_to) HIDDEN(whole(lane_x)) ALSO(begins_say) ALSO(items_say) ALSO(lost_say); said_sure: said_round, said_lost, whole(&said_passed))
	{
		const uint64_t x = lane_x[i];
		const uint32_t block = block_of(x), to = lane_to[i];
		/* Twelve ones are the start of a long code. No entry can stand for it. */
		const int ones = !seen_in(lane_word(place_of(x)));
		if (__builtin_expect(ones | (place_of(x) < lane_least[i]) | (x == lane_was[i]) | (to + block > lane_room[i]), 0))
			events |= 1u << i;
		if (!(events >> i & 1)) {
			/* Start again with the lowest number. */
			const uint32_t passed = block - lane_part[block];
			lane_x[i] = lane_was[i] = x - from_low(passed << AT_BLOCK);
			lane_to[i] = room_at(to + passed);
		}
		SAYS_NEXT_TURN(i, x, to, events >> i & 1);
	}
	return events;
}

/* ---- Unusual cases ---- */

/* In promises: what lanes change when they go on with their pieces, in a turn,
 * and with the next MCUs, besides the slots */
#define LANE_PIECES bytes(lanes.piece, sizeof(lanes.piece)), lanes.pieces, lanes.active, LANE_PLACES, said_here ALSO(begins_say) ALSO(items_say) ALSO(lost_say)
#define ROUNDS_WRITE lanes.lost, lanes.repeated, SAID_ROUNDS HIDDEN(whole(lane_before)), whole(lane_log), whole(lane_lists)
#define LANES_TURN bytes(lanes.piece, sizeof(lanes.piece)), lanes.pieces, lanes.active, lanes.lost, lanes.rounds, lanes.repeated, lanes.odd, LANE_PLACES, SAID_ROUNDS, whole(lane_before), whole(lane_log)
#define LANES_NEXT lanes.pos, lanes.filled, lanes.over, bytes(lanes.mark, sizeof(lanes.mark)), lanes.marks, lanes.start, lanes.restart, lanes.density, lanes.most, \
	bytes(lanes.span, sizeof(lanes.span)), lanes.spans, LANES_TURN, said_lane, whole(lane_bytes), whole(lane_room)
#define LANE_PLACES whole(lane_piece), whole(lane_x), whole(lane_was), whole(lane_least), whole(lane_to), whole(lane_clean), whole(lane_lists)
/* For the functions below that go on with lane i */
#define FOR_LANE(i) \
	needs((i) >= 0 && (i) < LANES && LANE_NUMBERS && LANE_LISTS && LANES_FIT && OTHERS_OWN(i) && lane_room[i] == LIST_FULL(i)) \
	needs(OWN_ORDER) writes(LANE_PIECES; IS_OWN(i): SAID_EVENT) \
	gives(LANE_NUMBERS && LANES_FIT && OTHERS_OWN(i) && OWN_AFTER(i)) \
	gives((lanes.active | 1u << (i)) == (before(lanes.active) | 1u << (i)) && ROOMS_STAY(i))
/* So many blocks can be too many while an event is looked at. */
#define MORE_BLOCKS 70
/* The list of its new piece begins behind that of the old one. */
#define BEHIND_IT(i) (OWN_PIECE(i).list > before(OWN_PIECE(i).list) && OWN_PIECE(i).list - before(OWN_PIECE(i).list) > before(OWN_PIECE(i).n))

/* Go on with the last block of the list, where x is. */
INLINE void
lane_goes_on(int i, uint64_t x)
{
	const LanePiece *const a = piece_of(i);
	const uint32_t next = a->stop < a->limit ? a->stop : a->limit;
	lane_x[i] = lane_was[i] = x;
	lane_to[i] = room_at(a->list + a->n - block_of(x));
	lane_least[i] = FIRST_PLACE - next + 1;
}

/* A block starts here. Proof: open-steps; z3; separate; cases WIDE_TABLE */
INLINE void
lane_starts(int i, uint32_t bit, int part, uint64_t sum)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_LANES_WIDTH && LANE_NUMBERS && LANE_LISTS && LANES_FIT && LANE_ROOMS && part >= 0 && part < MCU_BLOCKS && LANE_ACTIVE(i))
	needs(lane_piece[i] >= 0 && lane_piece[i] < MOST_PIECES && OWN_PIECE(i).list >= LIST_FROM(i) && OWN_PIECE(i).list <= LIST_FULL(i) && OWN_PIECE(i).n <= LIST_FULL(i) + MORE_BLOCKS - OWN_PIECE(i).list && NEXT_PLACE(i) >= (uint32_t) part)
	needs(OWN_ORDER && OWN_BEFORE(i) && OWN_APART(i))
	needs(!IS_OWN(i) || (uint32_t) part <= OWN_PIECE(i).n)
	writes(lane_x[i], lane_was[i], lane_to[i], lane_least[i], lane_clean[i], whole(lane_lists) ALSO(begins_say) ALSO(items_say) ALSO(lost_say); IS_OWN(i): SAID_EVENT)
	gives(LANES_FIT && lane_to[i] == NEXT_PLACE(i) - part && X_BLOCK(lane_x[i], LANES_WIDE) == part && STAYS_UNLESS(ANY_NUMBER == NEXT_PLACE(i)))
	gives(ITEM_PLACE(lane_x[i], LANES_WIDE) == ((FIRST_PLACE - bit) & PLACE_MASK))
	gives(OWN_AFTER(i))
)
{
	const LanePiece *const a = piece_of(i);
	const uint64_t x = lane_at(bit, part, sum);
	*number_at(a->list + a->n) = listed(x);
	lane_goes_on(i, x);
	lane_clean[i] = a->list + a->n;
	SAYS_BEGAN(i);
}

/* Start with a piece behind a marker, or at a guess. Proof: closed-tables; separate; no-tables */
static void
lane_begins(int i, int k)
PROMISE(
	needs(i >= 0 && i < LANES && LANE_NUMBERS && LANE_LISTS && LANES_FIT && LANE_ROOMS && k >= 0 && k < lanes.pieces && lanes.pieces <= MOST_PIECES)
	needs(OWN_ORDER && OWN_APART(i) && (!said_sure || (IS_OWN(i) ? ANY_DONE && APART_FROM(k) : OWN_TURN)))
	needs(lane_room[i] == LIST_FULL(i) && lanes.piece[k].n == 0 && lanes.piece[k].list >= LIST_FROM(i) && lanes.piece[k].list <= LIST_FULL(i))
	writes(lanes.active, lane_piece[i], lane_x[i], lane_was[i], lane_to[i], lane_least[i], lane_clean[i], lanes.piece[k].mark, lanes.piece[k].stop, whole(lane_lists) ALSO(begins_say) ALSO(items_say) ALSO(lost_say); IS_OWN(i): SAID_EVENT)
	gives(LANES_FIT && LANE_OWNS(i) && lane_piece[i] == k && lanes.active == (before(lanes.active) | 1u << i))
	gives(lane_to[i] == lanes.piece[k].list && STAYS_UNLESS(ANY_NUMBER == lane_to[i]) && OWN_AFTER(i))
)
{
	LanePiece *const a = lanes_piece(k);
	lane_piece[i] = k;
	lanes.active |= 1u << i;
	uint32_t mark = 0;
	while (mark < lanes.marks && mark_bit(mark) <= a->first)
	COUNTS(mark, lanes.marks)
		mark++;
	only_proof(
		const uint32_t reached = mark;
		const int keep = a->before == NONE && !lanes.restart && reached && 8u * lanes.mark[reached - 1] == a->first;
	)
	/* The first piece can start in front of a marker. Others have passed it. */
	if (a->before == NONE && !lanes.restart && mark && mark_bit(mark - 1) == a->first)
		mark--;
	a->mark = mark;
	a->stop = mark_bit(mark);
	only_proof(__CPROVER_assert(a->mark == reached - keep && a->stop == 8u * (a->mark < lanes.marks ? lanes.mark[a->mark] : lanes.filled),
		"the first piece keeps a leading restart");)
	lane_starts(i, a->first, 0, 0);
	only_proof(__CPROVER_assert(ITEM_PLACE(lane_x[i], LANES_WIDE) == ((FIRST_PLACE - a->first) & PLACE_MASK),
		"the first block starts at the chosen bit");)
}

/* This lane has nothing to do. It reads only what stands for nothing. Proof: open-steps; separate; cases WIDE_TABLE */
INLINE void
lane_rests(int i)
PROMISE(
	needs(i >= 0 && i < LANES && ONE_LANES_WIDTH && LANES_FIT && LANE_LISTS && LANE_ROOMS && !LANE_ACTIVE(i) && OWN_ORDER && (!said_sure || (IS_OWN(i) ? ANY_DONE : OWN_TURN)))
	writes(lane_x[i], lane_was[i], lane_to[i], lane_clean[i] ALSO(begins_say) ALSO(items_say) ALSO(lost_say); IS_OWN(i): said_lane)
	gives(LANES_FIT && lane_to[i] == lanes.room - LIST_ROOM && OWN_AFTER(i))
)
{
	lane_x[i] = lane_was[i] = lane_at(lanes.filled * 8 + 7, 0, 0);
	lane_to[i] = lane_clean[i] = lanes.room - LIST_ROOM;
	SAYS_RESTS(i);
}

/* This lane is done. It can take the second half of what another one still has
 * in front of it. Proof: open-steps; separate; no-tables; parts 3 */
static void
lane_done(int i)
PROMISE(FOR_LANE(i) needs(OWN_BEFORE(i)) needs(PIECE_FITS(i, MORE_BLOCKS)) gives(LANE_OWNS(i) && (!LANE_ACTIVE(i) || (lane_piece[i] != before(lane_piece[i]) && BEHIND_IT(i)))) gives(STAYS_UNLESS(ANY_NUMBER == lane_to[i])))
{
	lanes.active &= ~(1u << i);
	int from = NONE;
	uint32_t rest = lane_limits.share * 8;
	for (int j = 0; j < LANES; j++)
	LOOP(writes(j, from, rest) keeps(j >= 0 && j <= LANES && from >= NONE && from < LANES) lessens(LANES - j))
		if (lanes.active >> j & 1 && bit_of(lane_x[j]) + rest < piece_of(j)->limit) {
			rest = piece_of(j)->limit - bit_of(lane_x[j]);
			from = j;
		}
	/* Its list has to fit behind the last one. */
	const uint32_t list = piece_of(i)->list + piece_of(i)->n + 1 + MCU_BLOCKS;
	if (from < 0 || lanes.pieces >= lane_limits.pieces || (uint64_t) list + rest / lanes.density + 4 * ROUNDS > list_start(i) + lanes_list()) {
		lane_rests(i);
		return;
	}
	const int k = lanes.pieces++;
	LanePiece *const a = piece_of(from), *const b = lanes_piece(k);
	uint32_t first = (bit_of(lane_x[from]) + rest / 2) & ~7u;
	uint32_t mark = a->mark;
	while (mark < lanes.marks && mark_bit(mark) < first - rest / 4)
	LOOP(writes(mark) keeps(mark >= entered(mark)) lessens(lanes.marks - mark))
		mark++;
	const int sure = mark < lanes.marks && mark_bit(mark) <= first + rest / 4;
	if (sure)
		first = mark_bit(mark);
	*b = (LanePiece) { .list = list, .first = first, .limit = a->limit, .sure = sure, .cuts = sure, .met = NONE, .before = lane_piece[from], .next = a->next };
	if (a->next != NONE)
		lanes_piece(a->next)->before = k;
	a->next = k;
	a->limit = first;
	const uint32_t next = a->stop < first ? a->stop : first;
	lane_least[from] = FIRST_PLACE - next + 1;
	lane_begins(i, k);
}

/* Go on behind the next restart marker. The list has only whole MCUs. Proof: closed-tables; separate; no-tables; parts 2 */
static void
lane_marker(int i, uint64_t sum)
PROMISE(
	FOR_LANE(i) needs(OWN_BEFORE(i))
	needs(PIECE_FITS(i, MORE_BLOCKS))
	gives(LANE_ACTIVE(i) && lane_piece[i] == before(lane_piece[i]) ? LANE_NEAR(i, MORE_BLOCKS) : LANE_OWNS(i))
	gives(before(OWN_PIECE(i).n) != 0 || LANE_OWNS(i))
	gives(STAYS_UNLESS(ANY_NUMBER == lane_to[i]))
	gives(!LANE_ACTIVE(i) || lane_piece[i] == before(lane_piece[i]) || BEHIND_IT(i))
	gives(!LANE_ACTIVE(i) || lane_piece[i] != before(lane_piece[i]) || lane_to[i] == before(OWN_PIECE(i).list) + before(OWN_PIECE(i).n))
)
{
	LanePiece *const a = piece_of(i);
	if (a->mark >= lanes.marks || a->cuts >= lane_limits.cuts) {
		lane_done(i);
		return;
	}
	const uint32_t bit = a->stop;
	only_proof(const uint32_t previous = a->mark, old_cuts = a->cuts;)
	a->stop = mark_bit(++a->mark);
	a->sure = 1;
	a->cut[a->cuts++] = a->n;
	only_proof(__CPROVER_assert(a->sure && a->cuts == old_cuts + 1 && a->cut[old_cuts] == a->n &&
		a->mark == previous + 1 && a->stop == 8u * (a->mark < lanes.marks ? lanes.mark[a->mark] : lanes.filled),
		"the cut belongs to the first block after the restart");)
	lane_starts(i, bit, 0, sum);
	only_proof(__CPROVER_assert(!X_BLOCK(lane_x[i], LANES_WIDE) &&
		ITEM_PLACE(lane_x[i], LANES_WIDE) == ((FIRST_PLACE - bit) & PLACE_MASK), "a restart begins a new MCU at the preceding stop");)
}

/* There is no block at this bit. Either the lane has started with a wrong
 * guess, or the data is damaged. Proof: closed-tables; separate; no-tables; parts 3 */
static void
lane_lost(int i, uint32_t bit, int at_marker)
PROMISE(FOR_LANE(i) needs(OWN_BEFORE(i)) needs(PIECE_FITS(i, MORE_BLOCKS)) gives(LANE_OWNS(i) && STAYS_UNLESS(ANY_NUMBER == lane_to[i])))
{
	LanePiece *const a = piece_of(i);
	if (a->sure || a->found || bit + 64 > lanes.filled * 8) {
		lane_done(i);
		return;
	}
	a->n = a->cuts = a->seen = 0;
	if (a->before != NONE)
		lanes_piece(a->before)->other = 0;
	only_proof(__CPROVER_assert(!a->n && !a->cuts && !a->seen &&
		(a->before == NONE || !lanes.piece[a->before & (MOST_PIECES - 1)].other),
		"the next guess discards all blocks and restart cuts");)
	if (at_marker)
		lane_marker(i, 0);
	else
		lane_starts(i, (bit | 7) + 1, 0, 0);
	only_proof(__CPROVER_assert(at_marker || (!X_BLOCK(lane_x[i], LANES_WIDE) &&
		ITEM_PLACE(lane_x[i], LANES_WIDE) == ((FIRST_PLACE - (bit / 8 + 1) * 8) & PLACE_MASK)),
		"the new guess begins at the next byte");)
}

/* Whether so many blocks are whole MCUs */
INLINE int
whole_mcus(int blocks)
PROMISE(needs(lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS) writes() gives(returned == (blocks % (int) lanes.parts == 0)))
{
	return blocks % (int) lanes.parts == 0;
}

/* The two lists have a block at the same bit and at the same part
 * of an MCU. Compare the packed places, without the extra lookup bits. */
#define AT_JOIN(a, k) lane_lists[(a)->list + (k) < lanes.room ? (a)->list + (k) : 0]
#define MEET_AT(a, b, i, j) ((i) < (a)->n && (j) < (b)->n && \
	ITEM_PLACE(AT_JOIN(a, i), LANES_WIDE) == ITEM_PLACE(AT_JOIN(b, j), LANES_WIDE) && \
	(int) ((i) - (j)) % (int) lanes.parts == 0)

/* Whether a lane has come to a block of the next piece. Proof: closed-tables; separate; parts 6 */
static void
lane_meets(int i)
PROMISE(FOR_LANE(i) needs(OWN_BEFORE(i) && OWN_AFTER(i)) needs(LANE_OWNS(i) && PIECE_FITS(i, MORE_BLOCKS)) gives(LANE_OWNS(i) && STAYS_UNLESS(ANY_NUMBER == lane_to[i])))
{
	LanePiece *const a = piece_of(i), *const b = lanes_piece(a->next);
	uint32_t seen = a->seen, other = a->other;
	int met = a->next == NONE;
	while (!met && seen < a->n)
	LOOP(
		writes(met, seen, other)
		keeps(seen >= entered(seen) && (!met || a->next == NONE || MEET_AT(a, b, seen, other)))
		lessens((uint64_t) a->n - seen + !met)
	)
	{
		const uint32_t bit = block_bit(a, seen);
		while (other < b->n && block_bit(b, other) < bit)
		LOOP(writes(other) keeps(other >= entered(other)) lessens(b->n - other))
			other++;
		if (other >= b->n)
			break;
		met = block_bit(b, other) == bit && whole_mcus(seen - other);
		seen += !met;
	}
	a->seen = seen;
	a->other = other;
	if (met && a->next != NONE) {
		a->met = other;
		b->found = 1;
		only_proof(__CPROVER_assert(b->found && MEET_AT(a, b, a->seen, (uint32_t) a->met), "pieces meet at the same bit and part");)
	}
	/* It should not take this long. */
	if (met || (b->next != NONE && block_bit(a, a->n) > b->limit))
		lane_done(i);
}

/* The block at this bit goes on behind the next marker or the data. Proof: closed-tables; separate; parts 2 */
static void
lane_beyond(int i, uint32_t bit)
PROMISE(FOR_LANE(i) needs(OWN_BEFORE(i)) needs(PIECE_FITS(i, MORE_BLOCKS)) gives(LANE_OWNS(i) && STAYS_UNLESS(ANY_NUMBER == lane_to[i])))
{
	only_proof(const int old_piece = lane_piece[i], last = OWN_PIECE(i).stop == lanes.filled * 8;)
	if (piece_of(i)->stop == lanes.filled * 8)
		lane_done(i);
	else
		lane_lost(i, bit, 1);
	only_proof(__CPROVER_assert(!last || !LANE_ACTIVE(i) || lane_piece[i] != old_piece, "the end of the data retires this piece");)
}

/* Whether there is another block in the last byte in front of a marker. If not,
 * the byte is filled with ones, which are never a code. Proof: any-tables */
static int
lane_short(uint32_t bit, uint32_t stop)
PROMISE(needs(LANE_CODES && LANE_LISTS && LANE_SLOTS) writes(said_here))
{
	SAYS_NOT_HERE();
	uint64_t x = lane_at(bit, 0, 0);
	for (int bits = 0; bits < 8 && !block_of(x) && bit_of(x) < stop; bits++)
	COUNTS(bits, 8, x)
		if (!lane_step(&x, 0, NONE))
			return 0;
	return block_of(x) && bit_of(x) <= stop;
}

/* Go on with the last block, where x is. If the tables don't know its next code,
 * read that one alone. bit, next: where this block starts, and what follows it.
 * Returns 0 if the lane can't go on here. Proof: open-steps; separate; no-tables; cases WIDE_TABLE; parts 8 */
static int
lane_continues(int i, uint64_t x, uint32_t bit, uint32_t next)
PROMISE(
	FOR_LANE(i) needs(ONE_LANES_WIDTH && LANE_CODES && LANE_SLOTS && OWN_BEFORE(i))
	needs(!IS_OWN(i) || (said_lane == i && LANE_ACTIVE(i) && CODES_KNOWN(LANES_WIDE) && CONTINUES(x) && lane_part[X_BLOCK(x, LANES_WIDE)] == X_BLOCK(x, LANES_WIDE) && X_BLOCK(x, LANES_WIDE) < MCU_BLOCKS))
	needs(PIECE_FITS(i, MORE_BLOCKS - 1) && X_BLOCK(x, LANES_WIDE) <= OWN_PIECE(i).n)
	needs(lane_to[i] <= OWN_PIECE(i).list + OWN_PIECE(i).n - X_BLOCK(x, LANES_WIDE))
	writes(lanes.values: whole(lane_slots); IS_OWN(i): SAID_STEPS, said.first, SAID_PLACE)
	gives(returned ? LANE_NEAR(i, MORE_BLOCKS) && LANE_ACTIVE(i) && lane_piece[i] == before(lane_piece[i]) && lane_to[i] >= before(lane_to[i]) : LANE_OWNS(i))
	gives(STAYS_UNLESS((!returned && ANY_NUMBER == lane_to[i]) || (ANY_NUMBER >= before(lane_to[i]) && ANY_NUMBER <= before(OWN_PIECE(i).list) + before(OWN_PIECE(i).n) + 64)))
)
{
	LanePiece *const a = piece_of(i);
	if (x == lane_was[i] || !seen_in(lane_word(place_of(x)))) {
		const uint32_t part = block_of(x);
		SAYS_CONTINUES(i, x);
		if (!lane_step(&x, part, lanes.values ? a->list + a->n - part : NONE)) {
			if (next + 16 > a->stop && a->stop == lanes.filled * 8)
				lane_done(i);
			else
				lane_lost(i, bit, 0);
			return 0;
		}
		if (block_of(x) != part) {
			/* The ones that follow the data can look like the end of a code. */
			if (bit_of(x) > a->stop) {
				lane_beyond(i, bit);
				return 0;
			}
			SAYS_OVER(i, a->list + a->n - part, x, part);
			x = (x & ~from_low(63u << AT_BLOCK)) | from_low((part + 1) % lanes.parts << AT_BLOCK);
			*number_at(a->list + ++a->n) = listed(x);
		}
	}
	lane_goes_on(i, x);
	SAYS_GOES_ON(i);
	return 1;
}

/* Something is special about the last turn of this lane: a marker, the start of
 * the next piece, an unknown code, no room, or wrong data. Proof: closed-tables; separate; no-tables; parts 12 */
STEP void
lane_event(int i)
PROMISE(FOR_LANE(i) needs(LANE_CODES && LANE_SLOTS && OWN_TURN && (!IS_OWN(i) || (CODES_KNOWN(LANES_WIDE) && said_lost == LANE_LOST(i)))) needs(LANE_OWNS(i) && LANE_ACTIVE(i)) writes(lanes.values: whole(lane_slots); IS_OWN(i): SAID_STEPS, said.first, SAID_PLACE) gives(LANE_OWNS(i) && STAYS_UNLESS(ANY_NUMBER == lane_to[i] || ANY_NUMBER - before(lane_to[i]) < 128)))
{
	LanePiece *const a = piece_of(i);
	const uint32_t zero = lane_to[i] - a->list, last = block_of(lane_x[i]);
	const uint64_t x = lane_x[i] - from_low((last - lane_part[last]) << AT_BLOCK);
	uint32_t k = block_of(lane_was[i]), bit, next;
	int marker;
	SAYS_TAKEN(i, x);
	/* Nothing before these blocks can be one of the next piece. */
	if (bit_of(lane_was[i]) < a->limit)
		a->seen = zero + k;
	for (;; k++)
	LOOP(writes(k, bit, next, marker, said_here) keeps(k <= 63 && (!IS_OWN(i) || k <= last)) lessens(63 - k))
	{
		bit = block_bit(a, zero + k);
		next = k < last ? block_bit(a, zero + k + 1) : bit_of(x);
		marker = bit + 7 >= a->stop && bit <= a->stop && whole_mcus(zero + k) && !lane_short(bit, a->stop);
		if (marker || next > a->stop || k >= last)
			break;
	}
	a->n = zero + k;
	if (marker)
		lane_marker(i, *number_at(a->list + a->n));
	else if (next > a->stop) {
		lane_beyond(i, bit);
		return;
	}
	else if (lanes.lost >> i & 1) {
		lane_lost(i, bit, 0);
		return;
	}
	else if (!lane_continues(i, x, bit, next))
		return;
	if (!(lanes.active >> i & 1) || piece_of(i) != a)
		return;
	if (lane_to[i] + block_of(lane_x[i]) > lane_room[i])
		lane_done(i);
	else if (bit_of(lane_x[i]) >= a->limit)
		lane_meets(i);
}

/* ---- All together ---- */

/* Start to read at this place of a file with `size` bytes. */
static void
lanes_start(size_t pos, size_t size, uint32_t blocks)
PROMISE(
	needs(pos <= size && blocks >= 1)
	writes(lanes.first, lanes.pos, lanes.start, lanes.filled, lanes.over, lanes.marks, lanes.restart, lanes.spans,
		lanes.density, lanes.most)
	gives(LANE_DATA(size) && lanes.filled == 0 && lanes.marks == 0 && lanes.density >= 1 && lanes.spans == 0 && lanes.most <= LANE_BYTES)
	gives(lanes.first == pos && lanes.pos == pos && !lanes.start && !lanes.over && !lanes.restart)
)
{
	lanes.first = lanes.pos = pos;
	lanes.start = lanes.filled = lanes.over = lanes.marks = lanes.restart = lanes.spans = 0;
	/* bits for a block, but rather too few */
	lanes.density = (size - pos) * 6 / blocks | 1;
	/* As long as this isn't sure, take less. */
	lanes.most = lane_limits.first;
}

/* At a seam the two lists have a number for the same block. The first
 * list keeps its position and DC sum, but gets the other's plain bit.
 * All later sums shift by the same amount, so the differences stay.
 * The byte watched here may be any of the 128 bytes of any block. */
anything(any_seam_byte);
#define SEAM_SEPARATE(to, from, n) ((n) < lanes.room && (to) < lanes.room - (n) && (from) < lanes.room - (n) && \
	((to) + (n) < (from) || (from) + (n) < (to)))
#define SEAM_AT(i) lane_lists[(i) < lanes.room ? (i) : 0]
#define SEAM_BYTE(i) lane_slots[((i) < lanes.room ? (i) + 1 : 0) * SLOT + ((uint32_t) any_seam_byte & (SLOT - 1))]
#define SEAM_SOURCE(to, from) ((from) + (ANY_NUMBER - (to)))
#define SEAM_DC(x) ((uint16_t) ((x) >> WIDE_SUM))
#define SEAM_SHIFT(old, to, from) (lanes.values ? SEAM_DC(old(SEAM_AT(to))) - SEAM_DC(old(SEAM_AT(from))) : 0)
#define SEAM_PLAIN ((uint64_t) PLAIN >> AT_LEFT)
#define SEAM_FIRST(x, y) (lanes.values ? ((x) & ~SEAM_PLAIN) | ((y) & SEAM_PLAIN) : (x))
#define SEAM_LATER(y, d) (((y) & ~((uint64_t) 0xffff << WIDE_SUM)) | (uint64_t) (uint16_t) (SEAM_DC(y) + (d)) << WIDE_SUM)
#define SEAM_WRITTEN(old, to, from, n) ( \
	THE_NUMBER == (!(n) || ANY_NUMBER - (to) > (n) ? old(THE_NUMBER) : ANY_NUMBER == (to) ? \
		SEAM_FIRST(old(THE_NUMBER), old(SEAM_AT(from))) : SEAM_LATER(old(SEAM_AT(SEAM_SOURCE(to, from))), SEAM_SHIFT(old, to, from))) && \
	(!lanes.values || SEAM_BYTE(ANY_NUMBER) == (ANY_NUMBER - (to) >= (n) ? old(SEAM_BYTE(ANY_NUMBER)) : old(SEAM_BYTE(SEAM_SOURCE(to, from))))))
#define SEAM_UNREAD(to, from, n) (ANY_NUMBER - (to) > (n) || \
	(SEAM_AT(SEAM_SOURCE(to, from)) == entered(SEAM_AT(SEAM_SOURCE(to, from))) && \
	(!lanes.values || SEAM_BYTE(SEAM_SOURCE(to, from)) == entered(SEAM_BYTE(SEAM_SOURCE(to, from))))))

/* The rest of an MCU comes from the next piece: n blocks, from one place in the
 * lists to another. The first of them is the last one of this piece. Proof: z3; separate */
INLINE void
lane_rest(uint32_t to, uint32_t from, uint32_t n only_proof(, uint32_t here, uint32_t there, uint32_t wanted))
PROMISE(
	needs(to == here && from == there && n == wanted)
	needs(LANE_LISTS && LANE_SLOTS && n < MCU_BLOCKS)
	writes(whole(lane_lists); lanes.values: whole(lane_slots))
	gives(!SEAM_SEPARATE(to, from, n) || SEAM_WRITTEN(before, to, from, n))
)
{
	const uint32_t sum = sum_of(*number_at(to)) - sum_of(*number_at(from));
	for (uint32_t k = 0; k < n; k++)
	LOOP(
		writes(k, whole(lane_lists); lanes.values: whole(lane_slots))
		keeps(k <= n)
		keeps(!SEAM_SEPARATE(to, from, n) || (SEAM_WRITTEN(entered, to, from, k) && SEAM_UNREAD(to, from, n)))
		lessens(n - k)
	)
	{
		if (lanes.values) {
			memmove(slot_at(to + k), slot_at(from + k), SLOT);
			*number_at(to + k) = (*number_at(to + k) & ~from_low(PLAIN)) | (*number_at(from + k) & from_low(PLAIN));
		}
		*number_at(to + k + 1) = both_steps(*number_at(from + k + 1), sum);
	}
}

/* The first span starts at first, others at a cut. Its end is the
 * earlier of last and the next cut. This also describes a short result
 * when the array fills up. No order of the cuts is assumed here. */
anything(any_join_cut);
anything(any_join_span);
#define JOIN_CUT ((uint32_t) any_join_cut & (PIECE_CUTS - 1))
#define JOIN_SPAN (any_join_span >= 0 && any_join_span < MOST_SPANS ? any_join_span : 0)
#define JOIN_HERE lanes.span[JOIN_SPAN]
#define CUT_VALUE(a, c) ((c) < PIECE_CUTS && (c) < (a)->cuts ? (a)->cut[(c) & (PIECE_CUTS - 1)] : ~0u)
#define FIRST_CUT(a, f, c) ((c) <= PIECE_CUTS && CUT_VALUE(a, c) >= (f) && (JOIN_CUT >= (c) || CUT_VALUE(a, JOIN_CUT) < (f)))
#define CUT_OF(a, f, c, i) ((c) + (CUT_VALUE(a, c) == (f)) + (uint32_t) (i))
#define AFTER_SPANS(a, f, c, m) ((m) ? CUT_OF(a, f, c, (m) - 1) : (c))
#define SPAN_STOP(a, c, last) (CUT_VALUE(a, c) < (last) ? CUT_VALUE(a, c) : (last))
#define SPAN_START(a, f, c, i) ((i) ? CUT_VALUE(a, AFTER_SPANS(a, f, c, i)) : (f))
#define SPAN_REACHED(a, f, c, m, last) ((m) ? SPAN_STOP(a, AFTER_SPANS(a, f, c, m), last) : (f))
#define HAS_SPAN(a, f, c, i, last) (SPAN_START(a, f, c, i) < (last) && \
	JOIN_HERE.list == (a)->list + SPAN_START(a, f, c, i) && JOIN_HERE.restart == ((i) || CUT_VALUE(a, c) == (f)) && \
	(uint32_t) JOIN_HERE.left == (SPAN_STOP(a, CUT_OF(a, f, c, i), last) - SPAN_START(a, f, c, i)) / lanes.parts)
#define SAME_SPAN(old) (JOIN_HERE.list == old(JOIN_HERE.list) && JOIN_HERE.restart == old(JOIN_HERE.restart) && JOIN_HERE.left == old(JOIN_HERE.left))
#define SPANS_MADE(old, a, c, last, pos) (lanes.spans >= old(lanes.spans) && lanes.spans <= MOST_SPANS && \
	AFTER_SPANS(a, old(first), c, lanes.spans - old(lanes.spans)) <= PIECE_CUTS && \
	(pos) == SPAN_REACHED(a, old(first), c, lanes.spans - old(lanes.spans), last) && \
	(JOIN_SPAN < old(lanes.spans) || JOIN_SPAN >= lanes.spans ? SAME_SPAN(old) : HAS_SPAN(a, old(first), c, JOIN_SPAN - old(lanes.spans), last)))

/* Make spans of a piece's blocks from `first` to `last`, each up to the next
 * restart marker. Returns the block which they reach. Proof: separate */
INLINE uint32_t
lane_spans(const LanePiece *a, uint32_t first, uint32_t last only_proof(, uint32_t *skip, uint32_t begin, uint32_t count))
PROMISE(
	needs(first == begin && last - first == count)
	needs(object(a, sizeof(*a)) && lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
	needs(object(skip, sizeof(*skip)))
	writes(lanes.spans, lanes.restart, bytes(lanes.span, sizeof(lanes.span)), *skip)
	gives(lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
	gives(FIRST_CUT(a, before(first), *skip) && SPANS_MADE(before, a, *skip, last, returned))
	gives(returned >= last || lanes.spans == MOST_SPANS)
	gives(lanes.restart == (CUT_VALUE(a, AFTER_SPANS(a, before(first), *skip, lanes.spans - before(lanes.spans))) == returned))
)
{
	uint32_t c = 0;
	while (cut_at(a, c) < first)
	LOOP(writes(c) keeps(c <= PIECE_CUTS && (JOIN_CUT >= c || CUT_VALUE(a, JOIN_CUT) < first)) lessens(PIECE_CUTS - c))
		c++;
	only_proof(*skip = c;)
	while (first < last && lanes.spans < MOST_SPANS)
	LOOP(
		writes(first, c, lanes.spans, bytes(lanes.span, sizeof(lanes.span)))
		keeps(lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
		keeps(c == AFTER_SPANS(a, entered(first), *skip, lanes.spans - entered(lanes.spans)))
		keeps(SPANS_MADE(entered, a, *skip, last, first))
		lessens(MOST_SPANS - lanes.spans)
	)
	{
		const int restart = cut_at(a, c) == first;
		c += restart;
		const uint32_t cut = cut_at(a, c), stop = cut < last ? cut : last;
		lanes.span[lanes.spans++] = (Span) { a->list + first, (stop - first) / lanes.parts, restart };
		first = stop;
	}
	lanes.restart = cut_at(a, c) == first;
	return first;
}

/* Put the lists together. Each span has only whole MCUs. Returns their number. Proof: separate */
static uint32_t
lanes_join(void)
PROMISE(
	needs(LANE_NUMBERS && LANE_LISTS && LANE_SLOTS)
	writes(lanes.spans, lanes.restart, lanes.start, bytes(lanes.span, sizeof(lanes.span)), whole(lane_lists) ALSO(items_say) ALSO(lost_say); lanes.values: whole(lane_slots))
	gives(lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
	gives(!returned || lanes.spans)
)
{
	const uint32_t parts = lanes.parts;
	uint32_t first = 0, all = 0;
	int k = 0;
	only_proof(int piece = 0; uint32_t begin = 0, given = 0;)
	lanes.spans = 0;
	for (int passed = 0; passed < MOST_PIECES; passed++)
	LOOP(
		writes(passed, k, first, all, piece, begin, given, lanes.spans, lanes.restart, lanes.start, bytes(lanes.span, sizeof(lanes.span)), whole(lane_lists);
			lanes.values: whole(lane_slots))
		keeps(passed >= 0 && passed <= MOST_PIECES && lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
		keeps(first == begin && k == piece && all == given && (!all || lanes.spans))
		lessens(MOST_PIECES - passed)
	)
	{
		const LanePiece *const a = lanes_piece(k), *const b = lanes_piece(a->next);
		/* From the first block that both know, they are the same. */
		const uint32_t skip = first > a->seen ? first - a->seen : 0;
		uint32_t next = a->met + skip;
		const int more = a->met != NONE && next <= b->n;
		uint32_t last = more ? a->seen + skip : a->met != NONE ? first : a->n;
		only_proof(const uint32_t seam = a->seen > first ? a->seen : first;
			const uint32_t at_seam = (uint32_t) a->met + (seam - a->seen);
			__CPROVER_assert(more == (a->met != NONE && at_seam <= b->n) && next == at_seam &&
				last == (a->met == NONE ? a->n : more ? seam : first),
				"the two pieces start the splice at the first shared block still needed");)
		if (more) {
			const uint32_t over = (last - first) % parts, wanted = over ? parts - over : 0;
			const uint32_t n = wanted < b->n - next ? wanted : b->n - next;
			only_proof(__CPROVER_assert(over ? n <= b->n - at_seam && n <= parts - over &&
				(at_seam + n == b->n || n + over == parts) : !n, "a seam copies just the missing blocks of one MCU");)
			lane_rest(a->list + last, b->list + next, n only_proof(, a->list + seam, b->list + at_seam, n));
			last += n;
			next += n;
			only_proof(__CPROVER_assert(last == seam + n && next == at_seam + n, "both pieces advance by the same number of blocks");)
		}
		only_proof(const uint32_t available = last - first;)
		last -= (last - first) % parts;
		only_proof(__CPROVER_assert(last - first <= available && available - (last - first) < parts && !((last - first) % parts),
			"the join keeps precisely the whole MCUs");)
		only_proof(uint32_t skip_cut;)
		const uint32_t stop = lane_spans(a, first, last only_proof(, &skip_cut, begin, available - available % parts));
		all += (stop - first) / parts;
		lanes.start = block_bit(a, stop);
		only_proof(given += (stop - begin) / parts;
			__CPROVER_assert(all == given && lanes.start == FIRST_PLACE - ITEM_PLACE(AT_JOIN(a, stop), LANES_WIDE),
				"the count and next bit end at the last span returned");)
		if (!more || next == b->n || stop != last)
			break;
		only_proof(__CPROVER_assert(more && next < b->n && stop == last, "the next piece follows a complete splice");
			begin = next; piece = a->next;)
		first = next;
		k = a->next;
	}
	return all;
}

/* Move the bytes that are left to the end. Meaning: z3 */
INLINE void
drop_used(uint32_t gone)
PROMISE(
	needs(gone <= lanes.filled && lanes.filled <= DATA_ROOM)
	writes(lanes.filled, whole(lane_bytes))
	gives(lanes.filled == before(lanes.filled) - gone)
	SCAN_MEANS(
		needs(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff))
		gives(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff))
	)
)
{
	lanes.filled -= gone;
	memmove(lane_bytes + DATA_ROOM - lanes.filled, lane_bytes + DATA_ROOM - lanes.filled - gone, lanes.filled);
}

/* Keep marker i of the list if it wasn't passed with these bytes. `marks` of those in front of it were kept. Returns how many there are then. Meaning: separate */
INLINE uint32_t
keep_mark(uint32_t i, uint32_t marks, uint32_t gone)
PROMISE(
	needs(marks <= i && i < lanes.marks && lanes.marks <= MOST_MARKS && gone <= DATA_ROOM && lanes.filled <= DATA_ROOM - gone)
	writes(lanes.mark[marks] SCAN_ALSO(said_place))
	gives(returned >= marks && returned <= i + 1)
	SCAN_MEANS(
		needs(SCAN_NOT_YET(i, lanes.marks, lanes.mark, lanes.filled + gone) && SCAN_KEPT(i, marks, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
		needs(SCAN_KEPT_IN_ORDER(i, marks, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
		gives(SCAN_NOT_YET(i + 1, lanes.marks, lanes.mark, lanes.filled + gone) && SCAN_KEPT(i + 1, returned, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
		gives(SCAN_KEPT_IN_ORDER(i + 1, returned, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
	)
)
{
	jpeg_says_listed(i, lanes.mark[i], marks, lanes.marks, lanes.filled + gone);
	if (lanes.mark[i] > gone || (lanes.mark[i] == gone && !lanes.restart))
		lanes.mark[marks++] = lanes.mark[i] - gone;
	return marks;
}

/* Remove the restart markers that were passed with these bytes. Meaning: z3 */
INLINE void
drop_marks(uint32_t gone)
PROMISE(
	needs(lanes.marks <= MOST_MARKS && gone <= DATA_ROOM && lanes.filled <= DATA_ROOM - gone)
	writes(lanes.marks, bytes(lanes.mark, sizeof(lanes.mark)) SCAN_ALSO(said_place))
	gives(lanes.marks <= before(lanes.marks))
	SCAN_MEANS(
		needs(SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled + gone) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled + gone))
		gives(SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		gives(SCAN_KNOWN(SCAN_LISTED(lanes.marks) || !SCAN_LISTED(before(lanes.marks)) ||
			said_scan.passed - said_scan.marked > lanes.filled || (lanes.restart && said_scan.passed - said_scan.marked == lanes.filled)))
	)
)
{
	uint32_t marks = 0;
	for (uint32_t i = 0; i < lanes.marks; i++)
	LOOP(
		writes(i, marks, bytes(lanes.mark, sizeof(lanes.mark)) SCAN_ALSO(said_place))
		keeps(marks <= i && i <= lanes.marks)
		SCAN_MEANS(
			keeps(SCAN_NOT_YET(i, lanes.marks, lanes.mark, lanes.filled + gone) && SCAN_KEPT(i, marks, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
			keeps(SCAN_KEPT_IN_ORDER(i, marks, lanes.marks, lanes.mark, lanes.filled + gone, gone, lanes.restart))
		)
		lessens(lanes.marks - i)
	)
		marks = keep_mark(i, marks, gone);
	lanes.marks = marks;
}

/* Remove the data that was read. */
INLINE void
lanes_drop(void)
PROMISE(
	needs(LANE_NUMBERS)
	writes(lanes.filled, lanes.start, lanes.marks, whole(lane_bytes), bytes(lanes.mark, sizeof(lanes.mark)) SCAN_ALSO(said_place))
	gives(LANE_NUMBERS && lanes.start < 8)
	SCAN_MEANS(
		needs(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		gives(SCAN_HOLDS(lane_bytes, DATA_ROOM - lanes.filled, DATA_ROOM, 0, 0xff) && SCAN_MARKS(lanes.marks, lanes.mark, lanes.filled) && SCAN_IN_ORDER(lanes.marks, lanes.mark, lanes.filled))
		gives(before(lanes.start) > 8 * before(lanes.filled) || (lanes.filled == before(lanes.filled) - (before(lanes.start) >> 3) && lanes.start == (before(lanes.start) & 7)))
		gives(SCAN_KNOWN(SCAN_LISTED(lanes.marks) || !SCAN_LISTED(before(lanes.marks)) ||
			said_scan.passed - said_scan.marked > lanes.filled || (lanes.restart && said_scan.passed - said_scan.marked == lanes.filled)))
	)
)
{
	const uint32_t read = lanes.start >> 3, gone = read < lanes.filled ? read : lanes.filled;
	lanes.start &= 7;
	drop_used(gone);
	drop_marks(gone);
}

/* In promises: what a lane has before it begins, whether lane k did when it's the turn of lane i, and that no piece has a block yet */
#define LANE_NEW(k) (lane_room[k] == LIST_FULL(k) && lanes.piece[k].list == LIST_FROM(k) && lanes.piece[k].n == 0)
#define BEGUN(k) (i > (k) ? LANE_OWNS(k) : LANE_NEW(k))
#define OWN_NEW(i) (!OWN_ANY || any_piece == OWN_LANE)
#define OWN_BEGUN(i) (!said_sure || (OWN_NEW(i) && ((i) > OWN_LANE ? OWN_TURN && OWN_NEXT(0) && lane_piece[OWN_LANE] == OWN_LANE : !LANE_FOLLOWED && !LANE_ACTIVE(OWN_LANE))))

/* Give each lane a piece of the data with so many bytes. They start behind a
 * restart marker if there is one near. Proof: open-steps; separate; no-tables */
INLINE void
lanes_split(uint32_t each)
PROMISE(
	needs(LANE_NUMBERS && LANE_LISTS && LANE_ROOMS && each <= LANE_BYTES && OWN_ORDER && !LANE_FOLLOWED)
	writes(LANE_PIECES, whole(lane_room); said_sure: SAID_EVENT)
	gives(LANE_NUMBERS && LANES_FIT && LANES_OWN && OWN_TURN && OWN_NEXT(0))
)
{
	uint32_t mark = 0;
	lanes.pieces = LANES;
	lanes.active = 0;
	for (int i = 0; i < LANES; i++)
	LOOP(
		writes(i, mark, bytes(lanes.piece, sizeof(lanes.piece)), whole(lane_room))
		keeps(i >= 0 && i <= LANES && (i <= 0 || LANE_NEW(0)) && (i <= 1 || LANE_NEW(1)) && (i <= 2 || LANE_NEW(2)) && (i <= 3 || LANE_NEW(3)))
		lessens(LANES - i)
	)
	{
		LanePiece *const a = &lanes.piece[i];
		*a = (LanePiece) { .list = list_start(i), .met = NONE, .first = i ? i * each * 8 : lanes.start, .sure = !i,
			.before = i ? i - 1 : NONE, .next = i + 1 < LANES ? i + 1 : NONE, .limit = (i + 1) * each * 8 };
		while (mark < lanes.marks && mark_bit(mark) < a->first)
		LOOP(writes(mark) keeps(mark >= entered(mark)) lessens(lanes.marks - mark))
			mark++;
		if (i && mark < lanes.marks && mark_bit(mark) < (i * 2 + 1) * each * 4) {
			a->first = mark_bit(mark);
			a->sure = 1;
		}
		/* Behind a marker */
		a->cuts = i ? a->sure : lanes.restart;
		if (i)
			a[-1].limit = a->first;
		lane_room[i] = list_start(i) + lanes_list() - ROUNDS - 2;
	}
	memset(lane_to, 0, sizeof(lane_to));
	EACH_LANE_KEEPS(LANE_NUMBERS && lanes.pieces == LANES && lanes.active < 1u << i && BEGUN(0) && BEGUN(1) && BEGUN(2) && BEGUN(3) && OWN_BEGUN(i), LANE_PIECES; said_sure: SAID_EVENT)
		lane_begins(i, i);
}

/* All rounds of a turn, as long as no lane is lost. Returns how many there were. Proof: closed-tables; separate; no-tables */
INLINE int
lanes_go_on(void)
PROMISE(
	needs(LANES_FIT && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES && ROOMS_APART && !lanes.lost)
	needs(!LANE_FOLLOWED || (TABLES_KNOWN(LANES_WIDE) && CODES_KNOWN(LANES_WIDE) && said_round == 0 && ROUND_BEGINS(LANES_WIDE)))
	writes(ROUNDS_WRITE, whole(lane_x); lanes.values: whole(lane_slots); LANE_FOLLOWED: SAID_LOOKS, SAID_LOOKED, said_from, whole(&said_item))
	gives(returned >= 0 && returned <= ROUNDS && ROUNDS_OVER(returned))
	gives(STAYS_OUTSIDE_ALL)
)
{
	int round = 0;
	while (round < ROUNDS && !lanes.lost)
	LOOP(
		writes(round, ROUNDS_WRITE HIDDEN(whole(lane_x)); lanes.values: whole(lane_slots); LANE_FOLLOWED: SAID_LOOKS, SAID_LOOKED, said_from, whole(&said_item))
		keeps(round >= 0 && round <= ROUNDS && STAYED_OUTSIDE_ALL && ROUNDS_OVER(round))
		lessens(ROUNDS - round)
	)
	{
		round = lanes.values ? wide_turn(round) : narrow_turn(round);
		if (round < ROUNDS)
			lanes_full(round++);
	}
	return round;
}

/* One turn of all lanes. Proof: closed-tables; separate; parts 2 */
INLINE void
lanes_turn(void)
PROMISE(
	needs(LANE_NUMBERS && LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES && LANES_FIT && LANES_OWN)
	needs(OWN_ORDER && OWN_TURN && OWN_NEXT(0) && OWN_CODES && OWN_LANE_TABLES)
	writes(LANES_TURN; lanes.values: whole(lane_slots); said_sure: SAID_TURN)
	gives(LANE_NUMBERS && LANES_FIT && LANES_OWN && FOUND_STAYS)
	gives(OWN_TURN && OWN_NEXT(0))
)
{
	lanes.lost = 0;
	if (lanes.values)
		lanes_clear();
	const int round = lanes_go_on();
	if (lanes.values)
		lanes_odd_values(round);
	lanes.rounds += ROUNDS;
	for (uint32_t events = lanes_check() & lanes.active & ((1 << LANES) - 1); events; events &= events - 1)
	LOOP(
		writes(events, LANE_PIECES; lanes.values: whole(lane_slots); said_sure: SAID_EVENT, SAID_STEPS, said.first, SAID_PLACE)
		keeps(events < 1 << LANES && !(events & ~lanes.active) && LANE_NUMBERS && LANES_FIT && LANES_OWN)
		keeps(ALL_FOUND_YET(events) && ROOMS_YET(events) && OWN_TURN && OWN_NEXT(events))
		lessens(events)
	)
		lane_event(__builtin_ctz(events));
}

/* Find the next MCUs. Returns 0 if the rest has to be read in another way. Proof: closed-tables; separate */
STEP int
lanes_next(const uint8_t *data, size_t size)
PROMISE(
	needs(object(data, size) && LANE_DATA(size) && LANE_NUMBERS && lanes.most <= LANE_BYTES)
	needs(LANE_LISTS && LANE_SLOTS && LANE_STEPS && LANE_CODES && LANE_ROOMS)
	needs(OWN_CODES && OWN_LANE_TABLES)
	writes(LANES_NEXT; lanes.values: whole(lane_slots); said_sure: SAID_TURN)
	gives(LANE_DATA(size) && LANE_NUMBERS && lanes.most <= LANE_BYTES && lanes.spans >= 0 && lanes.spans <= MOST_SPANS)
	gives(!returned || lanes.spans)
)
{
	SAYS_NOBODY();
	lanes_drop();
	/* The lists should have enough room. The last lane reads somewhat more. */
	uint32_t each = lanes_list() / 2 * lanes.density / 8;
	each = each < lanes.most ? each : lanes.most;
	lanes_fetch(data, size, LANES * each + LANE_OVERLAP);
	lanes.spans = 0;
	if (lanes.filled < lane_limits.least)
		return 0;
	if (each > lanes.filled / LANES)
		each = lanes.filled / LANES;
	lanes.rounds = lanes.repeated = lanes.odd = 0;
	lanes_split(each);
	for (int turns = 0; lanes.active && turns < MOST_TURNS; turns++)
	LOOP(
		writes(turns, LANES_TURN; lanes.values: whole(lane_slots); said_sure: SAID_TURN)
		keeps(turns >= 0 && turns <= MOST_TURNS && LANE_NUMBERS && LANES_FIT && LANES_OWN)
		keeps(OWN_TURN && OWN_NEXT(0))
		lessens(MOST_TURNS - turns)
	)
		lanes_turn();
	SAYS_ALL_DONE();
	const uint32_t all = lanes_join();
	if (all)
		lanes.density = (uint64_t) lanes.start * 7 / ((uint64_t) 8 * all * lanes.parts) | 1;
	/* If the lists were too short, the work of other lanes was in vain. */
	const uint32_t most = lanes.start < LANES * each * 4 ? each / 4 + 1 : 2 * each;
	lanes.most = most < lane_limits.most ? most : lane_limits.most;
	return all;
}

/* Prepare the tables for the parts of an MCU, whose codes and steps are given. Proof: open-steps */
static void
lanes_ready(void)
PROMISE(
	needs(lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && LANE_STEPS)
	writes(whole(lane_part), whole(lane_tables), whole(lane_masks) ALSO(tables_say) ALSO(codes_say) ALSO(ready_say))
	gives(BLOCKS_READY(LANES_WIDE) && PARTS_FOLLOW)
)
{
	for (int n = 0; n < 64; n++)
	LOOP(
		writes(n, whole(lane_part), whole(lane_tables), whole(lane_masks))
		keeps(n >= 0 && n <= 64)
		keeps(any_in_list < 0 || any_in_list >= n || lane_part[any_in_list] == any_in_list % lanes.parts)
		keeps(every(k, 64, k >= n || (lane_part[k] <= k && lane_part[k] < lanes.parts && (k >= lanes.parts || lane_part[k] == k) && (k >= n || lane_part[lane_part[k] & 63] == lane_part[k]))))
		keeps((any_mask & 63) >= n || MASK_RIGHT(any_mask, LANES_WIDE))
		lessens(64 - n)
	)
	{
		const int part = lane_part[n] = n % lanes.parts;
		for (int kind = 0; kind < 4; kind++)
		LOOP(
			writes(kind, whole(lane_tables), whole(lane_masks))
			keeps(kind >= 0 && kind <= 4)
			keeps((any_mask & 63) > n || ((any_mask & 63) == n && any_mask >> 6 >= kind) || MASK_RIGHT(any_mask, LANES_WIDE))
			lessens(4 - kind)
		)
		{
			lane_tables[kind * 64 + n] = (LaneTables) { (uint32_t) (uintptr_t) steps_of(part, kind), (uint32_t) (uintptr_t) steps_of(part, 1) };
			lane_masks[kind * 64 + n] = lane_shifts() | from_low(kind ? PLAIN : PLAIN | LEFT_MASK);
		}
	}
}

#ifdef CBMC
#include "proofs/memory/lane-changes.h"
#endif

/* Find those of eight changes that are in no table, and read them. from: where the
 * number of the first block is in the lists, n: how many of them there are.
 * Proof: values; no-tables; separate; parts 4 */
INLINE void
strange_changes(uint32_t from, int n, vec changes, int16_t *out only_proof(, uint32_t watch))
PROMISE(
	needs(n >= 1 && LANE_LISTS && LANE_CODES && from <= lanes.room - 8 && object(out, 8 * sizeof(*out)))
	writes(bytes(out, 8 * sizeof(*out)))
	gives(DELTA_BATCH(before, 0u))
)
{
	for (unsigned found = wasm_i16x8_bitmask(wasm_i16x8_eq(changes, SPLAT16(LONG_CHANGE))); __builtin_expect(found, 0); found &= found - 1)
	LOOP(
		writes(found, bytes(out, 8 * sizeof(*out)))
		keeps(found < 1 << 8 && DELTA_BATCH(entered, found))
		lessens(found)
	)
	{
		const int k = __builtin_ctz(found);
		if (k < n) {
			const uint64_t x = lane_lists[from + k], bits = lane_bits(bit_of(x));
			out[k] = difference(long_dc(dc_of(lane_part[block_of(x)]), bits), bits);
		}
		only_proof(__CPROVER_assert(k >= n || DELTA_LONG(lane_lists[from + k], out[k]),
			"the selected long DC code replaces its sentinel");)
	}
}

/* How much the first coefficients of n blocks change, by the sums in the lists. Proof: values; tables; separate */
INLINE void
sum_changes(uint32_t from, int n, int16_t *out)
PROMISE(
	needs(n >= 1 && n <= 64 * MCU_BLOCKS && LANE_LISTS && LANE_CODES && from <= lanes.room - n - 16)
	needs(object(out, sizeof(*out) * (n + 7)))
	writes(whole(out))
	gives(DELTA_RIGHT(DELTA_FULL(from, n), DELTA_WIDE(from, n), out[DELTA_AT(n)]))
)
{
	const uint64_t *const list = lane_lists + from;
	/* The sums are in the second quarter of a number. */
#define SUMS(p) wasm_i16x8_shuffle(wasm_i16x8_shuffle(wasm_v128_load(p), wasm_v128_load((p) + 2), 1, 5, 9, 13, 1, 5, 9, 13), \
	wasm_i16x8_shuffle(wasm_v128_load((p) + 4), wasm_v128_load((p) + 6), 1, 5, 9, 13, 1, 5, 9, 13), 0, 1, 2, 3, 8, 9, 10, 11)
	vec v = SUMS(list);
	for (int i = 0; i < n; i += 8)
	LOOP(
		writes(i, v, whole(out))
		keeps(i >= 0 && i < n + 8 && !(i & 7))
		keeps(DELTA_STILL(v, (uint32_t) i))
		keeps(DELTA_AT(n) >= (uint32_t) i || DELTA_RIGHT(DELTA_FULL(from, n), DELTA_WIDE(from, n), out[DELTA_AT(n)]))
		lessens(n + 8 - i)
	)
	{
		const vec next = SUMS(list + i + 8), changes = wasm_i16x8_sub(wasm_i16x8_shuffle(v, next, 1, 2, 3, 4, 5, 6, 7, 8), v);
		wasm_v128_store(out + i, changes);
		only_proof(__CPROVER_assert(DELTA_AT(n) - (uint32_t) i >= 8 ||
			DELTA_VECTOR(changes, DELTA_AT(n) - (uint32_t) i) == DELTA_WIDE(from, n),
			"eight differences use the sums of adjacent blocks");)
		strange_changes(from + i, n - i, changes, out + i only_proof(, DELTA_AT(n) - (uint32_t) i));
		v = next;
	}
#undef SUMS
}

/* Look up the changes of one part of each MCU, whose table is given. Proof: separate */
INLINE void
part_changes(const uint64_t *list, const int16_t *changes, uint32_t part, uint32_t parts, uint32_t n, int16_t *out)
PROMISE(
	needs(n >= 1 && n <= 64 * MCU_BLOCKS && parts >= 1 && parts <= MCU_BLOCKS && part < parts)
	needs(object(list, sizeof(*list) * n) && object(changes, sizeof(*changes) * TABLE) && object(out, sizeof(*out) * n))
	writes(whole(out))
	gives(DELTA_PART(before, n))
)
{
#define CHANGE(k) out[i + (k)] = changes[list[i + (k)] >> AT_SEEN & (TABLE - 1)]
	uint32_t i = part;
	for (; i + 3 * parts < n; i += 4 * parts)
	LOOP(writes(i, whole(out)) keeps(i <= n + parts && i % parts == part) keeps(DELTA_PART(entered, i)) lessens(n + 4 * parts - i))
	{
		CHANGE(0);
		CHANGE(parts);
		CHANGE(2 * parts);
		CHANGE(3 * parts);
	}
	for (; i < n; i += parts)
	LOOP(writes(i, whole(out)) keeps(i <= n + parts && i % parts == part) keeps(DELTA_PART(entered, i)) lessens(n + parts - i))
		CHANGE(0);
#undef CHANGE
}

/* How much the first coefficients of n blocks change, by the next bits that are
 * in the lists. Proof: z3; separate */
INLINE void
short_changes(uint32_t from, int n, int16_t *out)
PROMISE(
	needs(n >= 1 && n <= 64 * MCU_BLOCKS && LANE_LISTS && LANE_STEPS && from <= lanes.room - n)
	needs(lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && object(out, sizeof(*out) * (n + 7)))
	writes(whole(out))
	gives(out[DELTA_AT(n)] == DELTA_SHORT(from, n))
)
{
	const uint32_t parts = lanes.parts;
	for (uint32_t part = 0; part < parts; part++)
	LOOP(
		writes(part, whole(out))
		keeps(part <= parts && (DELTA_AT(n) % parts >= part || out[DELTA_AT(n)] == DELTA_SHORT(from, n)))
		lessens(parts - part)
	)
		part_changes(lane_lists + from, changes_of(part), part, parts, n, out);
}

/* How much the first coefficients of n blocks change, from this number in the
 * lists on. out has room for up to seven more. Proof: values; no-tables; separate; parts 4 */
STEP void
lanes_changes(uint32_t from, int n, int16_t *out)
PROMISE(
	needs(n >= 1 && n <= 64 * MCU_BLOCKS && LANE_LISTS && LANE_STEPS && LANE_CODES && from <= lanes.room - n - 16)
	needs(lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && object(out, sizeof(*out) * (n + 7)))
	writes(whole(out))
	gives(DELTA_RIGHT(DELTA_FULL(from, n), lanes.values ? DELTA_WIDE(from, n) : DELTA_SHORT(from, n), out[DELTA_AT(n)]))
)
{
	if (lanes.values) {
		sum_changes(from, n, out);
		return;
	}
	short_changes(from, n, out);
	for (int i = 0; i < n; i += 8)
	LOOP(
		writes(i, whole(out))
		keeps(i >= 0 && i < n + 8 && !(i & 7))
		keeps(DELTA_AT(n) >= (uint32_t) i ? out[DELTA_AT(n)] == DELTA_SHORT(from, n) :
			DELTA_RIGHT(DELTA_FULL(from, n), DELTA_SHORT(from, n), out[DELTA_AT(n)]))
		lessens(n + 8 - i)
	)
		strange_changes(from + i, n - i, wasm_v128_load(out + i), out + i only_proof(, DELTA_AT(n) - (uint32_t) i));
}

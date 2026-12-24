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
 * that is unusual or wrong is left to the reader of single codes. */
#pragma once
#include "jpeg-steps.h"

/* ---- The state ---- */

enum {
	LANE_BYTES = 16384,            /* the largest part of the data for a lane at first */
	LANE_BLOCKS = 4096,            /* the most blocks that it can find */
	LIST_ROOM = 256,               /* The kernel writes numbers of other kinds behind those of blocks. */
	SLOT = 128,                    /* bytes for the values of a block */
	IN_SLOT = 64 * SLOT - 1,       /* the bits of a lane that tell where to put a value */
	SLOT_BLOCKS = 1024,            /* the most blocks of a lane that have them */
	SLOT_ROOM = 64,
	MOST_LARGE = 7,                /* values with more than eight bits in a slot */
	MOST_PIECES = 4 * LANES,
	MOST_MARKS = 512,
	PIECE_CUTS = 64,               /* the most restart markers in a piece */
	LANE_OVERLAP = 1024,
	DATA_BYTES = LANES * LANE_BYTES + LANE_OVERLAP + 32,
	DATA_MARGIN = 512,             /* more than a turn reads */
	MCU_BLOCKS = 10,
};

/* These only decide how fast it is. The test has small files, so it takes other
 * numbers. */
typedef struct {
	int blocks, bytes, interval;   /* The lanes are not worth it for less of a scan, or between restart markers, */
	int short_blocks;              /* or for blocks of less bytes. This is for two of them. */
	int loss;                      /* This much ends them, see lanes_loss(). */
	int least, share;              /* bytes to find any MCUs, and to give a lane a part of what another one has */
	int first, most;               /* bytes for a lane, up to LANE_BYTES */
	int list, marks, cuts, pieces; /* up to those above */
} LaneLimits;
#ifndef LANE_LIMITS
static const LaneLimits lane_limits = {
	.blocks = 4096, .bytes = 16384, .interval = 64, .short_blocks = 7, .loss = 400000, .least = 1024, .share = 2048, .first = 1024, .most = LANE_BYTES,
	.list = LANE_BLOCKS, .marks = MOST_MARKS, .cuts = PIECE_CUTS, .pieces = MOST_PIECES,
};
#else
static LaneLimits lane_limits;
#endif

/* The data is read in pieces, by one of the lanes each. It has a list with its
 * number at the start of each block. Bits are counted from the start of the
 * data in memory. */
typedef struct LanePiece {
	uint64_t *list;
	uint8_t *slots;
	int n;                         /* the last block, which isn't complete */
	uint32_t stop;                 /* the bit of the next restart marker, or the end */
	uint32_t first, limit;         /* where this and the next piece start */
	int sure;                      /* that was no guess */
	int found;                     /* the one before has come to one of its blocks */
	int met;                       /* it has come to this block of the next one, or -1 */
	int seen, other;               /* compared blocks of this and the next one */
	int mark;                      /* the next restart marker */
	int cuts, cut[PIECE_CUTS];     /* blocks behind restart markers */
	struct LanePiece *before, *next;
} LanePiece;

/* MCUs one behind the other. There is one more item behind them. */
typedef struct {
	const uint64_t *list;
	const uint8_t *slots;
	int left;
	int restart;                   /* there is a marker in front of them */
} Span;

typedef struct { uint32_t first, then; } LaneTables;

/* All readers share these, but only during a call. At constant addresses, V8
 * has less to check. */
static struct {
	const Codes *dc[MCU_BLOCKS], *ac[MCU_BLOCKS];
	const uint64_t *steps[MCU_BLOCKS];
	int parts;                     /* blocks of an MCU */
	int values;                    /* bytes for the values of a block, or 0 if they aren't needed */
	int last;                      /* the last coefficient that matters */
	uint32_t filled;               /* bytes of the data */
	size_t first, pos;             /* in the file: the first one, and what is next */
	int over;                      /* the marker behind the data was found */
	int interval, restarts;
	uint32_t mark[MOST_MARKS + 1]; /* bytes in front of restart markers */
	int marks;
	uint32_t start;                /* the bit where the next MCU starts */
	int restart;                   /* there is a marker in front of it */
	int density;                   /* bits of a block, but rather too few */
	uint32_t most;                 /* bytes for a lane */
	LanePiece piece[MOST_PIECES];
	int pieces;
	int active;                    /* the lanes that have one, as bits */
	int lost;                      /* those which can't go on */
	Span span[MOST_MARKS + MOST_PIECES];
	int spans;
	/* What the last MCUs took: rounds, those that had to be repeated, and
	 * rounds of a lane with a value that is in no table */
	uint32_t rounds, repeated, odd;
} lanes;
static LanePiece *lane_piece[LANES];
/* The numbers now, before the last round, and at the start of a turn. Which
 * ones are too low, where the first block of an MCU belongs in the list, and
 * where there is no more room for it */
static uint64_t lane_x[LANES], lane_before[LANES], lane_was[LANES], lane_least[LANES];
static uint32_t lane_to[LANES], lane_room[LANES];
/* Where the values of the first block of an MCU belong, and from where on
 * there is nothing yet */
static uint8_t *lane_slot[LANES], *lane_clean[LANES];
/* What the lanes find: the lists and, if there are values, the slots. This
 * memory is only there while a scan is read. */
static uint64_t *lane_lists[LANES];
static uint8_t *lane_slots[LANES];
static uint64_t lane_idle[LIST_ROOM] __attribute__((aligned(16)));
/* The value of coefficient k of a block is 127 - k bytes behind its start.
 * What the kernel writes for others behind the last one is at 15 or more. In
 * front of that is what doesn't fit, see lane_value(). */
static uint8_t lane_idle_slots[SLOT_ROOM * SLOT] __attribute__((aligned(SLOT)));
/* The numbers at the end of each round of a turn */
static uint64_t lane_log[ROUNDS][LANES] __attribute__((aligned(16)));
/* By the kind and the number of a block: the tables for the first lookup of a
 * round and the others, and the bits that a round sets at its end. The first
 * lookup of a block can start with none of its coefficients. */
static LaneTables lane_tables[4 * 64] __attribute__((aligned(16)));
static uint64_t lane_masks[4 * 64] __attribute__((aligned(16)));
static uint8_t lane_part[64];
/* The bytes of a group that stay if some of them are removed, in reverse order */
static uint8_t lane_kept[256][8];
static uint8_t lane_bytes[DATA_MARGIN + DATA_BYTES + 16] __attribute__((aligned(16)));
#define DATA_END (lane_bytes + DATA_MARGIN + DATA_BYTES)
/* A number has only 25 bits for the place, so the data has to be below 4 MiB.
 * With sanitizers it's not, and places start where the data does. */
#if __has_feature(address_sanitizer)
#define PLACES (uint32_t) (uintptr_t) lane_bytes
#else
#define PLACES 0
#endif
#define FIRST_PLACE (((uint32_t) (uintptr_t) DATA_END - PLACES) * 8 - 1 - AHEAD)

/* The most blocks that a lane has room for, and that it finds */
INLINE int
lanes_blocks(void)
{
	return lanes.values ? SLOT_BLOCKS : LANE_BLOCKS;
}

INLINE int
lanes_list(void)
{
	const int room = lanes_blocks();
	return room < lane_limits.list ? room : lane_limits.list;
}

/* Bytes for the lists and slots, a multiple of SLOT, which is their alignment */
INLINE size_t
lanes_size(void)
{
	return LANES * ((lanes_blocks() + LIST_ROOM) * sizeof(uint64_t) + (lanes.values ? (SLOT_BLOCKS + SLOT_ROOM) * SLOT : 0));
}

INLINE void
lanes_place(uint8_t *memory)
{
	for (int i = 0; i < LANES; i++) {
		lane_lists[i] = (uint64_t *) memory;
		memory += (lanes_blocks() + LIST_ROOM) * sizeof(uint64_t);
	}
	for (int i = 0; i < LANES; i++)
		lane_slots[i] = lanes.values ? memory + i * (SLOT_BLOCKS + SLOT_ROOM) * SLOT : lane_idle_slots;
}

INLINE uint64_t
lane_at(uint32_t bit, int part, uint32_t sum)
{
	return (uint64_t) (FIRST_PLACE - bit) << AT_PLACE | ROOM | (sum & SUM_MASK) | PLAIN | part << AT_BLOCK | LEFT_MASK;
}

INLINE uint32_t
bit_of(uint64_t x)
{
	return FIRST_PLACE - (uint32_t) (x >> AT_PLACE);
}

INLINE uint64_t
load_place(uint32_t place)
{
	return load64((const uint8_t *) (uintptr_t) (PLACES + (place >> 3)));
}

/* At least 57 bits from this one on */
INLINE uint64_t
lane_bits(uint32_t bit)
{
	return ~load64(DATA_END - 8 - (bit >> 3)) << (bit & 7);
}

/* ---- The data ---- */

/* Remove the zero behind each 0xff, until there are this many bytes, or a marker
 * that isn't one of the expected restart markers. */
STEP void
lanes_fetch(const uint8_t *data, size_t size, uint32_t enough)
{
	const uint8_t *p = data + lanes.pos, *const first = data + lanes.first, *const stop = data + size;
	uint8_t *out = DATA_END - lanes.filled;
	const uint8_t *const low = DATA_END - enough;
	const vec ones = SPLAT8(-1), zero = wasm_i8x16_const_splat(0);
	const vec reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
	while (!lanes.over && out >= low && p < stop) {
		if (p > first) {
			for (; out >= low && stop - p >= 16; p += 16) {
				const vec v = wasm_v128_load(p), behind = wasm_i8x16_eq(wasm_v128_load(p - 1), ones);
				if (__builtin_expect(!wasm_v128_any_true(behind), 1)) {
					out -= 16;
					wasm_v128_store(out, wasm_i8x16_swizzle(wasm_v128_xor(v, ones), reverse));
					continue;
				}
				const vec none = wasm_i8x16_eq(v, zero);
				if (wasm_v128_any_true(wasm_v128_andnot(behind, none)))
					break;
				const unsigned gone = wasm_i8x16_bitmask(wasm_v128_and(behind, none));
				const vec w = wasm_v128_xor(v, ones);
				wasm_v128_store64_lane(out - 8, wasm_i8x16_swizzle(w, wasm_v128_load64_zero(lane_kept[gone & 255])), 0);
				out -= 8 - __builtin_popcount(gone & 255);
				wasm_v128_store64_lane(out - 8, wasm_i8x16_swizzle(high_halves(w, w), wasm_v128_load64_zero(lane_kept[gone >> 8])), 0);
				out -= 8 - __builtin_popcount(gone >> 8);
			}
			/* What is behind this one decides whether it's data. */
			if (p[-1] == 0xff) {
				p--;
				out++;
			}
			if (out < low || p == stop)
				break;
		}
		if (*p != 0xff) {
			*--out = ~*p++;
			continue;
		}
		/* Any number of 0xff can precede a marker. */
		const uint8_t *next = p + 1;
		while (next < stop && *next == 0xff)
			next++;
		if (next == stop)
			break;
		if (!*next) {
			*--out = 0;
			p = next + 1;
		}
		else if (lanes.interval && *next == 0xd0 + (lanes.restarts & 7)) {
			if (lanes.marks == lane_limits.marks)
				break;
			lanes.mark[lanes.marks++] = DATA_END - out;
			lanes.restarts++;
			p = next + 1;
		}
		else {
			lanes.over = 1;
			p = next;
		}
	}
	lanes.pos = p - data;
	lanes.filled = DATA_END - out;
	/* What follows is no code. */
	memset(out - 16, 0, 16);
}

/* ---- The kernel ---- */

/* The word of a lane, with its next bit at AHEAD */
INLINE uint64_t
lane_word(uint32_t place)
{
#if __has_feature(address_sanitizer)
	return __builtin_rotateright64(load_place(place), place & 7);
#else
	uint64_t w;
	uint32_t k;
	__asm__(GET "%[p]\n" TEE "%[k]\ni32.const 3\ni32.shr_u\ni64.load 0:p2align=0\n" GET "%[k]\ni32.const 7\ni32.and\ni64.extend_i32_u\ni64.rotr\n" SET "%[w]\n"
		: [w] "=r"(w), [k] "=&r"(k) : [p] "r"(place));
	return w;
#endif
}

#define EACH_LANE _Pragma("clang loop unroll(full)") for (int i = 0; i < LANES; i++)

/* The rounds of a turn from this one on, for all lanes. In each, a lane loads a
 * word and looks up three times. Then its number goes to the list. If a block
 * ended, that is where the next one starts. This stops in the round where one
 * has all of its coefficients, before the numbers go to the list. */
#if __has_feature(address_sanitizer)
/* This is what the assembly does. The tests with sanitizers can see it. */
INLINE int
lanes_rounds(int round, int wide)
{
	const int size = wide ? 16 : 8;
	do {
		uint32_t open = OPEN;
		EACH_LANE {
			uint64_t x = lane_x[i], w = lane_word(x >> AT_PLACE);
			const LaneTables t = lane_tables[INDEX_OF(x)];
			lane_before[i] = x;
			for (int look = 0; look < 3; look++) {
				const uint8_t *const entry = (const uint8_t *) (uintptr_t) (look ? t.then : t.first) + (w >> (AHEAD + 1 - WINDOW) & (TABLE - 1)) * size;
				if (wide)
					memcpy(lane_slot[i] + (x & IN_SLOT) - (SHOWN - 1), entry, SHOWN);
				const uint64_t step = load64(entry + size - 8);
				x -= step;
				w <<= step >> 32 & 63;
			}
			lane_x[i] = x;
			open &= x;
		}
		if (!open)
			break;
		EACH_LANE {
			if (wide)
				lane_log[round][i] = lane_x[i];
			lane_x[i] |= lane_masks[INDEX_OF(lane_x[i])];
			((uint64_t *) (uintptr_t) lane_to[i])[INDEX_OF(lane_x[i])] = lane_x[i];
		}
	} while (++round < ROUNDS);
	return round;
}
#else
/* V8 adds more instructions to what LLVM makes of C code here than there are
 * without them. All lanes have to go on side by side, too: the processor can't
 * wait for more than one of them. */
/* the word of a lane, with its next bit at AHEAD */
#define LANE_WORD GET "%[x]\ni64.const %[place]\ni64.shr_u\ni32.wrap_i64\n" TEE "%[k]\ni32.const 3\ni32.shr_u\n" \
	"i64.load 0:p2align=0\n" GET "%[k]\ni32.const 7\ni32.and\ni64.extend_i32_u\ni64.rotr\n" SET "%[w]\n"
/* the entry in the table with this address */
#define LANE_ENTRY(table, down, window) GET "%[w]\ni64.const %[" down "]\ni64.shr_u\ni64.const %[" window "]\ni64.and\ni32.wrap_i64\n" table \
	"i32.add\n" SET "%[k]\n"
/* x -= the step. Its upper half has the shift for the word at the bottom. */
#define LANE_STEP(at) GET "%[x]\n" GET "%[k]\ni64.load " at "\ni64.sub\n" SET "%[x]\n"
#define LANE_DROP(at) GET "%[w]\n" GET "%[k]\ni64.load32_u " at "\ni64.shl\n" SET "%[w]\n"
/* The values belong in front of the last ones. */
#define LANE_VALUES GET "%[x]\ni32.wrap_i64\ni32.const %[in_slot]\ni32.and\n" GET "%[slot]\ni32.add\n" \
	GET "%[k]\nv128.load 0:p2align=0\nv128.store64_lane 0:p2align=0, 0\n"
#define NARROW_LOOK(table) LANE_ENTRY(table, "down", "window") LANE_STEP("0")
#define NARROW_DROP LANE_DROP("4")
#define WIDE_LOOK(table) LANE_ENTRY(table, "down_wide", "window_wide") LANE_VALUES LANE_STEP("8")
#define WIDE_DROP LANE_DROP("12")
/* the tables for the first lookup of a round and for the others */
#define LANE_FIRST GET "%[t]\ni32.wrap_i64\n"
#define LANE_THEN GET "%[then]\n"
#define LANE_OTHERS GET "%[t]\ni64.const 32\ni64.shr_u\ni32.wrap_i64\n" SET "%[then]\n"
/* where a number belongs in the list, and what is known about its kind */
#define LANE_INDEX GET "%[x]\ni32.wrap_i64\ni32.const %[index]\ni32.shr_u\ni32.const %[most]\ni32.and\n" SET "%[k]\n"

#define LANE_CONSTANTS [place] "i"(AT_PLACE), [down] "i"(AHEAD + 1 - WINDOW - 3), [window] "i"(((1 << WINDOW) - 1) << 3), \
	[down_wide] "i"(AHEAD + 1 - WINDOW - 4), [window_wide] "i"(((1 << WINDOW) - 1) << 4), \
	[index] "i"(AT_BLOCK - 3), [most] "i"(255 << 3), [in_slot] "i"(IN_SLOT), [tables] "i"(lane_tables), [masks] "i"(lane_masks)

INLINE int
lanes_rounds(int round, int wide)
{
	uint64_t x[LANES], w[LANES], t[LANES];
	uint32_t then[LANES], slot[LANES], k;
	EACH_LANE {
		x[i] = lane_x[i];
		slot[i] = (uint32_t) (uintptr_t) lane_slot[i] - (SHOWN - 1);
		__asm__ volatile(LANE_INDEX GET "%[k]\ni64.load %[tables]\n" SET "%[t]\n" : [t] "=r"(t[i]), [k] "=&r"(k) : [x] "r"(x[i]), LANE_CONSTANTS);
	}
	do {
		EACH_LANE {
			lane_before[i] = x[i];
			__asm__ volatile(LANE_WORD : [w] "=r"(w[i]), [k] "=&r"(k) : [x] "r"(x[i]), LANE_CONSTANTS);
		}
		EACH_LANE
			if (wide)
				__asm__ volatile(WIDE_LOOK(LANE_FIRST) WIDE_DROP LANE_OTHERS
					: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k), [then] "=r"(then[i])
					: [t] "r"(t[i]), [slot] "r"(slot[i]), LANE_CONSTANTS : "memory");
			else
				__asm__ volatile(NARROW_LOOK(LANE_FIRST) NARROW_DROP LANE_OTHERS
					: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k), [then] "=r"(then[i]) : [t] "r"(t[i]), LANE_CONSTANTS);
		EACH_LANE
			if (wide)
				__asm__ volatile(WIDE_LOOK(LANE_THEN) WIDE_DROP
					: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k) : [then] "r"(then[i]), [slot] "r"(slot[i]), LANE_CONSTANTS : "memory");
			else
				__asm__ volatile(NARROW_LOOK(LANE_THEN) NARROW_DROP
					: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k) : [then] "r"(then[i]), LANE_CONSTANTS);
		EACH_LANE
			if (wide)
				__asm__ volatile(WIDE_LOOK(LANE_THEN)
					: [x] "+r"(x[i]), [k] "=&r"(k) : [w] "r"(w[i]), [then] "r"(then[i]), [slot] "r"(slot[i]), LANE_CONSTANTS : "memory");
			else
				__asm__ volatile(NARROW_LOOK(LANE_THEN)
					: [x] "+r"(x[i]), [k] "=&r"(k) : [w] "r"(w[i]), [then] "r"(then[i]), LANE_CONSTANTS);
		uint32_t open = OPEN;
		EACH_LANE
			open &= (uint32_t) x[i];
		if (__builtin_expect(!open, 0))
			break;
		if (wide)
			EACH_LANE
				lane_log[round][i] = x[i];
		EACH_LANE
			__asm__ volatile(LANE_INDEX GET "%[x]\n" GET "%[k]\ni64.load %[masks]\ni64.or\n" SET "%[x]\n"
				GET "%[k]\n" GET "%[to]\ni32.add\n" GET "%[x]\ni64.store 0\n" GET "%[k]\ni64.load %[tables]\n" SET "%[t]\n"
				: [x] "+r"(x[i]), [t] "=r"(t[i]), [k] "=&r"(k) : [to] "r"(lane_to[i]), LANE_CONSTANTS : "memory");
	} while (++round < ROUNDS);
	EACH_LANE
		lane_x[i] = x[i];
	return round;
}
#endif

STEP int
narrow_turn(int round)
{
	return lanes_rounds(round, 0);
}

/* The same with wide tables. Then the values go to the slots. */
STEP int
wide_turn(int round)
{
	return lanes_rounds(round, 1);
}

/* ---- Single codes ---- */

/* The value of a coefficient. If it has more than eight bits, the number of
 * its block in the list, `item`, tells that there are such values. The first
 * byte of the slot is how many. Then come their coefficients, and what doesn't
 * fit of the values. */
INLINE void
lane_value(uint8_t *at, uint64_t *item, int value)
{
	*at = value;
	if (value == (int8_t) value)
		return;
	uint8_t *const slot = (uint8_t *) ((uintptr_t) at & ~(uintptr_t) (SLOT - 1));
	const int n = *item & PLAIN ? 0 : *slot;
	*item &= ~(uint64_t) PLAIN;
	*slot = n + 1;
	if (n < MOST_LARGE) {
		slot[1 + n] = SLOT - 1 - (at - slot);
		slot[1 + MOST_LARGE + n] = value >> 8;
	}
}

/* Read the next code of a block that a lane is in. If values are needed, `slot`
 * and `list` are for the block with number 0. Returns 0 if there is no code, or
 * if the block has too many coefficients. */
static int
lane_step(uint64_t *lane, int part, uint8_t *slot, uint64_t *list)
{
	const Codes *const ac = lanes.ac[part];
	uint64_t x = *lane;
	switch (KIND_OF(x)) {
	case 0: {
		const uint64_t bits = lane_bits(bit_of(x));
		const unsigned e = long_dc(lanes.dc[part], bits);
		if (!e)
			return 0;
		x -= step(0, e & 63, 1, KIND + ((uint32_t) difference(e, bits) << AT_SUM));
		break;
	}
	case 3:
		x -= step(0, LATER, 0, -2 * KIND);
		break;
	case 2:
		/* Go back to the start of the code. */
		x = x - KIND + ((uint64_t) __builtin_clz(~(ac->limit[WINDOW] << 16)) << AT_PLACE);
		__attribute__((fallthrough));
	default: {
		const uint32_t e = slow_code(ac, lane_bits(bit_of(x)), 0);
		if (!e)
			return 0;
		if (STEP_OF(e) < STEP_END) {
			x -= step(0, e & 63, STEP_OF(e), 0);
			if (slot && (x & LEFT_MASK) >= 63) {
				uint8_t *const at = slot + (x & IN_SLOT) + 1;
				lane_value(at, list + BLOCK_OF(x), VALUE_OF(e));
				/* A lookup can have left a size here. */
				memset(at + 1, 0, STEP_OF(e) - 1);
			}
		}
		else
			x -= step(0, e & 63, 0, NEXT_BLOCK - KIND);
	}
	}
	const int left = x & LEFT_MASK;
	if (left < 63)
		return 0;
	if (left == 63)
		x += NEXT_BLOCK - KIND;
	*lane = x | lane_masks[INDEX_OF(x)];
	return 1;
}

/* Finish the round where the turn has stopped. There is no code for the end of
 * a block with all coefficients. So the tables can already have taken what
 * follows for one of its codes. Repeat the lookups before that, and read the
 * others one by one. */
STEP void
lanes_full(int round)
{
	const int wide = !!lanes.values;
	EACH_LANE {
		uint64_t x = lane_x[i];
		uint64_t *const list = (uint64_t *) (uintptr_t) lane_to[i];
		if (!((uint32_t) x & OPEN)) {
			x = lane_before[i];
			const int block = BLOCK_OF(x);
			const uint64_t *const steps = lanes.steps[lane_part[block]];
			while (BLOCK_OF(x) == block) {
				const uint32_t seen = lane_word((uint32_t) (x >> AT_PLACE)) >> (AHEAD + 1 - WINDOW) & (TABLE - 1);
				const uint64_t *const e = steps + ENTRIES(KIND_OF(x) * TABLE + seen);
				const uint64_t next = x - e[wide];
				if ((next & LEFT_MASK) >= 64 && next & PLAIN && (uint32_t) next != (uint32_t) x) {
					if (wide)
						memcpy(lane_slot[i] + (x & IN_SLOT) - (SHOWN - 1), e, SHOWN);
					x = next | ROOM;
				}
				else if (!lane_step(&x, lane_part[block], wide ? lane_slot[i] : NULL, list)) {
					lanes.lost |= 1 << i;
					break;
				}
			}
		}
		lane_log[round][i] = x;
		x |= lane_masks[INDEX_OF(x)];
		list[INDEX_OF(x)] = lane_x[i] = x;
	}
}

/* Which of 16 numbers aren't plain, as bits */
INLINE unsigned
not_plain(const uint64_t *x)
{
#define FLAGS(i) wasm_i32x4_shl(wasm_i32x4_shuffle(wasm_v128_load(x + (i)), wasm_v128_load(x + (i) + 2), 0, 2, 4, 6), 16)
	const vec a = wasm_i16x8_narrow_i32x4(FLAGS(0), FLAGS(4)), b = wasm_i16x8_narrow_i32x4(FLAGS(8), FLAGS(12));
#undef FLAGS
	return ~wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(a, b)) & 0xffff;
}

/* Read the values that are in no table. The lanes have passed them and left
 * their size, either where the value belongs or, if that was too far, in front
 * of up to eight zeros. */
STEP void
lanes_odd_values(int rounds)
{
	const uint32_t least = LEFT_MASK - 1 - lanes.last;
	for (int round = 0; round < rounds; round += 4) {
		unsigned odd = not_plain(lane_log[round]);
		if (rounds - round < 4)
			odd &= (1 << (rounds - round) * LANES) - 1;
		lanes.odd += __builtin_popcount(odd);
		for (; odd; odd &= odd - 1) {
			const int k = __builtin_ctz(odd), i = k % LANES;
			const uint64_t x = lane_log[round + k / LANES][i];
			uint8_t *const at = lane_slot[i] + (x & IN_SLOT) + 1;
			/* Behind the coefficients that are needed, this can be anything. */
			int size = *at & 15;
			if (__builtin_expect(!size, 0)) {
				uint8_t *const from = at + __builtin_ctz(wasm_i8x16_bitmask(wasm_i8x16_ne(wasm_v128_load(at), wasm_i8x16_const_splat(0))));
				size = *from & 15;
				*from = 0;
			}
			if ((x & LEFT_MASK) < least)
				continue;
			const uint32_t place = (uint32_t) (x >> AT_PLACE) + size;
			const uint64_t w = __builtin_rotateright64(load_place(place), place & 7) << (63 - AHEAD);
			lane_value(at, (uint64_t *) (uintptr_t) lane_to[i] + BLOCK_OF(x),
				(~(int) ((int64_t) w >> 63) & ((1 << size) - 1)) - (int) (w >> 1 >> (63 - size)));
		}
	}
}

/* Clear the slots that a turn can reach. */
STEP void
lanes_clear(void)
{
	const vec zero = wasm_i8x16_const_splat(0);
	EACH_LANE {
		uint8_t *p = lane_clean[i];
		uint8_t *const end = lane_slot[i] + (ROUNDS + MCU_BLOCKS + 1) * SLOT;
		/* The first coefficients don't matter here. */
		if (lanes.values == 32)
			for (; p < end; p += SLOT) {
				wasm_v128_store(p + SLOT - 17, zero);
				wasm_v128_store(p + SLOT - 33, zero);
			}
		else
			for (; p < end; p += SLOT) {
				wasm_v128_store(p + SLOT - 17, zero);
				wasm_v128_store(p + SLOT - 33, zero);
				wasm_v128_store(p + SLOT - 49, zero);
				wasm_v128_store(p + SLOT - 65, zero);
			}
		lane_clean[i] = p;
	}
}

/* Take over what a turn has found. Returns the lanes that need a closer look,
 * as bits. */
STEP int
lanes_check(void)
{
	int events = lanes.lost;
	EACH_LANE {
		const uint64_t x = lane_x[i];
		const uint32_t place = x >> AT_PLACE, block = BLOCK_OF(x), to = lane_to[i];
		/* Twelve ones are the start of a long code. No entry can stand for it. */
		const int ones = !(load_place(place) >> (place & 7) >> (AHEAD + 1 - WINDOW) & ((1 << WINDOW) - 1));
		if (__builtin_expect(ones | (x < lane_least[i]) | (x == lane_was[i]) | (to + (block << 3) > lane_room[i]), 0))
			events |= 1 << i;
		if (!(events >> i & 1)) {
			/* Start again with the lowest number. */
			const int whole = block - lane_part[block];
			lane_x[i] = lane_was[i] = x - ((uint32_t) whole << AT_BLOCK);
			lane_to[i] = to + (whole << 3);
			lane_slot[i] += whole * SLOT;
		}
	}
	return events;
}

/* ---- Unusual cases ---- */

/* Go on with the last block of the list, where x is. */
static void
lane_goes_on(int i, uint64_t x)
{
	const LanePiece *const a = lane_piece[i];
	const uint32_t next = a->stop < a->limit ? a->stop : a->limit;
	lane_x[i] = lane_was[i] = x;
	lane_to[i] = (uint32_t) (uintptr_t) (a->list + a->n - BLOCK_OF(x));
	lane_slot[i] = a->slots + (a->n - (int) BLOCK_OF(x)) * SLOT;
	lane_least[i] = (uint64_t) (FIRST_PLACE - next + 1) << AT_PLACE;
}

/* A block starts here. */
static void
lane_starts(int i, uint32_t bit, int part, uint32_t sum)
{
	LanePiece *const a = lane_piece[i];
	a->list[a->n] = lane_at(bit, part, sum);
	lane_goes_on(i, a->list[a->n]);
	lane_clean[i] = a->slots + a->n * SLOT;
}

/* Start with a piece behind a marker, or at a guess. */
static void
lane_begins(int i, LanePiece *a)
{
	lane_piece[i] = a;
	lanes.active |= 1 << i;
	int mark = 0;
	while (mark < lanes.marks && lanes.mark[mark] * 8 <= a->first)
		mark++;
	/* The first piece can start in front of a marker. Others have passed it. */
	if (!a->before && !lanes.restart && mark && lanes.mark[mark - 1] * 8 == a->first)
		mark--;
	a->mark = mark;
	a->stop = mark < lanes.marks ? lanes.mark[mark] * 8 : lanes.filled * 8;
	lane_starts(i, a->first, 0, 0);
}

/* This lane is done. It can take the second half of what another one still has
 * in front of it. Otherwise it reads only what stands for nothing. */
static void
lane_done(int i)
{
	lanes.active &= ~(1 << i);
	int from = -1;
	uint32_t rest = lane_limits.share * 8;
	for (int j = 0; j < LANES; j++)
		if (lanes.active >> j & 1 && bit_of(lane_x[j]) + rest < lane_piece[j]->limit) {
			rest = lane_piece[j]->limit - bit_of(lane_x[j]);
			from = j;
		}
	/* Its list has to fit behind the last one. */
	const int behind = lane_piece[i]->n + 1 + MCU_BLOCKS;
	uint64_t *const list = lane_piece[i]->list + behind;
	if (from < 0 || lanes.pieces == lane_limits.pieces || list + rest / lanes.density + 4 * ROUNDS > lane_lists[i] + lanes_list()) {
		lane_x[i] = lane_was[i] = lane_at(lanes.filled * 8 + 7, 0, 0);
		lane_to[i] = (uint32_t) (uintptr_t) lane_idle;
		lane_slot[i] = lane_clean[i] = lane_idle_slots;
		return;
	}
	LanePiece *const a = lane_piece[from], *const b = &lanes.piece[lanes.pieces++];
	uint32_t first = (bit_of(lane_x[from]) + rest / 2) & ~7u;
	int sure = 0;
	for (int k = a->mark; k < lanes.marks && lanes.mark[k] * 8 <= first + rest / 4; k++)
		if (lanes.mark[k] * 8 >= first - rest / 4) {
			first = lanes.mark[k] * 8;
			sure = 1;
			break;
		}
	*b = (LanePiece) { .list = list, .slots = lane_piece[i]->slots + behind * SLOT, .first = first, .limit = a->limit, .sure = sure, .cuts = sure, .met = -1, .before = a, .next = a->next };
	if (a->next)
		a->next->before = b;
	a->next = b;
	a->limit = first;
	const uint32_t next = a->stop < first ? a->stop : first;
	lane_least[from] = (uint64_t) (FIRST_PLACE - next + 1) << AT_PLACE;
	lane_begins(i, b);
}

/* Go on behind the next restart marker. The list has only whole MCUs. */
static void
lane_marker(int i, uint32_t sum)
{
	LanePiece *const a = lane_piece[i];
	if (a->mark == lanes.marks || a->cuts == lane_limits.cuts) {
		lane_done(i);
		return;
	}
	const uint32_t bit = a->stop;
	a->stop = ++a->mark < lanes.marks ? lanes.mark[a->mark] * 8 : lanes.filled * 8;
	a->sure = 1;
	a->cut[a->cuts++] = a->n;
	lane_starts(i, bit, 0, sum);
}

/* There is no block at this bit. Either the lane has started with a wrong
 * guess, or the data is damaged. */
static void
lane_lost(int i, uint32_t bit, int at_marker)
{
	LanePiece *const a = lane_piece[i];
	if (a->sure || a->found || bit + 64 > lanes.filled * 8) {
		lane_done(i);
		return;
	}
	a->n = a->cuts = a->seen = 0;
	if (a->before)
		a->before->other = 0;
	if (at_marker)
		lane_marker(i, 0);
	else
		lane_starts(i, (bit | 7) + 1, 0, 0);
}

/* The block at this bit goes on behind the next marker or the data. */
static void
lane_beyond(int i, uint32_t bit)
{
	if (lane_piece[i]->stop == lanes.filled * 8)
		lane_done(i);
	else
		lane_lost(i, bit, 1);
}

/* Whether a lane has come to a block of the next piece */
static void
lane_meets(int i)
{
	LanePiece *const a = lane_piece[i], *const b = a->next;
	if (!b) {
		lane_done(i);
		return;
	}
	for (; a->seen < a->n; a->seen++) {
		const uint32_t bit = bit_of(a->list[a->seen]);
		while (a->other < b->n && bit_of(b->list[a->other]) < bit)
			a->other++;
		if (a->other == b->n)
			break;
		if (bit_of(b->list[a->other]) == bit && (a->seen - a->other) % lanes.parts == 0) {
			a->met = a->other;
			b->found = 1;
			lane_done(i);
			return;
		}
	}
	/* It should not take this long. */
	if (b->next && bit_of(a->list[a->n]) > b->limit)
		lane_done(i);
}

/* Whether there is another block in the last byte in front of a marker. If not,
 * the byte is filled with ones, which are never a code. */
static int
lane_short(uint32_t bit, uint32_t stop)
{
	uint64_t x = lane_at(bit, 0, 0);
	while (!BLOCK_OF(x) && bit_of(x) < stop)
		if (!lane_step(&x, 0, NULL, NULL))
			return 0;
	return BLOCK_OF(x) && bit_of(x) <= stop;
}

/* Something is special about the last turn of this lane: a marker, the start of
 * the next piece, an unknown code, no room, or wrong data. */
STEP void
lane_event(int i)
{
	LanePiece *const a = lane_piece[i];
	const uint64_t was = lane_was[i];
	const int zero = (const uint64_t *) (uintptr_t) lane_to[i] - a->list, block = BLOCK_OF(lane_x[i]), last = zero + block;
	uint64_t x = lane_x[i] - ((uint64_t) (block - lane_part[block]) << AT_BLOCK);
	a->n = zero + (int) BLOCK_OF(was);
	/* Nothing before these blocks can be one of the next piece. */
	if (bit_of(was) < a->limit)
		a->seen = a->n;
	for (;; a->n++) {
		const uint32_t bit = bit_of(a->list[a->n]), next = bit_of(a->n < last ? a->list[a->n + 1] : x);
		if (bit + 7 >= a->stop && bit <= a->stop && a->n % lanes.parts == 0 && !lane_short(bit, a->stop)) {
			lane_marker(i, a->list[a->n]);
			break;
		}
		if (next > a->stop) {
			lane_beyond(i, bit);
			return;
		}
		if (a->n < last)
			continue;
		if (lanes.lost >> i & 1) {
			lane_lost(i, bit, 0);
			return;
		}
		if (x == was || lane_bits(next) >> (64 - WINDOW) == (1 << WINDOW) - 1) {
			const int part = BLOCK_OF(x);
			if (!lane_step(&x, part, lanes.values ? a->slots + (a->n - part) * SLOT : NULL, a->list + a->n - part)) {
				if (next + 16 > a->stop && a->stop == lanes.filled * 8)
					lane_done(i);
				else
					lane_lost(i, bit, 0);
				return;
			}
			if (BLOCK_OF(x) != part) {
				/* The ones that follow the data can look like the end of a code. */
				if (bit_of(x) > a->stop) {
					lane_beyond(i, bit);
					return;
				}
				x -= (uint64_t) (part + 1 - (part + 1) % lanes.parts) << AT_BLOCK;
				a->list[++a->n] = x;
			}
		}
		lane_goes_on(i, x);
		break;
	}
	if (!(lanes.active >> i & 1) || lane_piece[i] != a)
		return;
	if (lane_to[i] + (BLOCK_OF(lane_x[i]) << 3) > lane_room[i])
		lane_done(i);
	else if (bit_of(lane_x[i]) >= a->limit)
		lane_meets(i);
}

/* ---- All together ---- */

/* Start to read at this place of a file with `size` bytes. bits: how many of
 * the first byte belong to what was before. */
static void
lanes_start(size_t pos, int bits, int interval, int restarts, size_t size, int blocks)
{
	if (!lane_kept[0][0])
		for (int gone = 0; gone < 256; gone++)
			for (int i = 0, n = 8; i < 8; i++)
				if (!(gone >> i & 1))
					lane_kept[gone][--n] = i;
	lanes.first = lanes.pos = pos;
	lanes.start = bits;
	lanes.interval = interval;
	lanes.restarts = restarts;
	lanes.filled = lanes.over = lanes.marks = lanes.restart = lanes.spans = 0;
	/* bits for a block, but rather too few */
	lanes.density = (size - pos) * 6 / blocks + 1;
	/* As long as this isn't sure, take less. */
	lanes.most = lane_limits.first;
}

/* Put the lists together. Each span has only whole MCUs. Returns their number. */
static int
lanes_join(void)
{
	const int parts = lanes.parts;
	int first = 0, all = 0;
	for (LanePiece *a = lanes.piece;; a = a->next) {
		const LanePiece *const b = a->next;
		/* From the first block that both know, they are the same. */
		const int skip = first > a->seen ? first - a->seen : 0, more = a->met >= 0 && a->met + skip <= b->n;
		int last = more ? a->seen + skip : a->met >= 0 ? first : a->n, next = a->met + skip;
		if (more) {
			/* The rest of an MCU comes from the next piece. */
			const uint32_t sum = ((uint32_t) a->list[last] & SUM_MASK) - ((uint32_t) b->list[next] & SUM_MASK);
			for (; (last - first) % parts && next < b->n; next++) {
				const uint64_t item = b->list[next + 1];
				if (lanes.values) {
					memcpy(a->slots + last * SLOT, b->slots + next * SLOT, SLOT);
					a->list[last] = (a->list[last] & ~(uint64_t) PLAIN) | (b->list[next] & PLAIN);
				}
				a->list[++last] = item >> 32 << 32 | (uint32_t) ((uint32_t) item + sum);
			}
		}
		last -= (last - first) % parts;
		int c = 0;
		while (c < a->cuts && a->cut[c] < first)
			c++;
		while (first < last) {
			const int restart = c < a->cuts && a->cut[c] == first;
			c += restart;
			const int stop = c < a->cuts && a->cut[c] < last ? a->cut[c] : last;
			lanes.span[lanes.spans++] = (Span) { a->list + first, a->slots + first * SLOT, (stop - first) / parts, restart };
			all += (stop - first) / parts;
			first = stop;
		}
		if (!more || next == b->n) {
			lanes.start = bit_of(a->list[last]);
			lanes.restart = c < a->cuts && a->cut[c] == last;
			return all;
		}
		first = next;
	}
}

/* Find the next MCUs. Returns 0 if the rest has to be read in another way. */
STEP int
lanes_next(const uint8_t *data, size_t size)
{
	/* Remove what was read. */
	const uint32_t gone = lanes.start >> 3;
	lanes.filled -= gone;
	lanes.start &= 7;
	memmove(DATA_END - lanes.filled, DATA_END - lanes.filled - gone, lanes.filled);
	int marks = 0;
	for (int i = 0; i < lanes.marks; i++)
		if (lanes.mark[i] > gone || (lanes.mark[i] == gone && !lanes.restart))
			lanes.mark[marks++] = lanes.mark[i] - gone;
	lanes.marks = marks;

	/* The lists should have enough room. The last lane reads somewhat more. */
	uint32_t each = lanes_list() / 2 * lanes.density / 8;
	if (each > lanes.most)
		each = lanes.most;
	lanes_fetch(data, size, LANES * each + LANE_OVERLAP);
	lanes.spans = 0;
	if (lanes.filled < (uint32_t) lane_limits.least)
		return 0;
	if (each > lanes.filled / LANES)
		each = lanes.filled / LANES;
	lanes.pieces = LANES;
	for (int i = 0, mark = 0; i < LANES; i++) {
		LanePiece *const a = &lanes.piece[i];
		*a = (LanePiece) { .list = lane_lists[i], .slots = lane_slots[i], .met = -1, .first = i ? i * each * 8 : lanes.start, .sure = !i,
			.before = i ? a - 1 : NULL, .next = i + 1 < LANES ? a + 1 : NULL, .limit = (i + 1) * each * 8 };
		while (mark < lanes.marks && lanes.mark[mark] * 8 < a->first)
			mark++;
		if (i && mark < lanes.marks && lanes.mark[mark] < (i * 2 + 1) * each / 2) {
			a->first = lanes.mark[mark] * 8;
			a->sure = 1;
		}
		/* Behind a marker */
		a->cuts = i ? a->sure : lanes.restart;
		if (i)
			a[-1].limit = a->first;
		lane_room[i] = (uint32_t) (uintptr_t) (lane_lists[i] + lanes_list() - ROUNDS - 2);
	}
	lanes.active = lanes.rounds = lanes.repeated = lanes.odd = 0;
	for (int i = 0; i < LANES; i++)
		lane_begins(i, &lanes.piece[i]);
	while (lanes.active) {
		lanes.lost = 0;
		if (lanes.values)
			lanes_clear();
		int round = 0;
		for (; round < ROUNDS && !lanes.lost; round++)
			if ((round = lanes.values ? wide_turn(round) : narrow_turn(round)) < ROUNDS) {
				lanes_full(round);
				lanes.repeated++;
			}
		if (lanes.values)
			lanes_odd_values(round < ROUNDS ? round : ROUNDS);
		lanes.rounds += ROUNDS;
		for (int events = lanes_check() & lanes.active; events; events &= events - 1)
			lane_event(__builtin_ctz(events));
	}
	const int all = lanes_join();
	if (all)
		lanes.density = (uint64_t) lanes.start * 7 / (8 * all * lanes.parts) + 1;
	/* If the lists were too short, the work of other lanes was in vain. */
	lanes.most = lanes.start < LANES * each * 4 ? each / 4 + 1 : 2 * each < (uint32_t) lane_limits.most ? 2 * each : lane_limits.most;
	return all;
}

/* Prepare the tables for the parts of an MCU, whose codes and steps are given. */
static void
lanes_ready(void)
{
	const int wide = !!lanes.values;
	for (int n = 0; n < 64; n++) {
		const int part = lane_part[n] = n % lanes.parts;
		for (int kind = 0; kind < 4; kind++) {
			lane_tables[kind * 64 + n] = (LaneTables) {
				(uint32_t) (uintptr_t) (lanes.steps[part] + ENTRIES(kind * TABLE)), (uint32_t) (uintptr_t) (lanes.steps[part] + ENTRIES(TABLE)) };
			lane_masks[kind * 64 + n] = kind ? ROOM | PLAIN : ROOM | PLAIN | LEFT_MASK;
		}
	}
}

/* How much the first coefficients of the next n blocks change. out has room
 * for up to seven more. */
STEP void
lanes_changes(const uint64_t *list, int n, int16_t *out)
{
	const vec strange = SPLAT16(LONG_CHANGE);
	/* The sums are in the second quarter of a number. */
#define SUMS(p) wasm_i16x8_shuffle(wasm_i16x8_shuffle(wasm_v128_load(p), wasm_v128_load((p) + 2), 1, 5, 9, 13, 1, 5, 9, 13), \
	wasm_i16x8_shuffle(wasm_v128_load((p) + 4), wasm_v128_load((p) + 6), 1, 5, 9, 13, 1, 5, 9, 13), 0, 1, 2, 3, 8, 9, 10, 11)
	vec v = SUMS(list);
	for (int i = 0; i < n; i += 8) {
		const vec next = SUMS(list + i + 8);
		const vec change = wasm_i16x8_sub(wasm_i16x8_shuffle(v, next, 1, 2, 3, 4, 5, 6, 7, 8), v);
		wasm_v128_store(out + i, change);
		for (unsigned found = wasm_i16x8_bitmask(wasm_i16x8_eq(change, strange)); __builtin_expect(found, 0); found &= found - 1) {
			const int j = i + __builtin_ctz(found);
			if (j < n) {
				const uint64_t bits = lane_bits(bit_of(list[j]));
				out[j] = difference(long_dc(lanes.dc[lane_part[BLOCK_OF(list[j])]], bits), bits);
			}
		}
		v = next;
	}
#undef SUMS
}

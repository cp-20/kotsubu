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
#include "jpeg-bits.h"

/* ---- Tables ---- */

/* A lane is a place in the data and what is known about it, in one number.
 * Each lookup takes the number that it finds from it:
 *
 *   bits 0-5    the number of the block, counted up from its place in an MCU
 *   bits 6-7    what comes next in the block, see below
 *   bits 8-14   127 minus the coefficients of the block so far
 *   bits 16-31  the sum of the first coefficients
 *   bits 32-38  room for the shifts of a round, all ones at its start
 *   bits 39-63  the bit in memory that is AHEAD places in front of the next one
 *
 * The data is in reverse order, so that places count down. It's inverted, too.
 * A lookup also drops its bits from a word, all of them when a block ends. The
 * word is zero then, which stands for a code of only ones. That doesn't exist,
 * so its entry is zero, too: nothing happens until the next round.
 *
 * The lower half of an entry is a number without a sign, although it can stand
 * for a negative one. What it borrows comes from the room for the shifts. */
enum {
	LANES = 4,
	ROUNDS = 48,                   /* in a turn. A block's number has to stay below 64. */
	WINDOW = 12,                   /* the bits that a lookup sees */
	AHEAD = 56,
	MOST_SHIFT = 22,               /* three lookups fit into a word */
	LATER = 8,
	MOST_PASSED = 21,              /* coefficients in a lookup, less than 64 in a round */
	AT_KIND = 6, AT_LEFT = 8, AT_SUM = 16, AT_PLACE = 39,
	LONG_CHANGE = -32768,          /* a first coefficient that doesn't fit */
};
/* A block starts, then its codes follow. The other kinds are the rest of a
 * long code, and the last LATER bits of a value. */
enum { NEXT_BLOCK = 1, BLOCK_MASK = 63, KIND = 1 << AT_KIND, LEFT_MASK = 127 << AT_LEFT };
/* This bit is set until a block has all of its 64 coefficients. */
#define OPEN (64u << AT_LEFT)
#define SUM_MASK (~0u << AT_SUM)
#define ROOM ((uint64_t) 127 << 32)

typedef struct {
	uint64_t kind[4][1 << WINDOW];
} Steps;

INLINE uint64_t
step(int shift, int bits, int passed, uint32_t more)
{
	return (uint64_t) (bits << 7 | shift) << 32 | (uint32_t) ((passed << AT_LEFT) - more);
}

/* The next code isn't in the table: drop the word, but stay in front of it. */
#define UNKNOWN step(63, 0, 0, 0)

/* n entries, a power of two */
INLINE void
fill_steps(uint64_t *out, int n, uint64_t e)
{
	if (n == 1)
		*out = e;
	else
		for (const vec v = wasm_i64x2_splat(e); n; n -= 2, out += 2)
			wasm_v128_store(out, v);
}

/* The same as in `from`, but behind another step */
INLINE void
copy_steps(uint64_t *out, const uint64_t *from, int n, uint64_t first)
{
	const vec v = wasm_i64x2_splat(first);
	if (n == 1)
		wasm_v128_store64_lane(out, wasm_i32x4_add(wasm_v128_load64_zero(from), v), 0);
	else
		for (; n; n -= 2, out += 2, from += 2)
			wasm_v128_store(out, wasm_i32x4_add(wasm_v128_load(from), v));
}

/* What to do for the lowest `left` bits of a window, if there is a code of
 * other coefficients in front of them. tails has the same for less bits, and
 * most tells how many coefficients those pass. */
static void
code_steps(uint64_t *out, const uint64_t *tails, int *most, const Codes *c, int left)
{
	uint64_t *end = out + (1 << left);
	int all = 0;
	for (int n = 1, k = 0; n <= left; n++)
		for (int i = 0; i < c->counts[n]; i++, k++) {
			const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, rest = left - n, used = n + size;
			end -= 1 << rest;
			if (!size && run < 15) {
				fill_steps(end, 1 << rest, step(63 - WINDOW + left, n, 0, NEXT_BLOCK - KIND));
				continue;
			}
			const uint64_t e = step(used, used, run + 1, 0);
			int passed = run + 1;
			/* The value can go on behind the window. */
			if (size > rest)
				fill_steps(end, 1 << rest, used <= MOST_SHIFT - WINDOW + left ? e :
					left < WINDOW ? 0 : step(63, used - LATER, run + 1, 2 * KIND));
			else {
				const int tail = rest - size;
				for (int j = 0; j < 1 << rest; j += 1 << tail)
					copy_steps(end + j, tails + (1 << tail), 1 << tail, e);
				passed += most[tail];
				for (int j = 0; passed > MOST_PASSED && j < 1 << rest; j++)
					if ((end[j] >> AT_LEFT & 127) > MOST_PASSED)
						end[j] = e;
			}
			if (passed > all)
				all = passed < MOST_PASSED ? passed : MOST_PASSED;
		}
	most[left] = all;
	/* longer codes, which start with the same ones */
	const int ones = __builtin_clz(~(c->limit[WINDOW] << 16));
	while (end > out)
		*--end = left == WINDOW && ones < WINDOW && ones >= 16 - WINDOW ? step(63, ones, 0, KIND) : 0;
}

STEP void
steps_table(Steps *t, const Codes *dc, const Codes *ac)
{
	uint64_t *const tails = t->kind[2];
	int most[WINDOW + 1] = { 0 };
	tails[0] = tails[1] = 0;
	for (int left = 1; left < WINDOW; left++)
		code_steps(tails + (1 << left), tails, most, ac, left);
	code_steps(t->kind[1], tails, most, ac, WINDOW);

	uint64_t *end = t->kind[0] + (1 << WINDOW);
	for (int n = 1, k = 0; n <= WINDOW; n++)
		for (int i = 0; i < dc->counts[n]; i++, k++) {
			const int size = dc->symbols[k], rest = WINDOW - n, used = n + size;
			end -= 1 << rest;
			if (size > 11)
				fill_steps(end, 1 << rest, UNKNOWN);
			else if (size > rest)
				fill_steps(end, 1 << rest, used <= MOST_SHIFT ? step(used, used, 1, KIND + ((uint32_t) LONG_CHANGE << AT_SUM)) :
					step(63, used - LATER, 1, 3 * KIND + ((uint32_t) LONG_CHANGE << AT_SUM)));
			else
				for (int j = 0, tail = rest - size; j < 1 << size; j++)
					copy_steps(end + (j << tail), tails + (1 << tail), 1 << tail,
						step(used, used, 1, KIND + ((uint32_t) extend(~j & ((1 << size) - 1), size) << AT_SUM)));
		}
	while (end > t->kind[0])
		*--end = UNKNOWN;

	for (int j = 0; j < 1 << WINDOW; j += 1 << (WINDOW - LATER))
		copy_steps(t->kind[3] + j, tails + (1 << (WINDOW - LATER)), 1 << (WINDOW - LATER), step(LATER, LATER, 0, -2 * KIND));

	/* the rest of long codes. This is where the tails were. */
	const int ones = __builtin_clz(~(ac->limit[WINDOW] << 16));
	int k = 0;
	for (int n = 1; n <= WINDOW; n++)
		k += ac->counts[n];
	fill_steps(t->kind[2], 1 << WINDOW, UNKNOWN);
	for (int n = WINDOW + 1; n <= 16; n++)
		for (int i = 0; i < ac->counts[n]; i++, k++) {
			const int bits = n - ones, run = ac->symbols[k] >> 4, size = ac->symbols[k] & 15, used = bits + size;
			if (bits > WINDOW)
				continue;
			const int code = (k - ac->offset[n]) & ((1 << bits) - 1);
			fill_steps(t->kind[2] + (((1 << bits) - 1 - code) << (WINDOW - bits)), 1 << (WINDOW - bits),
				!size && run < 15 ? step(63, bits, 0, NEXT_BLOCK - 2 * KIND) :
				used <= MOST_SHIFT ? step(used, used, run + 1, -KIND) : step(63, used - LATER, run + 1, KIND));
		}
	for (int i = 0; i < 4; i++)
		t->kind[i][0] = 0;
}

/* ---- The state ---- */

enum {
	LANE_BYTES = 16384,            /* the largest part of the data for a lane at first */
	LANE_BLOCKS = 4096,            /* the most blocks that it can find */
	MOST_PIECES = 4 * LANES,
	LEAST_REST = 2048,             /* Less than this isn't worth sharing. */
	MOST_MARKS = 512,
	PIECE_CUTS = 64,               /* the most restart markers in a piece */
	LEAST_BYTES = 1024,            /* It's not worth it for less. */
	DATA_BYTES = LANES * LANE_BYTES + 8192,
	DATA_MARGIN = 512,             /* more than a turn reads */
	MCU_BLOCKS = 10,
};

/* The data is read in pieces, by one of the lanes each. It has a list with its
 * number at the start of each block. Bits are counted from the start of the
 * data in memory. */
typedef struct LanePiece {
	uint64_t *list;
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
	int left;
	int restart;                   /* there is a marker in front of them */
} Span;

typedef struct { uint32_t first, then; } LaneTables;

/* All readers share these, but only during a call. At constant addresses, V8
 * has less to check. Those of the data have to be below 4 MiB. */
static struct {
	const Codes *dc[MCU_BLOCKS], *ac[MCU_BLOCKS];
	const Steps *steps[MCU_BLOCKS];
	int parts;                     /* blocks of an MCU */
	uint32_t filled;               /* bytes of the data */
	size_t first, pos;             /* in the file: the first one, and what is next */
	int over;                      /* the marker behind the data was found */
	int interval, restarts;
	uint32_t mark[MOST_MARKS + 1]; /* bytes in front of restart markers */
	int marks;
	uint32_t start;                /* the bit where the next MCU starts */
	int restart;                   /* there is a marker in front of it */
	int density;                   /* bytes for 16 blocks */
	LanePiece piece[MOST_PIECES];
	int pieces;
	int active;                    /* the lanes that have one, as bits */
	int lost;                      /* those which can't go on */
	Span span[MOST_MARKS + MOST_PIECES];
	int spans;
	uint32_t rounds, bytes;        /* what all of this took so far, and for how much */
} lanes;
static LanePiece *lane_piece[LANES];
/* The numbers now, before the last round, and at the start of a turn. Which
 * ones are too low, where the first block of an MCU belongs in the list, and
 * where there is no more room for it */
static uint64_t lane_x[LANES], lane_before[LANES], lane_was[LANES], lane_least[LANES];
static uint32_t lane_to[LANES], lane_room[LANES];
/* The kernel writes numbers of other kinds behind those of blocks. */
static uint64_t lane_lists[LANES][LANE_BLOCKS + 256] __attribute__((aligned(16)));
static uint64_t lane_idle[256] __attribute__((aligned(16)));
/* By the kind and the number of a block: the tables for the first lookup of a
 * round and the others, and the bits that a round sets at its end. The first
 * lookup of a block can start with none of its coefficients. */
static LaneTables lane_tables[4 << AT_KIND] __attribute__((aligned(16)));
static uint64_t lane_masks[4 << AT_KIND] __attribute__((aligned(16)));
static uint8_t lane_part[BLOCK_MASK + 1];
/* The bytes of a group that stay if some of them are removed, in reverse order */
static uint8_t lane_kept[256][8];
static uint8_t lane_bytes[DATA_MARGIN + DATA_BYTES + 16] __attribute__((aligned(16)));
#define DATA_END (lane_bytes + DATA_MARGIN + DATA_BYTES)
#define FIRST_PLACE ((uint32_t) (uintptr_t) DATA_END * 8 - 1 - AHEAD)

INLINE uint64_t
lane_at(uint32_t bit, int part, uint32_t sum)
{
	return (uint64_t) (FIRST_PLACE - bit) << AT_PLACE | ROOM | (sum & SUM_MASK) | LEFT_MASK | part;
}

INLINE uint32_t
bit_of(uint64_t x)
{
	return FIRST_PLACE - (uint32_t) (x >> AT_PLACE);
}

/* At least 57 bits from this one on */
INLINE uint64_t
lane_bits(uint32_t bit)
{
	return ~load64(DATA_END - 8 - (bit >> 3)) << (bit & 7);
}

/* ---- The data ---- */

/* Remove the zero behind each 0xff, until there is a marker that isn't one of
 * the expected restart markers. */
STEP void
lanes_fetch(const uint8_t *data, size_t size)
{
	const uint8_t *p = data + lanes.pos, *const first = data + lanes.first, *const stop = data + size;
	uint8_t *out = DATA_END - lanes.filled;
	const uint8_t *const low = lane_bytes + DATA_MARGIN + 16;
	const vec ones = SPLAT8(-1), zero = wasm_i8x16_const_splat(0);
	while (!lanes.over && out >= low && p < stop) {
		if (p > first) {
			for (; out >= low && stop - p >= 16; p += 16) {
				const vec v = wasm_v128_load(p), behind = wasm_i8x16_eq(wasm_v128_load(p - 1), ones), none = wasm_i8x16_eq(v, zero);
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
			if (lanes.marks == MOST_MARKS)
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

/* V8 adds more instructions to what LLVM makes of C code here than there are
 * without them. All lanes have to go on side by side, too: the processor can't
 * wait for more than one of them. */
#define GET "local.get "
#define SET "local.set "
#define TEE "local.tee "
/* the word of a lane, with its next bit at AHEAD */
#define LANE_WORD GET "%[x]\ni64.const %[place]\ni64.shr_u\ni32.wrap_i64\n" TEE "%[k]\ni32.const 3\ni32.shr_u\n" \
	"i64.load 0:p2align=0\n" GET "%[k]\ni32.const 7\ni32.and\ni64.extend_i32_u\ni64.rotr\n" SET "%[w]\n"
/* x -= the entry in the table with this address */
#define LANE_LOOK(table) GET "%[w]\ni64.const %[down]\ni64.shr_u\ni64.const %[window]\ni64.and\ni32.wrap_i64\n" table \
	"i32.add\n" SET "%[k]\n" GET "%[x]\n" GET "%[k]\ni64.load 0\ni64.sub\n" SET "%[x]\n"
/* The upper half of an entry has its shift at the bottom. */
#define LANE_DROP GET "%[w]\n" GET "%[k]\ni64.load32_u 4\ni64.shl\n" SET "%[w]\n"
/* where a number belongs in the list, and what is known about its kind */
#define LANE_INDEX GET "%[x]\ni32.wrap_i64\ni32.const 3\ni32.shl\ni32.const %[most]\ni32.and\n" SET "%[k]\n"

#define LANE_CONSTANTS [place] "i"(AT_PLACE), [down] "i"(AHEAD + 1 - WINDOW - 3), [window] "i"(((1 << WINDOW) - 1) << 3), \
	[most] "i"(255 << 3), [tables] "i"(lane_tables), [masks] "i"(lane_masks)

#define EACH_LANE _Pragma("clang loop unroll(full)") for (int i = 0; i < LANES; i++)

/* The rounds of a turn from this one on, for all lanes. In each, a lane loads a
 * word and looks up three times. Then its number goes to the list. If a block
 * ended, that is where the next one starts. This stops in the round where one
 * has all of its coefficients, before the numbers go to the list. */
STEP int
lanes_turn(int round)
{
	uint64_t x[LANES], w[LANES], t[LANES];
	uint32_t then[LANES], k;
	EACH_LANE {
		x[i] = lane_x[i];
		__asm__ volatile(LANE_INDEX GET "%[k]\ni64.load %[tables]\n" SET "%[t]\n" : [t] "=r"(t[i]), [k] "=&r"(k) : [x] "r"(x[i]), LANE_CONSTANTS);
	}
	do {
		EACH_LANE {
			lane_before[i] = x[i];
			__asm__ volatile(LANE_WORD : [w] "=r"(w[i]), [k] "=&r"(k) : [x] "r"(x[i]), LANE_CONSTANTS);
		}
		EACH_LANE
			__asm__ volatile(LANE_LOOK(GET "%[t]\ni32.wrap_i64\n") LANE_DROP GET "%[t]\ni64.const 32\ni64.shr_u\ni32.wrap_i64\n" SET "%[then]\n"
				: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k), [then] "=r"(then[i]) : [t] "r"(t[i]), LANE_CONSTANTS);
		EACH_LANE
			__asm__ volatile(LANE_LOOK(GET "%[then]\n") LANE_DROP
				: [x] "+r"(x[i]), [w] "+r"(w[i]), [k] "=&r"(k) : [then] "r"(then[i]), LANE_CONSTANTS);
		EACH_LANE
			__asm__ volatile(LANE_LOOK(GET "%[then]\n")
				: [x] "+r"(x[i]), [k] "=&r"(k) : [w] "r"(w[i]), [then] "r"(then[i]), LANE_CONSTANTS);
		uint32_t open = OPEN;
		EACH_LANE
			open &= (uint32_t) x[i];
		if (__builtin_expect(!open, 0))
			break;
		EACH_LANE
			__asm__ volatile(LANE_INDEX GET "%[x]\n" GET "%[k]\ni64.load %[masks]\ni64.or\n" SET "%[x]\n"
				GET "%[k]\n" GET "%[to]\ni32.add\n" GET "%[x]\ni64.store 0\n" GET "%[k]\ni64.load %[tables]\n" SET "%[t]\n"
				: [x] "+r"(x[i]), [t] "=r"(t[i]), [k] "=&r"(k) : [to] "r"(lane_to[i]), LANE_CONSTANTS : "memory");
	} while (++round < ROUNDS);
	EACH_LANE
		lane_x[i] = x[i];
	return round;
}

/* ---- Single codes ---- */

/* Read the next code of a block that a lane is in. Returns 0 if there is none,
 * or if the block has too many coefficients. */
static int
lane_step(uint64_t *lane, int part)
{
	const Codes *const ac = lanes.ac[part];
	uint64_t x = *lane;
	switch (x >> AT_KIND & 3) {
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
		const unsigned e = single_step(ac, lane_bits(bit_of(x)));
		if (!e)
			return 0;
		x -= e >> 6 < STEP_END ? step(0, e & 63, e >> 6, 0) : step(0, e & 63, 0, NEXT_BLOCK - KIND);
	}
	}
	const int left = x >> AT_LEFT & 127;
	if (left < 63)
		return 0;
	if (left == 63)
		x += NEXT_BLOCK - KIND;
	*lane = x | lane_masks[x & 255];
	return 1;
}

/* Finish the round where lanes_turn() has stopped. There is no code for the end
 * of a block with all coefficients. The tables have already taken what follows
 * for one of its codes, so read the last ones one by one. */
STEP void
lanes_full(void)
{
	EACH_LANE {
		uint64_t x = lane_x[i];
		if (!((uint32_t) x & OPEN)) {
			x = lane_before[i];
			const int block = x & BLOCK_MASK;
			while ((x & BLOCK_MASK) == block)
				if (!lane_step(&x, lane_part[block])) {
					lanes.lost |= 1 << i;
					break;
				}
		}
		x |= lane_masks[x & 255];
		((uint64_t *) (uintptr_t) lane_to[i])[x & 255] = lane_x[i] = x;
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
		const uint32_t place = x >> AT_PLACE, block = x & BLOCK_MASK, to = lane_to[i];
		/* Twelve ones are the start of a long code. No entry can stand for it. */
		const int ones = !(load64((const uint8_t *) (uintptr_t) (place >> 3)) >> (place & 7) >> (AHEAD + 1 - WINDOW) & ((1 << WINDOW) - 1));
		if (__builtin_expect(ones | (x < lane_least[i]) | (x == lane_was[i]) | (to + (block << 3) > lane_room[i]), 0))
			events |= 1 << i;
		if (!(events >> i & 1)) {
			/* Start again with the lowest number. */
			const int whole = block - lane_part[block];
			lane_x[i] = lane_was[i] = x - whole;
			lane_to[i] = to + (whole << 3);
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
	lane_to[i] = (uint32_t) (uintptr_t) (a->list + a->n - (x & BLOCK_MASK));
	lane_least[i] = (uint64_t) (FIRST_PLACE - next + 1) << AT_PLACE;
}

/* A block starts here. */
static void
lane_starts(int i, uint32_t bit, int part, uint32_t sum)
{
	LanePiece *const a = lane_piece[i];
	a->list[a->n] = lane_at(bit, part, sum);
	lane_goes_on(i, a->list[a->n]);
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
	uint32_t rest = LEAST_REST * 8;
	for (int j = 0; j < LANES; j++)
		if (lanes.active >> j & 1 && bit_of(lane_x[j]) + rest < lane_piece[j]->limit) {
			rest = lane_piece[j]->limit - bit_of(lane_x[j]);
			from = j;
		}
	/* Its list has to fit behind the last one. */
	uint64_t *const list = lane_piece[i]->list + lane_piece[i]->n + 1 + MCU_BLOCKS;
	if (from < 0 || lanes.pieces == MOST_PIECES || list + rest / lanes.density + 4 * ROUNDS > lane_lists[i] + LANE_BLOCKS) {
		lane_x[i] = lane_was[i] = lane_at(lanes.filled * 8 + 7, 0, 0);
		lane_to[i] = (uint32_t) (uintptr_t) lane_idle;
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
	*b = (LanePiece) { .list = list, .first = first, .limit = a->limit, .sure = sure, .cuts = sure, .met = -1, .before = a, .next = a->next };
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
	if (a->mark == lanes.marks || a->cuts == PIECE_CUTS) {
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
	while (!(x & BLOCK_MASK) && bit_of(x) < stop)
		if (!lane_step(&x, 0))
			return 0;
	return x & BLOCK_MASK && bit_of(x) <= stop;
}

/* Something is special about the last turn of this lane: a marker, the start of
 * the next piece, an unknown code, no room, or wrong data. */
STEP void
lane_event(int i)
{
	LanePiece *const a = lane_piece[i];
	const uint64_t was = lane_was[i];
	const int zero = (const uint64_t *) (uintptr_t) lane_to[i] - a->list, last = zero + (int) (lane_x[i] & BLOCK_MASK);
	uint64_t x = lane_x[i] - (lane_x[i] & BLOCK_MASK) + lane_part[lane_x[i] & BLOCK_MASK];
	a->n = zero + (was & BLOCK_MASK);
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
			if (a->stop == lanes.filled * 8)
				lane_done(i);
			else
				lane_lost(i, bit, 1);
			return;
		}
		if (a->n < last)
			continue;
		if (lanes.lost >> i & 1) {
			lane_lost(i, bit, 0);
			return;
		}
		if (x == was || lane_bits(next) >> (64 - WINDOW) == (1 << WINDOW) - 1) {
			const int part = x & BLOCK_MASK;
			if (!lane_step(&x, part)) {
				if (next + 16 > a->stop && a->stop == lanes.filled * 8)
					lane_done(i);
				else
					lane_lost(i, bit, 0);
				return;
			}
			if ((x & BLOCK_MASK) != part) {
				x = x - part - 1 + (part + 1) % lanes.parts;
				a->list[++a->n] = x;
			}
		}
		lane_goes_on(i, x);
		break;
	}
	if (!(lanes.active >> i & 1) || lane_piece[i] != a)
		return;
	if (lane_to[i] + (uint32_t) ((lane_x[i] & BLOCK_MASK) << 3) > lane_room[i])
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
	lanes.filled = lanes.over = lanes.marks = lanes.restart = lanes.spans = lanes.rounds = lanes.bytes = 0;
	/* bits for a block, but rather too few */
	lanes.density = (size - pos) * 6 / blocks + 1;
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
			lanes.span[lanes.spans++] = (Span) { a->list + first, (stop - first) / parts, restart };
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
	lanes_fetch(data, size);
	lanes.spans = 0;
	if (lanes.filled < LEAST_BYTES)
		return 0;

	/* The lists should have enough room. */
	uint32_t each = lanes.filled / LANES;
	const uint32_t most = LANE_BLOCKS / 2 * lanes.density / 8;
	if (each > LANE_BYTES)
		each = LANE_BYTES;
	if (each > most)
		each = most;
	lanes.pieces = LANES;
	for (int i = 0, mark = 0; i < LANES; i++) {
		LanePiece *const a = &lanes.piece[i];
		*a = (LanePiece) { .list = lane_lists[i], .met = -1, .first = i ? i * each * 8 : lanes.start, .sure = !i,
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
		lane_room[i] = (uint32_t) (uintptr_t) (lane_lists[i] + LANE_BLOCKS - ROUNDS - 2);
	}
	lanes.active = 0;
	for (int i = 0; i < LANES; i++)
		lane_begins(i, &lanes.piece[i]);
	while (lanes.active) {
		lanes.lost = 0;
		for (int round = 0; round < ROUNDS && !lanes.lost; round++)
			if ((round = lanes_turn(round)) < ROUNDS)
				lanes_full();
		lanes.rounds += ROUNDS;
		for (int events = lanes_check() & lanes.active; events; events &= events - 1)
			lane_event(__builtin_ctz(events));
	}
	const int all = lanes_join();
	lanes.bytes += lanes.start >> 3;
	if (all)
		lanes.density = (uint64_t) lanes.start * 7 / (8 * all * lanes.parts) + 1;
	return all;
}

/* Prepare the tables for the parts of an MCU, whose codes and steps are given. */
static void
lanes_ready(void)
{
	for (int n = 0; n <= BLOCK_MASK; n++) {
		const int part = lane_part[n] = n % lanes.parts;
		for (int kind = 0; kind < 4; kind++) {
			lane_tables[kind << AT_KIND | n] = (LaneTables) {
				(uint32_t) (uintptr_t) lanes.steps[part]->kind[kind], (uint32_t) (uintptr_t) lanes.steps[part]->kind[1] };
			lane_masks[kind << AT_KIND | n] = kind ? ROOM : ROOM | LEFT_MASK;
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
				out[j] = difference(long_dc(lanes.dc[lane_part[list[j] & BLOCK_MASK]], bits), bits);
			}
		}
		v = next;
	}
#undef SUMS
}

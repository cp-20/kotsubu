/* What the program for a square does while a lane of ../../jpeg-lanes.h passes it.
 *
 * The state of the program is `said` in jpeg-codes.h, see jpeg-squares.h. The number x of a lane says the same: where
 * the next bit is, how many coefficients there were, and what comes next. An entry of a table is several steps of the
 * program at once. The compiler doesn't see any of this. */
#pragma once
#include "jpeg-squares.h"
#include "lane-tables.h"

/* ---- The bits ---- */

/* 64 bits of the data from this number on, as WINDOW() has them for the other reader. The lanes have all bits inverted. */
#if defined(CBMC) && !defined(KNOWN_BYTES)
#define LANE_WINDOW(at) any_windows[at]
#else
#define LANE_WINDOW(at) (~(LONG_AT(lane_bytes + ((at) >> 3)) >> ((at) & 7) | (uint64_t) lane_bytes[((at) >> 3) + 8] << 56 << (8 - ((at) & 7))))
#endif
#define LANE_TOP (8 * DATA_ROOM)
#define INSIDE(s) ((s).at >= 0 && (s).at <= LANE_TOP && (s).window == LANE_WINDOW((s).at))
#define LANE_INSIDE INSIDE(said)

/* These bits are gone. Proof: known-bytes; tables */
static void
says_lane_drop(int n)
PROMISE(
	needs(LANE_INSIDE && n >= 0 && n <= 32 && n <= said.at)
	writes(said.at, said.window)
	gives(said.at == before(said.at) - n && LANE_INSIDE)
	gives(said.window >> n == before(said.window) << n >> n)
)
{
	said.at -= n;
	said.window = LANE_WINDOW(said.at);
}

/* says_step() in this data */
static void
says_lane_step(void)
{
#define DROP says_lane_drop
	SQUARE_STEP(DROP)
#undef DROP
}

static void
says_lane_first(void)
{
#define DROP says_lane_drop
	SQUARE_FIRST(DROP, 0)
#undef DROP
}

/* The same bits from another place on. Proof: known-bytes; tables */
static void
says_same_bits(int at, int gone)
PROMISE(
	needs(at >= gone && at <= LANE_TOP && gone >= 0 && gone <= 32)
	writes()
	gives(LANE_WINDOW(at) << gone >> gone == LANE_WINDOW(at - gone) >> gone)
)
{
	(void) at;
	(void) gone;
}

/* ---- The number of a lane ---- */

/* Its parts, as low_of(), place_of() and so on have them in jpeg-lanes.h */
#define HALF_AT(low, wide) ((uint64_t) ((uint32_t) (low) >> ((wide) ? AT_LEFT : 0)))
#define X_LOW(x, wide) ((uint32_t) (x) << ((wide) ? AT_LEFT : 0))
#define X_PLACE(x, wide) ((int) ((x) >> ((wide) ? WIDE_PLACE : AT_PLACE)))
/* The same without anything above it, as in the lists */
#define ITEM_PLACE(x, wide) ((uint32_t) ((x) >> ((wide) ? WIDE_PLACE : AT_PLACE)) & PLACE_MASK)
#define X_ROOM(x, wide) ((int) ((wide) ? (x) >> WIDE_ROOM & 8191 : (x) & 255))
#define X_LEFT(x, wide) ((int) LEFT_OF(X_LOW(x, wide)))
#define X_KIND(x, wide) ((int) KIND_OF(X_LOW(x, wide)))
#define X_BLOCK(x, wide) ((int) BLOCK_OF(X_LOW(x, wide)))

/* ---- The codes in a window ---- */

/* What the program finds in the bits for a look-up, see any_code in jpeg-codes.h and any_step in lane-tables.h */
static int said_window, said_code[WINDOW + 1], said_symbol[WINDOW + 1];
static uint64_t said_step[WINDOW + 1], said_shown[WINDOW + 1];
static int said_first_code, said_first_size, said_rest_code, said_rest_symbol;
#define SAID_CODES said_window, whole(said_code), whole(said_symbol), whole(said_step), whole(said_shown)
/* How much a step takes from the room for the shifts */
#define STEP_ROOM(step, wide) ((int) ((wide) ? (step) >> WIDE_ROOM & 8191 : (step) & 255))
/* and how far it moves the place */
#define STEP_BITS(step, wide) ((step) >> ((wide) ? WIDE_PLACE : AT_PLACE))
/* A step for r bits either shifts as much as it moves the place, and then other codes follow, or nothing is left of the word. */
#define STEP_GOES(step, r, wide) (STEP_ROOM(step, wide) == 63 - WINDOW + (r) || (STEP_ROOM(step, wide) <= MOST_SHIFT - WINDOW + (r) && \
	(step) == NEW_STEP(STEP_ROOM(step, wide), STEP_ROOM(step, wide), PASSED_BY(step, wide), 0, wide)))
/* What it subtracts from the block, what comes next and whether all values were plain is this. */
#define STEP_TURNS(step, more, wide) (!((X_LOW(step, wide) ^ LOW_STEP(PASSED_BY(step, wide), more)) & 0xffff00))
/* What comes next is another code, the rest of one, the end of the value, or the next block. */
#define STEP_TURNS_CODE(step, ones, wide) (STEP_TURNS(step, 0, wide) || (LONG_ONES(ones) && STEP_TURNS(step, KIND, wide)) || STEP_TURNS(step, (wide) ? -PLAIN : 2 * KIND, wide) || STEP_TURNS(step, NEXT_BLOCK - KIND, wide))
#define LONG_ONES(ones) ((ones) >= 16 - WINDOW && (ones) < WINDOW)
/* and never changes a part of x that it isn't about. */
#ifdef SEES_STEPS
#define STEP_FITS(x, r, ones, wide) (((wide) || !(x##_step[r] >> 32)) && PASSED_BY(x##_step[r], wide) <= MOST_PASSED && STEP_ROOM(x##_step[r], wide) <= 63 - WINDOW + (r) && STEP_BITS(x##_step[r], wide) <= (r) + MOST_AC && \
	STEP_GOES(x##_step[r], r, wide) && STEP_TURNS_CODE(x##_step[r], ones, wide))
#else
#define STEP_FITS(...) NEEDS_OPEN_STEPS
#endif
#define STEP_SAID(r, ones, wide) (ANY_CODE_FITS(said, r) && STEP_FITS(said, r, ones, wide))
#define SAID_BEFORE(r, at, c, wide) ((r) >= (at) || (ANY_STEP_IS(r, said, c, wide) && STEP_SAID(r, ONES_OF(c), wide)))
#ifdef SEES_STEPS
#define SAID_ENTRY(c, wide) (CODES_READY(c) && IS_WINDOW(said_window) && NOTHING_LEFT(said) && EACH_BITS(SAID_BEFORE, WINDOW + 1, c, wide))
#else
#define SAID_ENTRY(...) NEEDS_OPEN_STEPS
#endif

/* The codes for so many bits, if those for fewer are there. Proof: open-steps; z3; object-bits 9; separate; cases WIDE_TABLE; parts 2 */
static void
says_one_code(const Codes *ac, int r, int wide)
PROMISE(
	needs(object(ac, sizeof(*ac)) && ONE_WIDTH && (wide == 0 || wide == 1) && r >= 1 && r <= WINDOW)
	needs(CODES_READY(ac) && IS_WINDOW(said_window) && NOTHING_LEFT(said) && EACH_BITS(SAID_BEFORE, r, ac, wide))
	writes(said_code[r], said_symbol[r], said_step[r], said_shown[r])
	gives(NOTHING_LEFT(said) && EACH_BITS(SAID_BEFORE, r + 1, ac, wide))
)
{
	KNOW_WIDTH();
	const int next = REST_NEXT(said_window, r), n = LENGTH_OF(ac, next);
	said_code[r] = said_symbol[r] = 0;
	said_step[r] = NO_STEP(ac, r, wide);
	said_shown[r] = 0;
	if (n <= r) {
		const int symbol = SYMBOL_OF(ac, next, n), left = BEHIND(symbol, n, r, wide);
		said_code[r] = n;
		said_symbol[r] = symbol;
		said_step[r] = STEP_SAYS(symbol, n, r, said_step[left], said_shown[left], wide);
		said_shown[r] = wide ? SHOWN_SAYS(said_window, symbol, n, r, said_step[left], said_shown[left], wide) : 0;
	}
}

/* Proof: unwind says_lane_codes.0:13; any-tables; z3; separate; cases WIDE_TABLE */
static void
says_lane_codes(const Codes *ac, int window, int wide)
PROMISE(
	needs(object(ac, sizeof(*ac)) && ONE_WIDTH && (wide == 0 || wide == 1) && CODES_READY(ac) && IS_WINDOW(window))
	writes(SAID_CODES)
	gives(said_window == window && SAID_ENTRY(ac, wide))
)
{
	KNOW_WIDTH();
	said_window = window;
	said_step[0] = said_shown[0] = 0;
	for (int r = 1; r <= WINDOW; r++)
		says_one_code(ac, r, wide);
}

/* ---- One lane and the program ---- */

/* How far the next look-up is behind the bits that the program has read: it has passed the first bits of a long code,
 * which the program reads at once, and is in front of the last bits of a value, which the program has read. */
#define X_BEHIND(kind, ones) ((kind) == 2 ? (ones) : (kind) == 3 ? -LATER : 0)
/* The place where the square began. The data of the lanes has 512 bytes behind it, which is more than any square needs. */
static int said_from;
/* The same for the block whose number is THE_NUMBER, as places in the lists, which are 8 more. When the block is over, also where it
 * ends, its part of the MCU, and how: the program has read a complete square between the two, or found out that it's wrong. */
typedef struct { uint32_t from, end; int part, begin_bit, end_bit, status; _Bool right, wrong; } SaidItem;
static SaidItem said_item;
/* Retain the result of the serial walk even after another block has changed said.
 * The lane lists number bits from the other end, with eight extra bits. */
#define ITEM_RECORDED(a) (((a).right || (a).wrong) && (a).status >= SQUARE_RUNNING && (a).status <= SQUARE_WRONG && \
	(a).right == ((a).status == SQUARE_COMPLETE && (uint32_t) (a).begin_bit + 8 == (a).from && (uint32_t) (a).end_bit + 8 == (a).end) && \
	(a).wrong == ((a).status == SQUARE_WRONG || (a).end_bit > LANE_TOP - 64))
#define ITEM_SAME(field) (said_item.field == before(said_item.field))
/* Whether all that is known about the scan, which has nothing to do with one of the numbers that can be any. Only then
 * the lanes promise something about their tables. */
static int said_sure;
#define LEAST_FROM (8 * DATA_MARGIN - 64)
#define NOT_FAR(s) (said_from >= LEAST_FROM && said_from <= LANE_TOP - 64 && (s).at <= said_from && (s).at >= said_from - (MOST_CODE + MOST_AC) * (s).k)
#define LANE_FAR NOT_FAR(said)
/* The program is at the place of x. At the start of a block, it hasn't read the first coefficient. */
#ifdef SEES_STEPS
#define RUNS_AT(s, x, ones, wide) ((s).status == SQUARE_RUNNING && INSIDE(s) && (X_KIND(x, wide) ? (s).k >= 1 && (s).k <= 63 : (s).k == 0) && NOT_FAR(s) && \
	(X_KIND(x, wide) != 2 || (LONG_ONES(ones) && !(~(s).window >> (64 - (ones))))) && \
	X_LEFT(x, wide) == 127 - (s).k && X_PLACE(x, wide) == (s).at + 8 - X_BEHIND(X_KIND(x, wide), ones))
#else
#define RUNS_AT(...) NEEDS_OPEN_STEPS
#endif
#define LANE_RUNS(x, ones, wide) RUNS_AT(said, x, ones, wide)
/* The square was complete on the way to x: x stands for the next one, or it had all coefficients. Then x can be anywhere,
 * but the bit that lanes_rounds() looks at is missing. */
#ifdef SEES_STEPS
#define LANE_ENDS(x, block, wide) (said.status == SQUARE_COMPLETE && (said.k == 64 ? X_LEFT(x, wide) < 64 : \
	LANE_INSIDE && X_KIND(x, wide) == 0 && X_BLOCK(x, wide) == (block) + 1 && X_PLACE(x, wide) == said.at + 8))
#else
#define LANE_ENDS(...) NEEDS_OPEN_STEPS
#endif
/* What is below the place in x and in a step adds up without a carry to it, and so do the coefficients. With wide tables,
 * the room can get a carry from below. */
#define BELOW(x, wide) ((x) & (((uint64_t) 1 << ((wide) ? WIDE_PLACE : AT_LEFT)) - 1))
#define NO_CARRY(x, step, wide) (BELOW(x, wide) + BELOW(step, wide) <= BELOW(~(uint64_t) 0, wide) && X_LEFT(x, wide) + PASSED_BY(step, wide) <= 127)
/* The next r bits of the program are the last ones of the window. */
#define SAID_LAST(r) (said.window >> 1 >> (63 - (r)) == (uint64_t) REST(said_window, r))

/* The first code in the lowest r bits, on the way to a number `x`. The rest of the entry for r bits is still in front of it.
 * Returns how many bits are left. Proof: open-steps; z3; object-bits 9; separate; cases WIDE_TABLE; parts 3 */
static int
says_next_code(const Codes *ac, int r, uint64_t x, int block, int wide)
PROMISE(
	needs(object(ac, sizeof(*ac)) && ONE_WIDTH && (wide == 0 || wide == 1) && r >= 1 && r <= WINDOW && SAID_ENTRY(ac, wide))
	needs(LANE_RUNS(x + said_step[r], ONES_OF(ac), wide) && X_KIND(x + said_step[r], wide) == 1 && SAID_LAST(r))
	needs(X_BLOCK(x + said_step[r], wide) == block && block >= 0 && block < 63 && NO_CARRY(x, said_step[r], wide))
	writes(SAID_STEPS)
	gives(returned >= 0 && returned < r && SAID_STATUS)
	gives(KNOWN(!SAID_RUNNING || LANE_RUNS(x + said_step[returned], ONES_OF(ac), wide)))
	gives(KNOWN(!SAID_RUNNING || X_BLOCK(x + said_step[returned], wide) == block))
	gives(KNOWN(!SAID_RUNNING || !returned || (X_KIND(x + said_step[returned], wide) == 1 && SAID_LAST(returned))))
	gives(KNOWN(!SAID_RUNNING || NO_CARRY(x, said_step[returned], wide)))
	gives(KNOWN(SAID_RUNNING || LANE_ENDS(x, block, wide)))
)
{
	KNOW_WIDTH();
	const int n = said_code[r], symbol = said_symbol[r];
	if (!n || (r < WINDOW && ALONE(symbol, n, r, wide) && !ALONE_STEP(symbol, n, r, wide)))
		return 0;
	const int left = BEHIND(symbol, n, r, wide), last = ALONE(symbol, n, r, wide) || NOT_BOTH(RUN_OF(symbol) + 1, said_step[left], said_shown[left], wide);
	says_code(ac);
	says_lane_step();
	return last ? 0 : left;
}

/* All codes for the lowest r bits of the window. x: the number behind them. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_lane_entry(const Codes *ac, int r, uint64_t x, int block, int wide)
PROMISE(
	needs(object(ac, sizeof(*ac)) && ONE_WIDTH && (wide == 0 || wide == 1) && SAID_ENTRY(ac, wide) && r >= 0 && r <= WINDOW)
	needs(LANE_RUNS(x + said_step[r], ONES_OF(ac), wide) && X_KIND(x + said_step[r], wide) == 1 && SAID_LAST(r))
	needs(X_BLOCK(x + said_step[r], wide) == block && block >= 0 && block < 63 && NO_CARRY(x, said_step[r], wide))
	writes(SAID_STEPS)
	gives(SAID_STATUS)
	gives(KNOWN(SAID_RUNNING ? LANE_RUNS(x, ONES_OF(ac), wide) && X_BLOCK(x, wide) == block : LANE_ENDS(x, block, wide)))
)
{
	KNOW_WIDTH();
	known(int, ones, ONES_OF(ac));
	while (r > 0 && SAID_RUNNING)
	LOOP(
		writes(r, SAID_STEPS)
		keeps(r >= 0 && r <= WINDOW && SAID_STATUS)
		keeps(KNOWN(!SAID_RUNNING || LANE_RUNS(x + said_step[r], ones, wide)))
		keeps(KNOWN(!SAID_RUNNING || (X_BLOCK(x + said_step[r], wide) == block && NO_CARRY(x, said_step[r], wide))))
		keeps(KNOWN(!SAID_RUNNING || !r || (X_KIND(x + said_step[r], wide) == 1 && SAID_LAST(r))))
		keeps(KNOWN(SAID_RUNNING || LANE_ENDS(x, block, wide)))
		lessens(r)
	)
		r = says_next_code(ac, r, x, block, wide);
}

/* ---- A look-up ---- */

/* This is STEP_GOES() for the number in front of it. */
#define STEP_LEADS(x, step, wide) (PASSED_BY(step, wide) <= MOST_PASSED && STEP_BITS(step, wide) <= 32 && (STEP_ROOM(step, wide) == 63 || (STEP_ROOM(step, wide) <= MOST_SHIFT && \
	X_KIND((x) - (step), wide) == 1 && (X_PLACE(x, wide) < 64 || X_PLACE((x) - (step), wide) == X_PLACE(x, wide) - STEP_ROOM(step, wide)))))

#define CHOOSE_CODE(r) (choose(any_code[r], said_code[r]) && choose(any_symbol[r], said_symbol[r]))
/* choose() for a number of 64 bits */
#ifdef CHOOSE
#define CHOOSE_LONG(any, said) CHOICE(CHOSEN_##any, ((any) == (said)), 1, )
#else
#define CHOOSE_LONG(any, said) choose(any, said)
#endif
#define CHOOSE_STEP(r) (CHOOSE_LONG(any_step[r], said_step[r]) && CHOOSE_LONG(any_shown[r], said_shown[r]))
#define CHOOSE_BITS(r) (CHOOSE_CODE(r) && CHOOSE_STEP(r))
/* What is right for any window is right for this one. Proof: any-tables; choose; z3; cases WIDE_TABLE */
static void
says_other_entry(const uint32_t *t, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(ac, sizeof(*ac)) && SAID_ENTRY(ac, wide) && OTHERS_RIGHT(any, t, ac, wide))
	needs(choose(any_window, said_window) && CHOOSE_STEP(0) && CHOOSE_BITS(1) && CHOOSE_BITS(2) && CHOOSE_BITS(3) && CHOOSE_BITS(4) && CHOOSE_BITS(5) && CHOOSE_BITS(6))
	needs(CHOOSE_BITS(7) && CHOOSE_BITS(8) && CHOOSE_BITS(9) && CHOOSE_BITS(10) && CHOOSE_BITS(11) && CHOOSE_BITS(12))
	writes()
	gives(KIND_IS(said, t, said_step[WINDOW], said_shown[WINDOW], wide))
)
{
	(void) t;
	(void) ac;
	(void) wide;
}

/* The same at the start of a block. Proof: any-tables; choose; z3; cases WIDE_TABLE */
static void
says_start_entry(const uint32_t *t, const Codes *dc, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && SAID_ENTRY(ac, wide) && CHANGE_KNOWN(said, dc) && STARTS_RIGHT(any, t, dc, ac, wide))
	needs(choose(any_window, said_window) && CHOOSE_STEP(0) && CHOOSE_BITS(1) && CHOOSE_BITS(2) && CHOOSE_BITS(3) && CHOOSE_BITS(4) && CHOOSE_BITS(5) && CHOOSE_BITS(6))
	needs(CHOOSE_BITS(7) && CHOOSE_BITS(8) && CHOOSE_BITS(9) && CHOOSE_BITS(10) && CHOOSE_BITS(11) && CHOOSE_BITS(12))
	needs(choose(any_first_code, said_first_code) && choose(any_first_size, said_first_size))
	writes()
	gives(KIND_IS(said, t, START_STEP(said, wide), START_SHOWN(said, wide), wide))
)
{
	(void) t;
	(void) dc;
	(void) ac;
	(void) wide;
}

/* and for the last bits of a value. Proof: any-tables; choose; z3; cases WIDE_TABLE */
static void
says_later_entry(const uint32_t *t, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(ac, sizeof(*ac)) && SAID_ENTRY(ac, wide) && LATERS_RIGHT(any, t, ac, wide))
	needs(choose(any_window, said_window) && CHOOSE_STEP(0) && CHOOSE_BITS(1) && CHOOSE_BITS(2) && CHOOSE_BITS(3) && CHOOSE_BITS(4) && CHOOSE_BITS(5) && CHOOSE_BITS(6))
	needs(CHOOSE_BITS(7) && CHOOSE_BITS(8) && CHOOSE_BITS(9) && CHOOSE_BITS(10) && CHOOSE_BITS(11) && CHOOSE_BITS(12))
	writes()
	gives(KIND_IS(said, t, BOTH_STEPS(LATER_STEP(wide), said_step[WINDOW - LATER]), said_shown[WINDOW - LATER], wide))
)
{
	(void) t;
	(void) ac;
	(void) wide;
}

/* and for the rest of a long code. Proof: any-tables; choose; z3; cases WIDE_TABLE */
static void
says_rest_entry(const uint32_t *t, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(ac, sizeof(*ac)) && RESTS_KNOWN(said, ac) && RESTS_RIGHT(any, t, ac, wide))
	needs(choose(any_window, said_window) && choose(any_rest_code, said_rest_code) && choose(any_rest_symbol, said_rest_symbol))
	writes()
	gives(KIND_IS(said, t, said_rest_code ? REST_SAYS(said_rest_symbol, said_rest_code - ONES_OF(ac), wide) : UNKNOWN_STEP(wide), said_rest_code ? REST_SHOWN(said_rest_symbol) : 0, wide))
)
{
	(void) t;
	(void) ac;
	(void) wide;
}

/* The code of a first coefficient at the start of the window. Proof: open-steps; z3 */
static void
says_start_number(const Codes *dc)
PROMISE(
	needs(object(dc, sizeof(*dc)) && CODES_READY(dc) && IS_WINDOW(said_window))
	writes(said_first_code, said_first_size)
	gives(CHANGE_KNOWN(said, dc) && FIRST_FITS(said))
)
{
	const int next = REST_NEXT(said_window, WINDOW), n = LENGTH_OF(dc, next);
	said_first_code = n <= WINDOW ? n : 0;
	said_first_size = n <= WINDOW ? SYMBOL_OF(dc, next, n) : 0;
}

/* The long code whose rest the window is. Proof: open-steps; z3 */
static void
says_long_number(const Codes *ac)
PROMISE(
	needs(object(ac, sizeof(*ac)) && CODES_READY(ac) && LONG_CODES(ac) && IS_WINDOW(said_window))
	writes(said_rest_code, said_rest_symbol)
	gives(RESTS_KNOWN(said, ac) && REST_FITS(said))
)
{
	const int next = BEHIND_ONES(said_window, ONES_OF(ac)), n = LENGTH_OF(ac, next);
	said_rest_code = n > WINDOW && n <= 16 ? n : 0;
	said_rest_symbol = said_rest_code ? SYMBOL_OF(ac, next, n) : 0;
}

/* Some proofs are easier for what comes next in a square, one kind at a time. */
#ifdef LANE_KIND
#define ONE_KIND ((kind) == LANE_KIND)
#define KNOW_KIND() (kind = LANE_KIND)
#else
#define ONE_KIND ((kind) >= 0 && (kind) < 4)
#define KNOW_KIND() ((void) 0)
#endif
/* The table for this kind is right, */
#ifdef SEES_STEPS
#define KIND_RIGHT(t, dc, ac, kind, wide) (((kind) != 0 || STARTS_RIGHT(any, t, dc, ac, wide)) && ((kind) != 1 || OTHERS_RIGHT(any, t, ac, wide)) && \
	((kind) != 2 || RESTS_RIGHT(any, t, ac, wide)) && ((kind) != 3 || LATERS_RIGHT(any, t, ac, wide)))
#else
#define KIND_RIGHT(...) NEEDS_OPEN_STEPS
#endif
/* the numbers for the window are known, */
#define SAID_NUMBERS(dc, ac, kind, wide) ((kind) == 2 ? RESTS_KNOWN(said, ac) : SAID_ENTRY(ac, wide) && ((kind) != 0 || CHANGE_KNOWN(said, dc)))
/* and with them its entry has this step. */
#ifdef SEES_STEPS
#define SAID_STEP(kind, ones, wide) ((kind) == 0 ? START_STEP(said, wide) : (kind) == 1 ? said_step[WINDOW] : (kind) == 3 ? BOTH_STEPS(LATER_STEP(wide), said_step[WINDOW - LATER]) : \
	said_rest_code ? REST_SAYS(said_rest_symbol, said_rest_code - (ones), wide) : UNKNOWN_STEP(wide))
#else
#define SAID_STEP(...) NEEDS_OPEN_STEPS
#endif
#define SAID_OTHERS said_first_code, said_first_size, said_rest_code, said_rest_symbol

/* The entry for these bits says what its codes mean. Proof: any-tables; z3; separate; cases WIDE_TABLE LANE_KIND:4 */
static void
says_entry(const uint32_t *t, const Codes *dc, const Codes *ac, int seen, int kind, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && CODES_READY(dc) && CODES_READY(ac) && seen >= 0 && seen < TABLE && ONE_KIND)
	needs((kind != 2 || LONG_CODES(ac)) && KIND_RIGHT(t, dc, ac, kind, wide))
	writes(SAID_CODES, SAID_OTHERS)
	gives(said_window == TABLE - 1 - seen && SAID_NUMBERS(dc, ac, kind, wide))
	gives(STEP_IN(t, seen, wide) == (seen ? SAID_STEP(kind, ONES_OF(ac), wide) : 0))
)
{
	KNOW_WIDTH();
	KNOW_KIND();
	if (kind != 2)
		says_lane_codes(ac, TABLE - 1 - seen, wide);
	if (kind == 0) {
		says_start_number(dc);
		says_start_entry(t, dc, ac, wide);
	}
	else if (kind == 1)
		says_other_entry(t, ac, wide);
	else if (kind == 2) {
		said_window = TABLE - 1 - seen;
		says_long_number(ac);
		says_rest_entry(t, ac, wide);
	}
	else
		says_later_entry(t, ac, wide);
}

/* ---- The program at a look-up ---- */

/* In promises: the program is at the place of x, and the window and its step are known. */
#define LOOKS_UP(kind, numbers) \
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && object(ac, sizeof(*ac)) && CODES_READY(ac) && numbers && step == SAID_STEP(kind, ONES_OF(ac), wide)) \
	needs(LANE_RUNS(x, ONES_OF(ac), wide) && X_KIND(x, wide) == (kind) && X_BLOCK(x, wide) < 63 && X_ROOM(x, wide) >= 64) \
	writes(SAID_STEPS) \
	gives(SAID_STATUS) \
	gives(KNOWN(SAID_RUNNING ? LANE_RUNS(x - step, ONES_OF(ac), wide) && X_BLOCK(x - step, wide) == X_BLOCK(x, wide) : LANE_ENDS(x - step, X_BLOCK(x, wide), wide)))

/* The program finds the code of a first coefficient that the window has. Proof: open-steps; z3 */
static void
says_start_code(const Codes *dc)
PROMISE(
	needs(object(dc, sizeof(*dc)) && CODES_READY(dc) && CHANGE_KNOWN(said, dc) && said_first_code && said_window == (int) (said.window >> (64 - WINDOW)))
	writes(said.length, said.symbol)
	gives(said.length == 17 || (said.length == said_first_code && said.symbol == said_first_size))
)
{
	says_code(dc);
}

/* The start of a block. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_starts(const Codes *dc, const Codes *ac, uint64_t x, uint64_t step, int wide)
PROMISE(
	needs(object(dc, sizeof(*dc)) && CODES_READY(dc))
	LOOKS_UP(0, SAID_NUMBERS(dc, ac, 0, wide))
	needs(said_window == (int) (said.window >> (64 - WINDOW)))
	writes(said.first)
)
{
	KNOW_WIDTH();
	const int n = said_first_code, size = said_first_size;
	if (!n || size > MOST_DC)
		return;
	says_start_code(dc);
	says_lane_first();
	const int left = FIRST_LEFT(size, n), alone = FIRST_FAR(size, n) || NOT_BOTH(1, said_step[left], said_shown[left], wide);
	if (!alone && SAID_RUNNING)
		says_lane_entry(ac, left, x - step, X_BLOCK(x, wide), wide);
}

/* The last bits of a value, which the program has read. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_laters(const Codes *ac, uint64_t x, uint64_t step, int wide)
PROMISE(
	LOOKS_UP(3, SAID_ENTRY(ac, wide))
	needs(said_window == (int) (LANE_WINDOW(said.at + LATER) >> (64 - WINDOW)))
)
{
	KNOW_WIDTH();
	says_same_bits(said.at + LATER, LATER);
	says_lane_entry(ac, WINDOW - LATER, x - step, X_BLOCK(x, wide), wide);
}

/* The program finds the long code whose rest the window is. Proof: open-steps; z3 */
static void
says_long_code(const Codes *ac)
PROMISE(
	needs(object(ac, sizeof(*ac)) && CODES_READY(ac) && RESTS_KNOWN(said, ac) && said_rest_code && LONG_CODES(ac))
	needs(!(~said.window >> (64 - ONES_OF(ac))) && said_window == (int) (said.window << ONES_OF(ac) >> (64 - WINDOW)))
	writes(said.length, said.symbol)
	gives(said.length == 17 || (said.length == said_rest_code && said.symbol == said_rest_symbol))
)
{
	says_code(ac);
}

/* The rest of a long code, which the program reads now. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_rests(const Codes *ac, uint64_t x, uint64_t step, int wide)
PROMISE(
	LOOKS_UP(2, RESTS_KNOWN(said, ac))
	needs(said_window == (int) (LANE_WINDOW(said.at - ONES_OF(ac)) >> (64 - WINDOW)))
)
{
	KNOW_WIDTH();
	(void) x;
	(void) step;
	if (!said_rest_code)
		return;
	says_same_bits(said.at, ONES_OF(ac));
	says_long_code(ac);
	says_lane_step();
}

/* ---- The look-ups of a round ---- */

/* The highest bits of a word are those at the place of x, after so many others. Or there are none. */
#define WORD_FOLLOWS(w, x, gone, wide) (X_PLACE(x, wide) >= 8 && X_PLACE(x, wide) <= LANE_TOP + 8 && !(((w) << 8 ^ ~LANE_WINDOW(X_PLACE(x, wide) - 8)) >> (8 + (gone))))
#define NEXT_ENTRY(w) ((int) ((uint64_t) (w) >> (AHEAD + 1 - WINDOW) & (TABLE - 1)))
#define WORD_EMPTY(w) (!NEXT_ENTRY(w))
/* After some look-ups of a round, x is in order, whatever the data is: it's in the same block, or at the start of the next one
 * without any more bits. Otherwise another code comes next. After three look-ups, the word doesn't matter. */
#define X_PLAIN(x, wide) (X_LOW(x, wide) & PLAIN)
/* Starting another block resets the room for lookups, the coefficient
 * counter and the flag for a plain block, including after lane_step. */
#define FRESH_BLOCK(x, wide) (X_KIND(x, wide) == 0 && X_LEFT(x, wide) == 127 && X_ROOM(x, wide) >= 255 && X_PLAIN(x, wide))
#ifdef SEES_STEPS
#define LANE_ANY(x, w, block, looks, ones, wide) (X_ROOM(x, wide) >= 255 - 64 * (looks) && X_LEFT(x, wide) >= 64 - (looks) * MOST_PASSED && (X_KIND(x, wide) != 2 || LONG_ONES(ones)) && \
	((X_BLOCK(x, wide) == (block) && (!(looks) || X_KIND(x, wide) == 1) && X_PLAIN(x, wide)) || \
	((looks) && (X_BLOCK(x, wide) == (block) || (X_BLOCK(x, wide) == (block) + 1 && X_KIND(x, wide) == 0)) && ((looks) > 2 || WORD_EMPTY(w)))))
#else
#define LANE_ANY(...) NEEDS_OPEN_STEPS
#endif
/* and x and the program are at the same place, or the square is complete. */
#ifdef SEES_STEPS
#define LANE_STATE(x, w, block, looks, ones, wide) (SAID_RUNNING ? LANE_RUNS(x, ones, wide) && X_BLOCK(x, wide) == (block) && \
	((looks) > 2 || ((looks) && WORD_EMPTY(w)) || WORD_FOLLOWS(w, x, (looks) * MOST_SHIFT, wide)) : \
	said.k == 64 ? said.status == SQUARE_COMPLETE && X_LEFT(x, wide) <= 63 : LANE_ENDS(x, block, wide) && ((looks) > 2 || WORD_EMPTY(w)))
#else
#define LANE_STATE(...) NEEDS_OPEN_STEPS
#endif
#define LOOKED_UP STEP_IN(t, NEXT_ENTRY(w), wide)

/* The word after a step is right for the place behind it. Proof: z3; separate; cases WIDE_TABLE */
static void
says_word(uint64_t x, uint64_t w, uint64_t step, int gone, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && gone >= 0 && gone <= 2 * MOST_SHIFT && WORD_FOLLOWS(w, x, gone, wide) && STEP_LEADS(x, step, wide))
	needs(X_PLACE(x, wide) >= 64)
	writes()
	gives(WORD_EMPTY(w << STEP_ROOM(step, wide)) || (X_KIND(x - step, wide) == 1 && (gone + MOST_SHIFT > 2 * MOST_SHIFT || WORD_FOLLOWS(w << STEP_ROOM(step, wide), x - step, gone + MOST_SHIFT, wide))))
)
{
	KNOW_WIDTH();
	const int room = STEP_ROOM(step, wide);
	if (room <= MOST_SHIFT)
		says_same_bits(X_PLACE(x, wide) - 8, room);
}

/* Whatever the bits are, x stays in order. Proof: open-steps; z3; separate; cases WIDE_TABLE LANE_KIND:4 */
static void
says_fits(uint64_t x, uint64_t w, uint64_t step, int block, int looks, int ones, int kind, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && ONE_KIND && looks >= 0 && looks < 3 && block >= 0 && block < 63 && LANE_ANY(x, w, block, looks, ones, wide))
	needs(IS_WINDOW(said_window) && (kind != 0 || FIRST_FITS(said)) && (kind == 2 ? REST_FITS(said) && LONG_ONES(ones) : NOTHING_LEFT(said) && EACH_BITS(STEP_SAID, ones, wide)))
	needs(NEXT_ENTRY(w) ? X_KIND(x, wide) == kind && step == SAID_STEP(kind, ones, wide) : !step)
	writes()
	gives(LANE_ANY(x - step, w << STEP_ROOM(step, wide), block, looks + 1, ones, wide))
	gives(STEP_ROOM(step, wide) <= 63 && X_LEFT(x - step, wide) <= X_LEFT(x, wide) && (!NEXT_ENTRY(w) || STEP_LEADS(x, step, wide)))
)
{
	(void) x;
	(void) w;
	(void) step;
	(void) block;
	(void) looks;
	(void) ones;
	(void) kind;
	(void) wide;
}

#define SAID_LOOKS SAID_STEPS, SAID_CODES, SAID_OTHERS, said.first
/* What the look-ups of a round change besides */
#define SAID_LOOKED SAID_PLACE, said_word, said_look
/* One look-up. t: the table for the kind of x, or for other coefficients if it isn't the first look-up
 * Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_look(const uint32_t *t, const Codes *dc, const Codes *ac, uint64_t x, uint64_t w, int block, int looks, int wide)
PROMISE(
	SOME_ENTRIES(t, TABLE)
	needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && CODES_READY(dc) && CODES_READY(ac) && looks >= 0 && looks < 3 && block >= 0 && block < 63)
	needs(KIND_RIGHT(t, dc, ac, looks ? 1 : X_KIND(x, wide), wide) && LANE_ANY(x, w, block, looks, ONES_OF(ac), wide))
	needs(SAID_STATUS && KNOWN((looks || SAID_RUNNING) && LANE_STATE(x, w, block, looks, ONES_OF(ac), wide)))
	writes(SAID_LOOKS)
	gives(SAID_STATUS && STEP_ROOM(LOOKED_UP, wide) <= 63)
	gives(LANE_ANY(x - LOOKED_UP, w << STEP_ROOM(LOOKED_UP, wide), block, looks + 1, ONES_OF(ac), wide))
	gives(KNOWN(LANE_STATE(x - LOOKED_UP, w << STEP_ROOM(LOOKED_UP, wide), block, looks + 1, ONES_OF(ac), wide)))
)
{
	KNOW_WIDTH();
	const int seen = NEXT_ENTRY(w), kind = looks ? 1 : X_KIND(x, wide);
	const uint64_t step = STEP_IN(t, seen, wide);
	says_entry(t, dc, ac, seen, kind, wide);
	says_fits(x, w, step, block, looks, ONES_OF(ac), kind, wide);
	if (!seen || !SAID_RUNNING)
		return;
	if (kind == 0)
		says_starts(dc, ac, x, step, wide);
	else if (kind == 1)
		says_lane_entry(ac, WINDOW, x - step, block, wide);
	else if (kind == 2)
		says_rests(ac, x, step, wide);
	else
		says_laters(ac, x, step, wide);
	says_word(x, w, step, looks * MOST_SHIFT, wide);
}

/* ---- A lane ---- */

/* The one that the program follows, if there is any, and how many ones all long codes for a part of an MCU start with */
static int said_lane, said_ones[16];
#define LANE_FOLLOWED (said_lane >= 0 && said_lane < LANES)
#define IS_FOLLOWED (said_lane & (LANES - 1))
/* The codes for a part of an MCU, and its tables, as ac_of() and steps_of() find them */
#define PART_DC(p) (&lane_codes[lanes.dc[(p) & 15] & (MOST_CODES - 1)])
#define PART_AC(p) (&lane_codes[lanes.ac[(p) & 15] & (MOST_CODES - 1)])
/* They are never the same: all codes for first coefficients are in front of the others. */
#define TWO_CODES(p) ((lanes.dc[(p) & 15] & (MOST_CODES - 1)) < AC && (lanes.ac[(p) & 15] & (MOST_CODES - 1)) >= AC)
/* How many ones all long codes of the block start with in which x is */
#define X_ONES(x, wide) said_ones[lane_part[X_BLOCK(x, wide)] & 15]
#define PART_STEPS(p, kind, wide) (lane_steps + (((lanes.tables[(p) & 15] & 1) * 4 + (kind)) * TABLE << 2 * (wide)))
#ifdef SEES_STEPS
#define PART_RIGHT(p, wide) (TWO_CODES(p) && said_ones[(p) & 15] == ONES_OF(PART_AC(p)) && CODES_READY(PART_DC(p)) && CODES_READY(PART_AC(p)) && STARTS_RIGHT(any, PART_STEPS(p, 0, wide), PART_DC(p), PART_AC(p), wide) && \
	OTHERS_RIGHT(any, PART_STEPS(p, 1, wide), PART_AC(p), wide) && RESTS_RIGHT(any, PART_STEPS(p, 2, wide), PART_AC(p), wide) && LATERS_RIGHT(any, PART_STEPS(p, 3, wide), PART_AC(p), wide))
#else
#define PART_RIGHT(...) NEEDS_OPEN_STEPS
#endif
/* At the start of a round, the lane is where the program is. */
#define BEGINS_AT(s, x, block, ones, wide) (LANE_ANY(x, 0, block, 0, ones, wide) && ((s).status == SQUARE_WRONG || RUNS_AT(s, x, ones, wide)))
#define LANE_BEGINS(x, block, ones, wide) BEGINS_AT(said, x, block, ones, wide)

/* ---- The rounds of a turn ---- */

anything(any_in_list);
anything(any_mask);
anything(any_number);
#define PARTS_RIGHT(wide) whichever(any_in_list, 64, PART_RIGHT(lane_part[any_in_list], wide))
/* What is right for the part of any block is right for that of this one. Proof: any-tables; choose; z3; separate; cases WIDE_TABLE */
static void
says_part(int block, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && object(lane_steps, STEPS_BYTES(wide)) && LANE_CODES && block >= 0 && block < 64)
	needs(PARTS_RIGHT(wide) && choose(any_in_list, block))
	writes()
	gives(PART_RIGHT(lane_part[block], wide))
)
{
	(void) block;
	(void) wide;
}

/* and so are the bits that a round sets, see lanes_ready(). Proof: open-steps; choose */
#ifdef SEES_STEPS
#define MASK_IS(n, wide) (lane_masks[n] == ((wide) ? ((uint64_t) 1 << WIDE_PLACE) - ((uint64_t) 1 << WIDE_ROOM) | (PLAIN | ((n) < 64 ? LEFT_MASK : 0)) >> AT_LEFT : \
	(uint64_t) ((1 << AT_LEFT) - 1) | PLAIN | ((n) < 64 ? LEFT_MASK : 0)))
#else
#define MASK_IS(...) NEEDS_OPEN_STEPS
#endif
#define MASK_RIGHT(n, wide) ((n) < 0 || (n) > 255 || MASK_IS(n, wide))
static void
says_mask(int n, int wide)
PROMISE(needs(MASK_RIGHT(any_mask, wide) && choose(any_mask, n)) writes() gives(MASK_RIGHT(n, wide)))
{
	(void) n;
	(void) wide;
}

/* At the start of a round, the lane is in one of its first blocks. */
#ifdef SEES_STEPS
#define GOES_AT(s, x, round, wide) ((round) >= 0 && (round) <= ROUNDS && X_BLOCK(x, wide) <= MCU_BLOCKS + (round) && BEGINS_AT(s, x, X_BLOCK(x, wide), X_ONES(x, wide), wide))
#else
#define GOES_AT(...) NEEDS_OPEN_STEPS
#endif
#define LANE_GOES(x, round, wide) GOES_AT(said, x, round, wide)
/* Where the program was at the start of a round, in case that it has to be repeated */
static struct { int status, at, k; uint64_t window; } said_old;
#define SAID_IS_OLD (said_old.status == said.status && said_old.at == said.at && said_old.k == said.k && said_old.window == said.window)
static void
says_keep(void)
PROMISE(writes(whole(&said_old)) gives(SAID_IS_OLD))
{
	said_old.status = said.status;
	said_old.at = said.at;
	said_old.k = said.k;
	said_old.window = said.window;
}
static void
says_again(void)
PROMISE(writes(said.status, said.at, said.k, said.window) gives(SAID_IS_OLD))
{
	said.status = said_old.status;
	said.at = said_old.at;
	said.k = said_old.k;
	said.window = said_old.window;
}
/* At its end, x is this if it was `before`. */
#ifdef SEES_STEPS
#define LANE_WENT(before, x, wide) (LANE_ANY(x, 0, X_BLOCK(before, wide), 3, X_ONES(before, wide), wide) && SAID_STATUS && \
	KNOWN(LANE_STATE(x, 0, X_BLOCK(before, wide), 3, X_ONES(before, wide), wide)))
#else
#define LANE_WENT(...) NEEDS_OPEN_STEPS
#endif

/* The lane is still in its block, where the program is, */
#define LANE_ON(x, block, ones, wide) (X_BLOCK(x, wide) == (block) && LANE_BEGINS(x, block, ones, wide))
/* or at the start of the next one, and the program is at the end of this one. */
#ifdef SEES_STEPS
#define LANE_OVER(x, block, wide) (X_BLOCK(x, wide) == (block) + 1 && X_KIND(x, wide) == 0 && SAID_STATUS && KNOWN(said.status == SQUARE_COMPLETE && LANE_INSIDE && X_PLACE(x, wide) == said.at + 8))
#else
#define LANE_OVER(...) NEEDS_OPEN_STEPS
#endif

/* Where a round of this block has led: to one of both, also in the middle of the block */
#ifdef SEES_STEPS
#define LANE_LEFT_AT(x, block, ones, wide) (LANE_OVER(x, block, wide) || ((X_KIND(x, wide) != 0 || X_BLOCK(x, wide) == (block)) && SAID_STATUS && KNOWN(LANE_STATE(x, 0, block, 3, ones, wide))))
#else
#define LANE_LEFT_AT(...) NEEDS_OPEN_STEPS
#endif

/* The program starts again with each block, also if the one before it was wrong. But a lane only comes to
 * the next one where the program has ended this one. x: the lane with the bits of `mask`
 * Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_next_round(uint64_t x, uint64_t mask, int block, int ones, int next, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && block >= 0 && block < 63)
	needs(X_KIND(x, wide) == 0 ? X_BLOCK(x, wide) == block || X_BLOCK(x, wide) == block + 1 : LANE_ANY(x, 0, block, 3, ones, wide) && X_LEFT(x, wide) >= 64)
	needs(LANE_LEFT_AT(x, block, ones, wide))
	needs(mask == ((wide) ? ((uint64_t) 1 << WIDE_PLACE) - ((uint64_t) 1 << WIDE_ROOM) | (PLAIN | (X_KIND(x, wide) ? 0 : LEFT_MASK)) >> AT_LEFT : (uint64_t) ((1 << AT_LEFT) - 1) | PLAIN | (X_KIND(x, wide) ? 0 : LEFT_MASK)))
	needs(next == ones || X_KIND(x, wide) == 0)
	writes(said.status, said.at, said.window, said.k, said_from)
	gives(said_from == (X_KIND(x, wide) ? before(said_from) : (int) ITEM_PLACE(x, wide) - 8) && ITEM_PLACE(x | mask, wide) == ITEM_PLACE(x, wide))
	gives(X_BLOCK(x | mask, wide) <= block + 1 && LANE_BEGINS(x | mask, X_BLOCK(x | mask, wide), next, wide))
	gives(X_KIND(x | mask, wide) == X_KIND(x, wide) && X_BLOCK(x | mask, wide) == X_BLOCK(x, wide) && (X_KIND(x, wide) == 0 || X_BLOCK(x, wide) == block))
)
{
	KNOW_WIDTH();
	(void) mask;
	(void) block;
	(void) ones;
	(void) next;
	if (X_KIND(x, wide))
		return;
	said.k = 0;
	/* It doesn't follow a lane that is somewhere behind the data. */
	const int from = X_PLACE(x, wide);
	said_from = (int) ITEM_PLACE(x, wide) - 8;
	said.status = from >= LEAST_FROM + 8 && from <= LANE_TOP - 56 ? SQUARE_RUNNING : SQUARE_WRONG;
	if (!SAID_RUNNING)
		return;
	said.at = from - 8;
	said.window = LANE_WINDOW(said.at);
}
/* THE_NUMBER is the one of the block that ends here, or of the one that begins. to: where the number of block 0 is */
#define ITEM_ENDS(to, x, block, wide) (ANY_NUMBER == (to) + (uint32_t) (block) && X_KIND(x, wide) == 0 && X_BLOCK(x, wide) == (block) + 1)
#define ITEM_BEGINS(to, x, wide) (ANY_NUMBER == (to) + (uint32_t) X_BLOCK(x, wide) && X_KIND(x, wide) == 0)
/* Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_item(uint32_t to, uint64_t x, int block, int ones, int wide)
PROMISE(
	needs(LANE_LISTS && ONE_WIDTH && (wide == 0 || wide == 1) && block >= 0 && block < 63 && LANE_LEFT_AT(x, block, ones, wide))
	needs(!ITEM_ENDS(to, x, block, wide) || (uint32_t) said_from + 8 == said_item.from)
	writes(whole(&said_item))
	gives(said_item.from == (ITEM_BEGINS(to, x, wide) ? ITEM_PLACE(x, wide) : before(said_item.from)))
	gives(!ITEM_ENDS(to, x, block, wide) || (said_item.end == ITEM_PLACE(x, wide) && said_item.part == lane_part[block] && ITEM_RECORDED(said_item)))
	gives(!ITEM_ENDS(to, x, block, wide) || (said_item.status == said.status && said_item.begin_bit == said_from && said_item.end_bit == said.at))
	gives(!ITEM_ENDS(to, x, block, wide) || !said_item.right || (said.status == SQUARE_COMPLETE && (uint32_t) said.at + 8 == said_item.end))
	gives(ITEM_ENDS(to, x, block, wide) || ITEM_BEGINS(to, x, wide) ||
		(ITEM_SAME(right) && ITEM_SAME(wrong) && ITEM_SAME(status) && ITEM_SAME(begin_bit) && ITEM_SAME(end_bit) && ITEM_SAME(end) && ITEM_SAME(part)))
)
{
	KNOW_WIDTH();
	(void) ones;
	const uint32_t place = ITEM_PLACE(x, wide);
	if (ITEM_ENDS(to, x, block, wide)) {
		said_item.end = place;
		said_item.part = lane_part[block];
		said_item.begin_bit = said_from;
		said_item.end_bit = said.at;
		said_item.status = said.status;
		said_item.right = said.status == SQUARE_COMPLETE && (uint32_t) said.at + 8 == place && (uint32_t) said_from + 8 == said_item.from;
		/* No square ends in front of the data. */
		said_item.wrong = said.status == SQUARE_WRONG || said.at > LANE_TOP - 64;
	}
	if (ITEM_BEGINS(to, x, wide)) {
		said_item.from = place;
		said_item.right = said_item.wrong = 0;
	}
}
#define SAYS_NEXT_ROUND(i, block, ones, x) if ((i) == said_lane) { \
	says_item(lane_to[i], x, block, ones, wide); \
	says_mask((int) INDEX_OF(X_LOW(x, wide)), wide); \
	says_next_round(x, lane_masks[INDEX_OF(X_LOW(x, wide))], block, ones, X_ONES(x, wide), wide); \
}

/* ---- A block with all coefficients ---- */

/* Whether the functions that read one code after the other do so for the lane that is followed */
static int said_here;
static void
says_here(int here)
PROMISE(writes(said_here) gives(said_here == here))
{
	said_here = here;
}
/* The codes of a part, and its table for single ones */
#ifdef SEES_STEPS
#define CODES_RIGHT(p) (CODES_READY(PART_DC(p)) && CODES_READY(PART_AC(p)) && said_ones[(p) & 15] == ONES_OF(PART_AC(p)))
#else
#define CODES_RIGHT(...) NEEDS_OPEN_STEPS
#endif
#define SINGLES_RIGHT(p) SINGLE_RIGHT(lane_single[lanes.tables[(p) & 15] & 1], PART_AC(p))
#define SINGLE_SAYS(symbol, n) (!SIZE_OF(symbol) && RUN_OF(symbol) < 15 ? 0 : RUN_OF(symbol) << AT_RUN | SIZE_OF(symbol) << AT_SIZE | (n))
#ifdef SEES_STEPS
#define SINGLE_RIGHT(t, c) (!ANY_CODE(c) || (t)[any_next >> (16 - SINGLE_BITS)] == (any_length <= SINGLE_BITS ? SINGLE_SAYS(ANY_SYMBOL(c), any_length) : 0))
#else
#define SINGLE_RIGHT(...) NEEDS_OPEN_STEPS
#endif
/* The highest n bits are those that come next in the program. */
#define HAS_NEXT_BITS(bits, n) (!(((bits) ^ said.window) >> 1 >> (63 - (n))))
/* All lanes have the same kind of tables. */
#define LANES_WIDE (!!lanes.values)
#ifdef WIDE_TABLE
#define ONE_LANES_WIDTH (LANES_WIDE == WIDE_TABLE)
#else
#define ONE_LANES_WIDTH 1
#endif

/* The next code is in the table for single ones. Proof: open-steps; choose */
static void
says_lane_single(const uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << SINGLE_BITS) && object(c, sizeof(*c)) && SAID_CODE(c) && SINGLE_RIGHT(t, c))
	needs(choose(any_next, said.window >> 48) && choose(any_length, said.length))
	writes()
	gives(said.length == 17 || t[said.window >> (64 - SINGLE_BITS)] == (said.length <= SINGLE_BITS ? SINGLE_SAYS(said.symbol, said.length) : 0))
)
{
	(void) t;
	(void) c;
}
#define SAID_HERE(...) if (said_here) { __VA_ARGS__; }

#define ALL_CODES_RIGHT whichever(any_in_list, 64, CODES_RIGHT(lane_part[any_in_list]) && SINGLES_RIGHT(lane_part[any_in_list]))
/* The same about its codes. Proof: any-tables; choose; z3; separate */
static void
says_part_codes(int block)
PROMISE(
	needs(LANE_CODES && block >= 0 && block < 64 && ALL_CODES_RIGHT && choose(any_in_list, block))
	writes()
	gives(CODES_RIGHT(lane_part[block]) && SINGLES_RIGHT(lane_part[block]))
)
{
	(void) block;
}
/* The block that a round began in, and what is true when it's over, also if it was repeated */
#ifdef SEES_STEPS
#define LANE_WAS(before, x, wide) (LANE_LEFT_AT(x, X_BLOCK(before, wide), X_ONES(before, wide), wide) && \
	(X_KIND(x, wide) == 0 ? X_BLOCK(x, wide) == X_BLOCK(before, wide) || X_BLOCK(x, wide) == X_BLOCK(before, wide) + 1 : LANE_WENT(before, x, wide) && X_LEFT(x, wide) >= 64))
#else
#define LANE_WAS(...) NEEDS_OPEN_STEPS
#endif
/* A round is repeated from its start on. */
#define SAYS_AGAIN(i) if ((i) == said_lane) says_again()
#define LANE_LOST(i) (lanes.lost >> (i) & 1)
#define SAYS_REPEATED(i, block, ones, x) if (LANE_LOST(i)) { \
	if ((i) == said_lane) \
		says_mask((int) INDEX_OF(X_LOW(x, wide)), wide); \
} else SAYS_NEXT_ROUND(i, block, ones, x)
/* The lane that is followed after its round was repeated, or if that isn't necessary. It can also be lost. */
#define LANE_REPEATED(before, x, wide) (LANE_LOST(IS_FOLLOWED) ? X_BLOCK(x, wide) == X_BLOCK(before, wide) : LANE_WAS(before, x, wide))

/* ---- What the loops over rounds only pass on ---- */

/* The round that the lane begins next, and the coefficients that are left after its look-ups */
static int said_round, said_left;
static void
says_round(int round)
PROMISE(writes(said_round) gives(said_round == round))
{
	said_round = round;
}
static void
says_left(int left)
PROMISE(writes(said_left) gives(said_left == left))
{
	said_left = left;
}
#ifdef CLOSED_TABLES
static _Bool tables_say, codes_say, begins_say, ends_say, repeated_say, items_say, lost_say, looked_items_say;
#endif
#define TABLES_KNOWN(wide) CLOSED(tables_say, PARTS_RIGHT(wide) && MASK_RIGHT(any_mask, wide))
#define CODES_KNOWN(wide) CLOSED(codes_say, ALL_CODES_RIGHT && MASK_RIGHT(any_mask, wide))
/* If the lane has come to THE_NUMBER in this turn, that has the place where its block begins, and it's known how the block has ended. */
#define ITEM_FROM(from, wide) (ITEM_PLACE(THE_NUMBER, wide) == (from))
#define ITEM_DONE ITEM_RECORDED(said_item)
/* In a turn, a lane never goes back to blocks in front of the one where it began. */
#define NOT_BACK(x, wide) (X_BLOCK(x, wide) >= X_BLOCK(lane_was[IS_FOLLOWED], wide))
#define ITEMS_AT(to, x, wide) (NOT_BACK(x, wide) && (ANY_NUMBER - (to) > (uint32_t) X_BLOCK(x, wide) || (ITEM_FROM(said_item.from, wide) && \
	(ANY_NUMBER - (to) == (uint32_t) X_BLOCK(x, wide) ? (uint32_t) said_from + 8 == said_item.from : ITEM_DONE))))
/* The same about a lane that is lost in the block where x is */
#define ITEMS_LOST(x, wide) (NOT_BACK(x, wide) && (ANY_NUMBER - lane_to[IS_FOLLOWED] >= (uint32_t) X_BLOCK(x, wide) || (ITEM_FROM(said_item.from, wide) && ITEM_DONE)))
#define ITEMS(x, wide) ITEMS_AT(lane_to[IS_FOLLOWED], x, wide)
/* The lane begins round said_round, */
#define ROUND_BEGINS(wide) (CLOSED(begins_say, LANE_GOES(lane_x[IS_FOLLOWED], said_round, wide)) && CLOSED(items_say, ITEMS(lane_x[IS_FOLLOWED], wide)))
/* or it has done its look-ups, but it isn't clear that they were right, */
#define ROUND_LOOKED(wide) (CLOSED(ends_say, LANE_WENT(lane_before[IS_FOLLOWED], lane_x[IS_FOLLOWED], wide) && X_LEFT(lane_x[IS_FOLLOWED], wide) == said_left && \
	GOES_AT(said_old, lane_before[IS_FOLLOWED], said_round, wide)) && CLOSED(looked_items_say, ITEMS(lane_before[IS_FOLLOWED], wide)))
/* and now it is. */
#define ROUND_REPEATED(wide) (CLOSED(repeated_say, said_round >= 0 && said_round <= ROUNDS && LANE_REPEATED(lane_before[IS_FOLLOWED], lane_x[IS_FOLLOWED], wide) && X_BLOCK(lane_before[IS_FOLLOWED], wide) <= MCU_BLOCKS + said_round) && CLOSED(looked_items_say, ITEMS(lane_before[IS_FOLLOWED], wide)))

/* ---- From one turn to the next ---- */

/* The program looks at the part of the lists of this lane, and follows the lane as long as that has a piece. What it knows about
 * THE_NUMBER stays when the lane has passed that. */
anything(any_own);
static SaidItem said_passed;
/* The lane was lost in the last turn. */
static int said_lost;
/* Where a lane goes on after a turn, and whether a block has ended since then */
static uint64_t said_cont;
static int said_new;
#ifdef CLOSED_TABLES
static _Bool cont_say;
#endif
#define OWN_LANE (any_own & (LANES - 1))
#define IS_OWN(i) (said_sure && (i) == OWN_LANE)
#define OWN_K lane_piece[OWN_LANE]
#define OWN_NOW OWN_PIECE(OWN_LANE)
/* It has read the block of THE_NUMBER to its end, and the number has the place where the block begins. */
#define PASSED_DONE (ITEM_FROM(said_passed.from, LANES_WIDE) && ITEM_RECORDED(said_passed))
/* Any piece of this lane, and whether THE_NUMBER belongs to it */
anything(any_piece);
#define ANY_PIECE lanes.piece[any_piece & (MOST_PIECES - 1)]
#define OWN_ANY (any_piece >= 0 && any_piece < lanes.pieces && ANY_PIECE.list >= LIST_FROM(OWN_LANE) && ANY_PIECE.list < LIST_FROM(OWN_LANE + 1))
#define ANY_HAS (OWN_ANY && IN_PART(OWN_LANE) && ANY_NUMBER - ANY_PIECE.list < ANY_PIECE.n)
/* That's true for all blocks of each piece, */
#define ANY_DONE (!ANY_HAS || PASSED_DONE)
#define CUR_DONE (ANY_NUMBER - OWN_NOW.list >= OWN_NOW.n || PASSED_DONE)
#define EARLIER_DONE (!ANY_HAS || any_piece == OWN_K || PASSED_DONE)
/* or for those of its last piece in front of this place. */
#define DONE_UP_TO(to) (ANY_NUMBER < OWN_NOW.list || ANY_NUMBER >= (to) || PASSED_DONE)
/* The lists of the others end in front of that of piece k. */
#define APART_FROM(k) (!OWN_ANY || any_piece == (k) || (ANY_PIECE.n <= MOST_NUMBERS && ANY_PIECE.list + ANY_PIECE.n <= lanes.piece[(k) & (MOST_PIECES - 1)].list))
#define OWN_PASSED (EARLIER_DONE && APART_FROM(OWN_K) && DONE_UP_TO(lane_to[OWN_LANE]) && OWN_NOW.n <= lane_to[OWN_LANE] + (uint32_t) X_BLOCK(lane_was[OWN_LANE], LANES_WIDE) - OWN_NOW.list)
/* A round is over, also if that has lost the lane. */
#define LOST_SAYS CLOSED(lost_say, ITEMS_LOST(lane_x[IS_FOLLOWED], LANES_WIDE))
#define ROUND_ENDED (LANE_LOST(IS_FOLLOWED) ? LOST_SAYS : ROUND_BEGINS(LANES_WIDE))
/* The same between two turns. OWN_NEXT: the lanes without a bit in `events` can begin the next one. */
#define OWN_STATE(over) (!said_sure || (LANE_ACTIVE(OWN_LANE) ? said_lane == OWN_LANE && OWN_PASSED && (over) : !LANE_FOLLOWED && ANY_DONE))
#define OWN_ROUNDS OWN_STATE(ROUND_ENDED)
#define OWN_TURN OWN_STATE(said_lost ? LOST_SAYS : ROUND_BEGINS(LANES_WIDE))
#define OWN_NEXT(events) (!said_sure || !LANE_ACTIVE(OWN_LANE) || ((events) >> OWN_LANE & 1 ? said_lost == (int) LANE_LOST(OWN_LANE) : said_round == 0 && !said_lost))
#define OWN_ORDER (!LANE_FOLLOWED || (said_sure && said_lane == OWN_LANE))
#define OWN_CODES (!said_sure || CODES_KNOWN(LANES_WIDE))
#define OWN_LANE_TABLES (!said_sure || TABLES_KNOWN(LANES_WIDE))
/* While lane i gets another place, and then */
/* The observed lane can still be active while another one starts.
 * In that case its previous and current numbers must be in its own
 * list. Before its first turn it has no room requirement. */
#define OWN_APART(i) (!said_sure || (i) == OWN_LANE || !LANE_ACTIVE(OWN_LANE) || LANE_OWNS(OWN_LANE))
#define OWN_BEFORE(i) (!said_sure || ((i) == OWN_LANE ? ANY_DONE && CUR_DONE && APART_FROM(OWN_K) : OWN_TURN))
#define OWN_AFTER(i) (OWN_TURN && (!IS_OWN(i) || (ANY_DONE && (!LANE_ACTIVE(i) || (CUR_DONE && said_round == 0 && !said_lost)))))
#define SAID_EVENT said.status, said.at, said.window, said.k, said_from, said_round, said_lost, said_lane, said_cont, said_new, whole(&said_item), whole(&said_passed) ALSO(cont_say)
#define SAID_TURN SAID_LOOKS, SAID_LOOKED, SAID_EVENT

/* The numbers of the lane are lower by those of whole MCUs that it has passed. x, to: before that
 * Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_next_turn(uint64_t x, uint32_t to, int wide)
PROMISE(
	needs(ONE_WIDTH && wide == LANES_WIDE && LANE_LISTS && LANE_FOLLOWED && said_lane == OWN_LANE && to <= lane_to[IS_FOLLOWED] && lane_to[IS_FOLLOWED] - to <= (uint32_t) X_BLOCK(x, wide))
	needs(lane_x[IS_FOLLOWED] == x - HALF_AT((lane_to[IS_FOLLOWED] - to) << AT_BLOCK, wide) && lane_was[IS_FOLLOWED] == lane_x[IS_FOLLOWED] && LANE_GOES(x, said_round, wide) && ITEMS_AT(to, x, wide))
	needs(lane_part[X_BLOCK(x, wide)] == X_BLOCK(x, wide) - (int) (lane_to[IS_FOLLOWED] - to) && lane_part[X_BLOCK(x, wide)] < MCU_BLOCKS)
	needs(lane_part[lane_part[X_BLOCK(x, wide)] & 63] == lane_part[X_BLOCK(x, wide)])
	needs(EARLIER_DONE && APART_FROM(OWN_K) && DONE_UP_TO(to) && OWN_NOW.list <= to && OWN_NOW.n <= to + (uint32_t) X_BLOCK(x, wide) - OWN_NOW.list)
	writes(said_round, said_lost, whole(&said_passed) ALSO(begins_say) ALSO(items_say) ALSO(lost_say))
	gives(said_round == 0 && !said_lost && ROUND_BEGINS(wide) && OWN_PASSED)
)
{
	KNOW_WIDTH();
	said_round = said_lost = 0;
	if (ANY_NUMBER >= to && ANY_NUMBER < lane_to[IS_FOLLOWED])
		said_passed = said_item;
}
static void
says_lane_lost(int lost)
PROMISE(writes(said_lost) gives(said_lost == lost))
{
	said_lost = lost;
}
#define SAYS_NEXT_TURN(i, x, to, event) \
	if (IS_OWN(i) && LANE_ACTIVE(i)) { \
		if (event) \
			says_lane_lost(LANE_LOST(i)); \
		else \
			says_next_turn(x, to, LANES_WIDE); \
	}

#define CONT_KNOWN CLOSED(cont_say, LANE_BEGINS(said_cont, X_BLOCK(said_cont, LANES_WIDE), X_ONES(said_cont, LANES_WIDE), LANES_WIDE))
#define ITEM_OPEN(at) (ANY_NUMBER != (at) || (ITEM_FROM(said_item.from, LANES_WIDE) && (uint32_t) said_from + 8 == said_item.from))
/* What the lane goes on with after a turn: x, or something else if it is lost. All blocks in front of that are done.
 * Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_taken(uint64_t x, int wide)
PROMISE(
	needs(ONE_WIDTH && wide == LANES_WIDE && LANE_LISTS && LANE_FOLLOWED && said_lane == OWN_LANE && LANE_ACTIVE(OWN_LANE) && OWN_PASSED && OWN_NOW.list <= lane_to[OWN_LANE])
	needs(said_lost ? LOST_SAYS : ROUND_BEGINS(LANES_WIDE))
	needs(lane_part[X_BLOCK(lane_x[IS_FOLLOWED], wide)] <= X_BLOCK(lane_x[IS_FOLLOWED], wide) && lane_part[lane_part[X_BLOCK(lane_x[IS_FOLLOWED], wide)] & 63] == lane_part[X_BLOCK(lane_x[IS_FOLLOWED], wide)])
	needs(x == lane_x[IS_FOLLOWED] - HALF_AT((uint32_t) (X_BLOCK(lane_x[IS_FOLLOWED], wide) - lane_part[X_BLOCK(lane_x[IS_FOLLOWED], wide)]) << AT_BLOCK, wide))
	writes(whole(&said_passed), said_cont, said_new ALSO(cont_say))
	gives(EARLIER_DONE && APART_FROM(OWN_K) && DONE_UP_TO(lane_to[OWN_LANE] + (uint32_t) X_BLOCK(lane_x[OWN_LANE], wide)))
	gives(X_BLOCK(lane_was[OWN_LANE], wide) <= X_BLOCK(lane_x[OWN_LANE], wide))
	gives(said_lost || (said_cont == x && !said_new && CONT_KNOWN && ITEM_OPEN(lane_to[OWN_LANE] + (uint32_t) X_BLOCK(lane_x[OWN_LANE], wide))))
)
{
	KNOW_WIDTH();
	said_cont = x;
	said_new = 0;
	if (ANY_NUMBER >= lane_to[OWN_LANE] && ANY_NUMBER - lane_to[OWN_LANE] < (uint32_t) X_BLOCK(lane_x[OWN_LANE], wide))
		said_passed = said_item;
}
#define SAYS_TAKEN(i, x) if (IS_OWN(i)) says_taken(x, LANES_WIDE)
#define CONTINUES(x) (said_cont == (x) && !said_new && CONT_KNOWN && ITEM_OPEN(NEXT_PLACE(OWN_LANE)))

#define AT_NEXT_PLACE (OWN_NOW.list <= lane_to[OWN_LANE] && lane_was[OWN_LANE] == lane_x[OWN_LANE] && lane_to[OWN_LANE] <= NEXT_PLACE(OWN_LANE) && NEXT_PLACE(OWN_LANE) - lane_to[OWN_LANE] == (uint32_t) X_BLOCK(lane_x[OWN_LANE], LANES_WIDE) && \
	X_BLOCK(lane_x[OWN_LANE], LANES_WIDE) <= MCU_BLOCKS)
/* A block begins where the lane goes on. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_began(int wide)
PROMISE(
	needs(ONE_WIDTH && wide == LANES_WIDE && LANE_LISTS && LANE_ACTIVE(OWN_LANE) && AT_NEXT_PLACE && ANY_DONE && CUR_DONE && APART_FROM(OWN_K))
	needs(FRESH_BLOCK(lane_x[OWN_LANE], wide))
	needs(ANY_NUMBER != NEXT_PLACE(OWN_LANE) || ITEM_PLACE(THE_NUMBER, wide) == ITEM_PLACE(lane_x[OWN_LANE], wide))
	writes(said.status, said.at, said.window, said.k, said_from, said_round, said_lost, said_lane, whole(&said_item) ALSO(begins_say) ALSO(items_say) ALSO(lost_say))
	gives(said_lane == OWN_LANE && said_round == 0 && !said_lost && ROUND_BEGINS(wide) && OWN_PASSED)
)
{
	KNOW_WIDTH();
	const uint64_t x = lane_x[OWN_LANE];
	said_lane = OWN_LANE;
	said_round = said_lost = 0;
	said_from = (int) ITEM_PLACE(x, wide) - 8;
	if (ANY_NUMBER == NEXT_PLACE(OWN_LANE))
		said_item = (SaidItem) { .from = ITEM_PLACE(x, wide) };
	else
		said_item = said_passed;
	said.k = 0;
	said.at = said_from;
	said.status = SQUARE_WRONG;
	if (X_PLACE(x, wide) == said_from + 8 && said_from >= LEAST_FROM && said_from <= LANE_TOP - 64) {
		said.status = SQUARE_RUNNING;
		said.window = LANE_WINDOW(said.at);
	}
}
#define SAYS_BEGAN(i) if (IS_OWN(i)) says_began(LANES_WIDE)
/* It goes on in a block. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_goes_on(int wide)
PROMISE(
	needs(ONE_WIDTH && wide == LANES_WIDE && LANE_LISTS && LANE_FOLLOWED && said_lane == OWN_LANE && LANE_ACTIVE(OWN_LANE) && AT_NEXT_PLACE && ANY_DONE && CUR_DONE && APART_FROM(OWN_K))
	needs(LANE_BEGINS(lane_x[OWN_LANE], X_BLOCK(lane_x[OWN_LANE], wide), X_ONES(lane_x[OWN_LANE], wide), wide) && ITEM_OPEN(NEXT_PLACE(OWN_LANE)))
	writes(said_round, said_lost, whole(&said_item) ALSO(begins_say) ALSO(items_say) ALSO(lost_say))
	gives(said_round == 0 && !said_lost && ROUND_BEGINS(wide) && OWN_PASSED)
)
{
	KNOW_WIDTH();
	said_round = said_lost = 0;
	if (ANY_NUMBER != NEXT_PLACE(OWN_LANE))
		said_item = said_passed;
}
#define SAYS_GOES_ON(i) \
	if (IS_OWN(i)) { \
		if (said_new) \
			says_began(LANES_WIDE); \
		else \
			says_goes_on(LANES_WIDE); \
	}

/* The turns are over. All blocks of all pieces are done. Proof: open-steps; separate */
static void
says_all_done(void)
PROMISE(
	needs(LANE_LISTS && LANES_OWN && OWN_TURN && said_sure)
	writes(whole(&said_passed))
	gives(ANY_DONE)
)
{
	if (LANE_ACTIVE(OWN_LANE) && ANY_NUMBER >= lane_to[OWN_LANE] && ANY_NUMBER - lane_to[OWN_LANE] < (uint32_t) X_BLOCK(lane_x[OWN_LANE], LANES_WIDE))
		said_passed = said_item;
}
#define SAYS_ALL_DONE() if (said_sure) says_all_done()
#define SAYS_RESTS(i) if (IS_OWN(i)) says_nobody()

/* ---- What the loops over the codes of a block only pass on ---- */

/* The number of the lane, the word behind it, how many look-ups of the round are over, the block and its part of the MCU */
static uint64_t said_x, said_word;
static int said_look, said_block, said_part;
#define SAID_PLACE said_x, said_block, said_part, whole(&said_singles)
/* A lane that reads one code after the other */
static Singles said_singles;
#define BLOCK_KNOWN (said_block >= 0 && said_block < 63 && said_part == (lane_part[said_block] & 15))
#ifdef CLOSED_TABLES
static _Bool steps_say, part_say, place_say, look_say, singles_say, fits_say;
#endif
/* The tables for this part are right. */
#define ENTRIES_KNOWN(wide) CLOSED(steps_say, PART_RIGHT(said_part, wide))
#define PART_KNOWN(wide) CLOSED(part_say, CODES_RIGHT(said_part) && SINGLES_RIGHT(said_part) && MASK_RIGHT(any_mask, wide))
/* Between two codes, x is still in this block or at the start of the next one. */
#define PLACE_KNOWN(wide) CLOSED(place_say, LANE_OVER(said_x, said_block, wide) || LANE_ON(said_x, said_block, said_ones[said_part & 15], wide))
/* The same between two look-ups of a round */
#define LOOK_KNOWN(wide) CLOSED(look_say, LANE_ANY(said_x, said_word, said_block, said_look, said_ones[said_part & 15], wide) && SAID_STATUS && \
	KNOWN((said_look || SAID_RUNNING) && LANE_STATE(said_x, said_word, said_block, said_look, said_ones[said_part & 15], wide)))

static void
says_x(uint64_t x)
PROMISE(writes(said_x ALSO(place_say)) gives(said_x == x))
{
	said_x = x;
}
static void
says_looked(uint64_t x, uint64_t w, int look)
PROMISE(writes(said_x, said_word, said_look) gives(said_x == x && said_word == w && said_look == look))
{
	said_x = x;
	said_word = w;
	said_look = look;
}
static void
says_block(uint64_t x, int wide)
PROMISE(writes(SAID_PLACE) gives(said_x == x && said_block == X_BLOCK(x, wide) && said_part == (lane_part[said_block] & 15)))
{
	said_x = x;
	said_block = X_BLOCK(x, wide);
	said_part = lane_part[said_block] & 15;
}
/* A round begins at x. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_round_at(uint64_t x, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && object(lane_steps, STEPS_BYTES(wide)) && LANE_CODES && TABLES_KNOWN(wide))
	needs(X_BLOCK(x, wide) < 63 && LANE_BEGINS(x, X_BLOCK(x, wide), X_ONES(x, wide), wide))
	writes(SAID_PLACE, whole(&said_old))
	gives(said_x == x && said_block == X_BLOCK(x, wide) && BLOCK_KNOWN && SAID_IS_OLD && ENTRIES_KNOWN(wide) && PLACE_KNOWN(wide))
)
{
	KNOW_WIDTH();
	says_part(X_BLOCK(x, wide), wide);
	says_block(x, wide);
	says_keep();
}
/* and this is the word there. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_word_at(uint64_t x, uint64_t w, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && BLOCK_KNOWN && said_x == x && X_BLOCK(x, wide) == said_block && PLACE_KNOWN(wide))
	needs(X_PLACE(x, wide) < 8 || X_PLACE(x, wide) > PLACE_MASK || !((w << 8 ^ ~LANE_WINDOW(X_PLACE(x, wide) - 8)) >> 8))
	writes(said_word, said_look ALSO(look_say))
	gives(said_word == w && !said_look && LOOK_KNOWN(wide))
)
{
	KNOW_WIDTH();
	(void) x;
	said_word = w;
	said_look = 0;
}
/* The codes of a block are read one after the other from x on. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_codes_at(uint64_t x, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && LANE_CODES && CODES_KNOWN(wide))
	needs(X_BLOCK(x, wide) < 63 && LANE_BEGINS(x, X_BLOCK(x, wide), X_ONES(x, wide), wide))
	writes(said_here, SAID_PLACE)
	gives(said_here && said_x == x && said_block == X_BLOCK(x, wide) && BLOCK_KNOWN && PART_KNOWN(wide) && PLACE_KNOWN(wide))
)
{
	KNOW_WIDTH();
	says_here(1);
	says_part_codes(X_BLOCK(x, wide));
	says_block(x, wide);
}
/* The program knows these numbers. */
#define SINGLES_ARE(s) (said_singles.bits == (s).bits && said_singles.bit == (s).bit && said_singles.left == (s).left && said_singles.loaded == (s).loaded)
/* This lane is where the program is. */
#define SINGLES_AHEAD(wide) CLOSED(singles_say, SAID_STATUS && KNOWN(X_PLACE(said_x, wide) >= 0 && X_PLACE(said_x, wide) <= PLACE_MASK && said_singles.left <= 64 && said_singles.bit <= LANE_TOP && said.k == 64 - (int) said_singles.left && said.k >= 1 && LANE_INSIDE && LANE_FAR && \
	said.status == (said_singles.left ? SQUARE_RUNNING : SQUARE_COMPLETE) && said.at == LANE_TOP - 64 - (int) said_singles.bit && \
	said_singles.bit - said_singles.loaded <= 57 && HAS_NEXT_BITS(said_singles.bits, 57 - (int) (said_singles.bit - said_singles.loaded))))
/* What is true about its number in front of them, whatever the bits are */
#ifdef SEES_STEPS
#define SINGLES_FIT(x, wide) (X_KIND(x, wide) == 1 && X_LEFT(x, wide) >= 64 && X_BLOCK(x, wide) == said_block && X_ROOM(x, wide) >= 255 && X_PLAIN(x, wide))
#else
#define SINGLES_FIT(...) NEEDS_OPEN_STEPS
#endif
#define FIT_KNOWN(wide) CLOSED(fits_say, SINGLES_FIT(said_x, wide))
#define X_BIT(x, wide) ((uint32_t) FIRST_PLACE - (uint32_t) ((wide) ? (x) >> WIDE_PLACE : (x) >> AT_PLACE & PLACE_MASK))
/* The number behind them */
#define SINGLES_END(x, start, wide) ((x) - (((uint64_t) (uint32_t) (said_singles.bit - (start)) << ((wide) ? WIDE_PLACE : AT_PLACE)) + \
	HALF_AT(((uint32_t) X_LEFT(x, wide) - 63 - said_singles.left) << AT_LEFT, wide)) + (said_singles.left ? 0 : HALF_AT(NEXT_BLOCK, wide) - HALF_AT(KIND, wide)))
static void
says_singles(uint64_t bits, uint32_t bit, uint32_t left, uint32_t loaded)
PROMISE(writes(whole(&said_singles)) gives(said_singles.bits == bits && said_singles.bit == bit && said_singles.left == left && said_singles.loaded == loaded))
{
	said_singles = (Singles) { bits, bit, left, loaded };
}
/* The lane begins to read single codes. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_singles_at(uint64_t x, uint32_t start, uint64_t bits, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && BLOCK_KNOWN && said_x == x && X_KIND(x, wide) == 1 && X_LEFT(x, wide) >= 64 && start == X_BIT(x, wide) && PLACE_KNOWN(wide))
	needs(start > LANE_TOP - 64 || !((bits ^ LANE_WINDOW(LANE_TOP - 64 - (int) start)) >> 7))
	writes(whole(&said_singles) ALSO(singles_say))
	gives(said_singles.bits == bits && said_singles.bit == start && said_singles.left == (uint32_t) X_LEFT(x, wide) - 63 && said_singles.loaded == start)
	gives(SINGLES_AHEAD(wide) && FIT_KNOWN(wide) && X_BLOCK(x, wide) == said_block)
)
{
	KNOW_WIDTH();
	says_singles(bits, start, X_LEFT(x, wide) - 63, start);
}
/* It goes on as before. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_singles_end(uint64_t x, uint32_t start, uint64_t after, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && BLOCK_KNOWN && said_x == x && start == X_BIT(x, wide) && FIT_KNOWN(wide) && SINGLES_AHEAD(wide))
	needs(said_singles.left <= (uint32_t) X_LEFT(x, wide) - 63 && after == SINGLES_END(x, start, wide))
	writes(said_x ALSO(place_say) ALSO(fits_say) ALSO(singles_say))
	gives(said_x == after && PLACE_KNOWN(wide))
)
{
	KNOW_WIDTH();
	(void) x;
	(void) start;
	said_x = after;
}
#define SAYS_CODES_AT(i, x, wide) if ((i) == said_lane) says_codes_at(x, wide); else says_here(0)
#define SAYS_CONTINUES(i, x) if (IS_OWN(i)) says_codes_at(x, LANES_WIDE); else says_here(0)
/* This block has ended where x is. to: where the number of block 0 is. Proof: open-steps; z3; separate; cases WIDE_TABLE */
static void
says_over(uint32_t to, uint64_t x, int block, int wide)
PROMISE(
	needs(ONE_WIDTH && wide == LANES_WIDE && LANE_LISTS && block >= 0 && block < 63 && LANE_OVER(x, block, wide))
	needs(to + (uint32_t) block == NEXT_PLACE(OWN_LANE) && ITEM_OPEN(to + (uint32_t) block) && ANY_DONE && CUR_DONE && APART_FROM(OWN_K))
	writes(whole(&said_item), whole(&said_passed), said_new)
	gives(said_new == 1 && ANY_DONE && CUR_DONE && (ANY_NUMBER != to + (uint32_t) block || PASSED_DONE))
)
{
	KNOW_WIDTH();
	const int mine = ANY_NUMBER == to + (uint32_t) block;
	says_item(to, x, block, 0, wide);
	if (mine)
		said_passed = said_item;
	said_new = 1;
}
#define SAYS_OVER(i, to, x, block) if (IS_OWN(i)) says_over(to, x, block, LANES_WIDE)
#define SAYS_IF(condition, ...) if (condition) { __VA_ARGS__; }

/* For the lanes in front of i in a loop over all of them, and for the others */
#define FOLLOWED(i, done, open) (!LANE_FOLLOWED || ((i) > said_lane ? (done) : (open)))
#define SAYS_LEFT(i, x) if ((i) == said_lane) says_left(X_LEFT(x, wide))
#define SAYS_ROUND(i, round) if ((i) == said_lane) says_round(round)

/* ---- Functions that don't tell yet what they do with the lane that the program follows ---- */

static void
says_nobody(void)
PROMISE(writes(said_lane ALSO(begins_say) ALSO(items_say) ALSO(lost_say)) gives(!LANE_FOLLOWED))
{
	said_lane = -1;
}
#define SAYS_NOBODY() says_nobody()
#define SAYS_NOT_HERE() says_here(0)
/* What the loops over rounds write, besides what is only written if there is such a lane */
#define SAID_ROUNDS said_round, said_left, said_here, SAID_PLACE, said_word, said_look, whole(&said_old) \
	ALSO(begins_say) ALSO(items_say) ALSO(lost_say) ALSO(ends_say) ALSO(looked_items_say) ALSO(repeated_say)

/* ---- The tables of a scan ---- */

/* Parts of an MCU with the same codes share a slot, which has their tables. The program knows which codes each slot is
 * for, and whether its tables have been built. */
anything(any_slot);
anything(any_part);
static struct { int dc, ac; } said_slot[2];
static int said_built[2], said_singled[2];
#define SAID_TABLES said_sure, whole(said_slot), whole(said_built), whole(said_singled), whole(said_ones) ALSO(tables_say) ALSO(codes_say) ALSO(slots_say) ALSO(singled_say) ALSO(ready_say) ALSO(valid_say)
#define SLOT_DC(k) (&lane_codes[said_slot[(k) & 1].dc & (MOST_CODES - 1)])
#define SLOT_AC(k) (&lane_codes[said_slot[(k) & 1].ac & (MOST_CODES - 1)])
#define SLOT_STEPS(k, kind, wide) (lane_steps + ((((k) & 1) * 4 + (kind)) * TABLE << 2 * (wide)))
#define SLOT_RIGHT(k, wide) (STARTS_RIGHT(any, SLOT_STEPS(k, 0, wide), SLOT_DC(k), SLOT_AC(k), wide) && OTHERS_RIGHT(any, SLOT_STEPS(k, 1, wide), SLOT_AC(k), wide) && \
	RESTS_RIGHT(any, SLOT_STEPS(k, 2, wide), SLOT_AC(k), wide) && LATERS_RIGHT(any, SLOT_STEPS(k, 3, wide), SLOT_AC(k), wide))
/* The codes of both slots are valid, and all tables that have been built are right. */
#ifdef CLOSED_TABLES
static _Bool slots_say, singled_say, valid_say, ready_say;
#endif
/* The three assignments that select a new set of tables invalidate every
 * dependent flag. In a closed proof each becomes an independent unknown.
 * says_lane_slots and lanes_tables must establish them again. */
#ifdef CLOSED_TABLES
#define FORGET_WIDTH() __CPROVER_havoc_object(&tables_say); __CPROVER_havoc_object(&codes_say); __CPROVER_havoc_object(&slots_say)
#define FORGET_STEPS() __CPROVER_havoc_object(&tables_say); __CPROVER_havoc_object(&slots_say)
#define FORGET_CODES() FORGET_WIDTH(); __CPROVER_havoc_object(&singled_say); __CPROVER_havoc_object(&valid_say)
#else
#define FORGET_WIDTH()
#define FORGET_STEPS()
#define FORGET_CODES()
#endif
#define SLOT_CODES CLOSED(valid_say, whichever(any_slot, 2, CODES_READY(SLOT_DC(any_slot)) && CODES_READY(SLOT_AC(any_slot))))
#define SLOTS_STEPPED(wide) CLOSED(slots_say, whichever(any_slot, 2, !said_built[any_slot & 1] || SLOT_RIGHT(any_slot, wide)))
#define SLOTS_SINGLED CLOSED(singled_say, whichever(any_slot, 2, !said_singled[any_slot & 1] || SINGLE_RIGHT(lane_single[any_slot & 1], SLOT_AC(any_slot))))
#define SLOTS_BUILT(wide) (SLOTS_STEPPED(wide) && SLOTS_SINGLED)
/* Each part of the scan has the codes of its slot. */
#define PART_SHARES(s, k) ((k) >= (s)->parts || ((s)->part[k].slot < 2 && said_slot[(s)->part[k].slot & 1].dc == (s)->part[k].dc && said_slot[(s)->part[k].slot & 1].ac == (s)->part[k].ac))
#define PARTS_SHARE(s) (PART_SHARES(s, 0) && PART_SHARES(s, 1) && PART_SHARES(s, 2) && PART_SHARES(s, 3) && PART_SHARES(s, 4) && \
	PART_SHARES(s, 5) && PART_SHARES(s, 6) && PART_SHARES(s, 7) && PART_SHARES(s, 8) && PART_SHARES(s, 9))
/* The tables of the first n parts have been built. */
#define PART_THERE(s, k, n) ((k) >= (n) || (said_built[(s)->part[k].slot & 1] && said_singled[(s)->part[k].slot & 1]))
#define PARTS_THERE(s, n) (PART_THERE(s, 0, n) && PART_THERE(s, 1, n) && PART_THERE(s, 2, n) && PART_THERE(s, 3, n) && PART_THERE(s, 4, n) && \
	PART_THERE(s, 5, n) && PART_THERE(s, 6, n) && PART_THERE(s, 7, n) && PART_THERE(s, 8, n) && PART_THERE(s, 9, n))
/* The lanes know the codes and the slot of this part, and its tables have been built. */
#define PART_LISTED(p) (lanes.tables[(p) & 15] < 2 && said_built[lanes.tables[(p) & 15] & 1] && said_singled[lanes.tables[(p) & 15] & 1] && lanes.dc[(p) & 15] == said_slot[lanes.tables[(p) & 15] & 1].dc && \
	lanes.ac[(p) & 15] == said_slot[lanes.tables[(p) & 15] & 1].ac && lanes.dc[(p) & 15] < AC && lanes.ac[(p) & 15] >= AC && lanes.ac[(p) & 15] < MOST_CODES && said_ones[(p) & 15] == ONES_OF(PART_AC(p)))
#define PARTS_LISTED(n) whichever(any_part, n, PART_LISTED(any_part))
/* The blocks of an MCU follow each other, see lanes_ready(). */
#define BLOCKS_LISTED whichever(any_in_list, 64, lane_part[any_in_list] == any_in_list % lanes.parts)
#define BLOCKS_READY(wide) CLOSED(ready_say, BLOCKS_LISTED && MASK_RIGHT(any_mask, wide))

/* Nothing is promised about the tables of this scan yet. */
static void
says_unsure(void)
PROMISE(writes(said_sure) gives(!said_sure))
{
	said_sure = 0;
}
#define SAYS_UNSURE() says_unsure()
/* Some proofs are easier for one slot at a time. */
#ifdef SLOT_NUMBER
#define ONE_SLOT(slot) ((slot) == SLOT_NUMBER)
#define KNOW_SLOT(slot) ((slot) = SLOT_NUMBER)
#else
#define ONE_SLOT(slot) 1
#define KNOW_SLOT(slot) ((void) 0)
#endif
/* These are the tables of a slot now. */
static void
says_built(int slot)
PROMISE(needs(slot >= 0 && slot < 2) writes(said_built[slot] ALSO(slots_say)) gives(said_built[slot] == 1))
{
	said_built[slot] = 1;
}
static void
says_singled(int slot)
PROMISE(needs(slot >= 0 && slot < 2) writes(said_singled[slot] ALSO(singled_say)) gives(said_singled[slot] == 1))
{
	said_singled[slot] = 1;
}
#define SAYS_BUILT(slot) says_built(slot)
#define SAYS_SINGLED(slot) says_singled(slot)
/* Before the tables of a scan are built, no slot has any. Proof: any-tables; z3; separate; cases WIDE_TABLE */
static void
says_unbuilt(int wide)
PROMISE(
	needs(LANE_CODES && ONE_WIDTH && (wide == 0 || wide == 1) && object(lane_steps, STEPS_BYTES(wide)))
	writes(whole(said_built), whole(said_singled) ALSO(slots_say) ALSO(singled_say))
	gives(!said_built[0] && !said_built[1] && !said_singled[0] && !said_singled[1] && SLOTS_BUILT(wide))
)
{
	KNOW_WIDTH();
	(void) wide;
	said_built[0] = said_built[1] = said_singled[0] = said_singled[1] = 0;
}
/* How many ones the long codes of a part start with. Proof: any-tables */
static void
says_ones(int part)
PROMISE(
	needs(LANE_CODES && part >= 0 && part < 16)
	writes(said_ones[part])
	gives(said_ones[part] == ONES_OF(PART_AC(part)))
)
{
	said_ones[part] = ONES_OF(PART_AC(part));
}
/* So the tables for each block are right. Proof: any-tables; choose; z3; separate; cases WIDE_TABLE */
static void
says_tables(int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && object(lane_steps, STEPS_BYTES(wide)) && LANE_CODES && lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS)
	needs(SLOT_CODES && SLOTS_BUILT(wide) && PARTS_LISTED(lanes.parts) && BLOCKS_READY(wide))
	needs(choose(any_part, lane_part[any_in_list & 63]) && choose(any_slot, lanes.tables[lane_part[any_in_list & 63] & 15]))
	writes()
	gives(TABLES_KNOWN(wide) && CODES_KNOWN(wide))
)
{
	(void) wide;
}
#define SAYS_UNBUILT(wide) says_unbuilt(wide)
#define SAYS_ONES(part) says_ones(part)
#define SAYS_TABLES(wide) if (said_sure) says_tables(wide)

/* What the entries of the lanes' tables say, for the proofs of ../../jpeg-steps.h.
 *
 * An entry is made of the codes that begin in its bits, one after the other. any_code and any_symbol
 * in jpeg-codes.h are the codes that the lowest r bits of any_window begin with, for each r. Here,
 * any_step and any_shown are the step and the values for this code and those behind it.
 * wide: whether the table has values */
#pragma once
#include "jpeg-codes.h"

FITS(WINDOW, SKIP_BITS);
FITS(SKIP_BITS, WINDOW);

/* ---- The numbers in an entry ---- */

/* new_step(), both_steps() and passed_by() */
#define LOW_STEP(passed, more) (((uint32_t) (passed) << AT_LEFT) - (uint32_t) (more))
#define NEW_STEP(shift, bits, passed, more, wide) ((wide) ? \
	(uint64_t) (bits) << WIDE_PLACE | (uint64_t) (shift) << WIDE_ROOM | (uint32_t) ((int32_t) LOW_STEP(passed, more) >> AT_LEFT) : \
	(uint64_t) (uint32_t) (((uint32_t) (bits) << AT_PLACE) + LOW_STEP(passed, more) + (uint32_t) (shift)))
#define BOTH_STEPS(a, b) ((uint64_t) (uint32_t) (((a) >> 32) + ((b) >> 32)) << 32 | (uint32_t) ((a) + (b)))
#define PASSED_BY(step, wide) ((int) ((step) >> ((wide) ? 0 : AT_LEFT) & 127))
/* The bytes of so many coefficients, which don't fit in behind others */
#define NO_ROOM(passed) ((passed) < SHOWN ? ((uint64_t) 1 << 8 * ((passed) < SHOWN ? (passed) : 0)) - 1 : ~(uint64_t) 0)
/* A value belongs to the last coefficient that its code passes. */
#define SHOWN_AT(run) (8 * (SHOWN - 1 - ((run) < SHOWN ? (run) : SHOWN - 1)))
#define SHOWN_BEHIND(shown, passed) ((passed) < SHOWN ? (shown) >> 8 * ((passed) < SHOWN ? (passed) : 0) : 0)

/* ---- One code ---- */

/* The value isn't in the window, or has no place in the entry. */
#define TOO_FAR(symbol, n, r, wide) (SIZE_OF(symbol) > (r) - (n) || ((wide) && SIZE_OF(symbol) && (SIZE_OF(symbol) > 7 || RUN_OF(symbol) >= SHOWN)))
/* The entry has only this code, for one of these reasons. */
#define ALONE(symbol, n, r, wide) (ENDS(symbol) || TOO_FAR(symbol, n, r, wide))
/* What follows doesn't fit into the same entry. */
#define NOT_BOTH(passed, more, shown, wide) (PASSED_BY(more, wide) + (passed) > MOST_PASSED || ((wide) && ((shown) & NO_ROOM(passed))))
/* The bits that are left behind a code */
#define BEHIND(symbol, n, r, wide) (ALONE(symbol, n, r, wide) ? 0 : (r) - (n) - SIZE_OF(symbol))

/* A code with n bits and its value */
#define CODE_STEP(symbol, n, wide) NEW_STEP((n) + SIZE_OF(symbol), (n) + SIZE_OF(symbol), RUN_OF(symbol) + 1, 0, wide)
#define ALONE_STEP(symbol, n, r, wide) ( \
	ENDS(symbol) ? NEW_STEP(63 - WINDOW + (r), n, 0, NEXT_BLOCK - KIND, wide) : \
	(wide) ? ((r) == WINDOW ? NEW_STEP(63, (n) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -PLAIN, wide) : 0) : \
	(n) + SIZE_OF(symbol) <= MOST_SHIFT - WINDOW + (r) ? CODE_STEP(symbol, n, wide) : \
	(r) == WINDOW ? NEW_STEP(63, (n) + SIZE_OF(symbol) - LATER, RUN_OF(symbol) + 1, 2 * KIND, wide) : 0)
/* What belongs to a value that isn't there: its size */
#define ALONE_SHOWN(symbol, r) (ENDS(symbol) || (r) < WINDOW ? 0 : (uint64_t) SIZE_OF(symbol) << (RUN_OF(symbol) < SHOWN ? SHOWN_AT(RUN_OF(symbol)) : 0))
/* The value of a code with n bits at the start of the lowest r bits of a window */
#define VALUE_BITS(window, symbol, n, r) (REST(window, r) >> ((r) - (n) - SIZE_OF(symbol)) & ((1 << SIZE_OF(symbol)) - 1))
#define CODE_SHOWN(window, symbol, n, r) (SIZE_OF(symbol) ? \
	(uint64_t) (uint8_t) EXTENDED(VALUE_BITS(window, symbol, n, r), SIZE_OF(symbol)) << SHOWN_AT(RUN_OF(symbol)) : 0)

/* ---- All codes ---- */

/* This code, and those behind it with their step and values */
#define STEP_SAYS(symbol, n, r, more, shown, wide) (ALONE(symbol, n, r, wide) ? ALONE_STEP(symbol, n, r, wide) : \
	NOT_BOTH(RUN_OF(symbol) + 1, more, shown, wide) ? CODE_STEP(symbol, n, wide) : BOTH_STEPS(CODE_STEP(symbol, n, wide), more))
#define SHOWN_SAYS(window, symbol, n, r, more, shown, wide) (ALONE(symbol, n, r, wide) ? ALONE_SHOWN(symbol, r) : \
	NOT_BOTH(RUN_OF(symbol) + 1, more, shown, wide) ? CODE_SHOWN(window, symbol, n, r) : CODE_SHOWN(window, symbol, n, r) + SHOWN_BEHIND(shown, RUN_OF(symbol) + 1))
/* No code is that short. All longer ones begin with so many ones. */
#define ONES_OF(c) __builtin_clz(~((uint32_t) (c)->limit[WINDOW] << 16))
#define NO_STEP(c, r, wide) ((r) == WINDOW && ONES_OF(c) < WINDOW && ONES_OF(c) >= 16 - WINDOW ? NEW_STEP(63, ONES_OF(c), 0, KIND, wide) : 0)

/* The code at the start of the lowest r bits: there is none with so few bits, or it's this one. */
#define CODE_IS(r, c, window, code, symbol) ((code)[r] == 0 ? REST_NEXT(window, r) >= (int) (c)->limit[r] : \
	(code)[r] >= 1 && (code)[r] <= (r) && HAS_LENGTH(c, REST_NEXT(window, r), (code)[r]) && (symbol)[r] == SYMBOL_OF(c, REST_NEXT(window, r), (code)[r]))
#define ANY_BEHIND(r, wide) (any_code[r] ? BEHIND(any_symbol[r], any_code[r], r, wide) : 0)
/* This code with n bits is the first one in the lowest r bits, and the numbers for r bits are what it says. */
#define STEP_MEANS(r, symbol, n, wide) (any_step[r] == STEP_SAYS(symbol, n, r, any_step[BEHIND(symbol, n, r, wide)], any_shown[BEHIND(symbol, n, r, wide)], wide) && \
	any_shown[r] == ((wide) ? SHOWN_SAYS(any_window, symbol, n, r, any_step[BEHIND(symbol, n, r, wide)], any_shown[BEHIND(symbol, n, r, wide)], wide) : 0))
#define ANY_STEP_IS(r, c, wide) (CODE_IS(r, c, any_window, any_code, any_symbol) && \
	(any_code[r] ? STEP_MEANS(r, any_symbol[r], any_code[r], wide) : any_step[r] == NO_STEP(c, r, wide) && any_shown[r] == 0))

/* ---- The start of a block, and the rest of a code or value ---- */

/* A code for first coefficients with n bits and this size at the start of a window. Its change goes to the sum, and
 * the codes behind it can follow: `more` and `shown` are for the bits that are left. */
#define FIRST_CHANGE(change, wide) ((wide) ? (uint64_t) ((uint32_t) -(change) << WIDE_SUM) : 0)
#define UNKNOWN_STEP(wide) NEW_STEP(63, 0, 0, 0, wide)
#define FIRST_FAR(size, n) ((n) + (size) > WINDOW)
#define FIRST_LEFT(size, n) (FIRST_FAR(size, n) ? 0 : WINDOW - (n) - (size))
#define FIRST_STEP(window, size, n, wide) (FIRST_FAR(size, n) ? BOTH_STEPS(FIRST_CHANGE(LONG_CHANGE, wide), \
	(n) + (size) <= MOST_SHIFT ? NEW_STEP((n) + (size), (n) + (size), 1, KIND, wide) : NEW_STEP(63, (n) + (size) - LATER, 1, 3 * KIND, wide)) : \
	BOTH_STEPS(FIRST_CHANGE(EXTENDED(VALUE_BITS(window, size, n, WINDOW), size), wide), NEW_STEP((n) + (size), (n) + (size), 1, KIND, wide)))
#define FIRST_SAYS(window, size, n, more, shown, wide) ((size) > MOST_DC ? UNKNOWN_STEP(wide) : \
	FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? FIRST_STEP(window, size, n, wide) : BOTH_STEPS(FIRST_STEP(window, size, n, wide), more))
#define FIRST_SHOWN(size, n, more, shown, wide) ((size) > MOST_DC || FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? 0 : SHOWN_BEHIND(shown, 1))

/* The rest of a long code, which has so many bits */
#define REST_SAYS(symbol, bits, wide) ( \
	ENDS(symbol) ? NEW_STEP(63, bits, 0, NEXT_BLOCK - 2 * KIND, wide) : \
	(wide) && SIZE_OF(symbol) ? NEW_STEP(63, (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND - PLAIN, wide) : \
	(bits) + SIZE_OF(symbol) <= MOST_SHIFT ? NEW_STEP((bits) + SIZE_OF(symbol), (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND, wide) : \
	NEW_STEP(63, (bits) + SIZE_OF(symbol) - LATER, RUN_OF(symbol) + 1, KIND, wide))
#define REST_SHOWN(symbol) ((uint64_t) SIZE_OF(symbol) << (RUN_OF(symbol) < SHOWN ? SHOWN_AT(RUN_OF(symbol)) : 0))
/* 16 bits, if so many ones are in front of a window */
#define BEHIND_ONES(window, ones) ((((1 << (ones)) - 1) << (16 - (ones))) | ((window) >> ((ones) - (16 - WINDOW))))

/* The last bits of a value, with the codes behind them */
#define LATER_STEP(wide) NEW_STEP(LATER, LATER, 0, -2 * KIND, wide)

/* The place of an entry for the lowest r bits: tables have the bits inverted. */
#define PLACE_OF_REST(window, r) (REST(~(window), r))
/* In the tables for less bits, those for r bits start at entry 1 << r. */
#define ENTRY_BEHIND(r) ((1 << (r)) + PLACE_OF_REST(any_window, r))
#define IS_WINDOW(window) ((window) >= 0 && (window) < 1 << WINDOW)
#define STEP_IN(t, i, wide) ((wide) ? LONG_AT((t) + 4 * (size_t) (i) + 2) : (uint64_t) (t)[i])
#define SHOWN_IN(t, i) LONG_AT((t) + 4 * (size_t) (i))

/* ---- For the functions that fill a table ---- */

#ifdef CBMC
extern uint64_t any_step[WINDOW + 1], any_shown[WINDOW + 1];
/* The entry that a function tells about, counted from the first one that it gets. Its caller says which one. */
static int seen_entry;
static void
see_entry(int i)
PROMISE(writes(seen_entry) gives(seen_entry == i))
{
	seen_entry = i;
}
#define SEE_ENTRY(i) see_entry(i)
#define SAYS_LANE_CODE(...) says_lane_code(__VA_ARGS__)
#define SAYS_FIRST_CODE(...) says_first_code(__VA_ARGS__)
#define SAYS_STEP_KNOWN(...) says_step_known(__VA_ARGS__)
/* The code of a first coefficient at the start of any_window, and the long code whose rest any_window is. 0: there is none. */
extern int any_first_code, any_first_size, any_rest_code, any_rest_symbol;
#endif
#define SEEN(n) (seen_entry >= 0 && seen_entry < (n))
/* An entry has this step and these values. */
#define ENTRY_IS(t, i, step, shown, wide) (STEP_IN(t, i, wide) == ((wide) ? (step) : (uint32_t) (step)) && (!(wide) || SHOWN_IN(t, i) == (shown)))
/* What a Most says about an entry */
#define MOST_ABOVE(most, step, shown, wide) (PASSED_BY(step, wide) <= (most).passed && (!(wide) || (most).reach >= SHOWN || !((shown) << 8 * ((most).reach < SHOWN ? (most).reach : 0))))
#define MOST_HOLDS(most, step, shown, wide) ((most).passed <= MOST_PASSED && (most).reach <= SHOWN && MOST_ABOVE(most, step, shown, wide))
/* An entry behind a step which passes some coefficients */
#define COPY_IS(t, i, passed, values, first, more, shown, wide) (NOT_BOTH(passed, more, shown, wide) ? ENTRY_IS(t, i, first, values, wide) : \
	ENTRY_IS(t, i, BOTH_STEPS(first, more), (values) + SHOWN_BEHIND(shown, passed), wide))
/* The values of these coefficients are in no other place. */
#define VALUES_FIT(values, passed) ((passed) >= SHOWN || !((values) << 8 * ((passed) < SHOWN ? (passed) : 0)))
/* What is known about any_window for its lowest `left` bits: the codes, and that the entry and the Most for what follows
 * the first code are right. Entry 1 is for no bits. */
#define NOTHING_LEFT (any_step[0] == 0 && any_shown[0] == 0)
/* A narrow step has its shift below the coefficients. For r bits it's never more than this, so that a sum stays below 64. */
#define SHIFT_FITS(step, r, wide) ((wide) || (int) ((step) & 255) <= 63 - WINDOW + (r))
#define BEHIND_IS(t, most, b, wide) (SHIFT_FITS(any_step[b], b, wide) && ENTRY_IS(t, ENTRY_BEHIND(b), any_step[b], any_shown[b], wide) && MOST_HOLDS((most)[b], any_step[b], any_shown[b], wide))
#define STEPS_KNOWN(c, t, most, left, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && ANY_STEP_IS(left, c, wide) && \
	BEHIND_IS(t, most, ANY_BEHIND(left, wide), wide))

#ifdef CBMC
/* If any_window has one of the entries for code k, that is the code which its lowest bits begin with. at: how many entries
 * the codes in front of it have. Proof: z3 */
static void
says_lane_code(const Codes *c, int left, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && left >= 1 && left <= WINDOW && n >= 1 && n <= left && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - left)) + (i << (left - n))))
	writes()
	gives(!CODES_READY(c) || !IS_WINDOW(any_window) || !CODE_IS(left, c, any_window, any_code, any_symbol) ||
		REST(any_window, left) < at || REST(any_window, left) >= at + (1 << (left - n)) || (any_code[left] == n && any_symbol[left] == c->symbols[k]))
)
{
	(void) c;
	(void) left;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
#endif

/* ---- All tables ---- */

/* The codes in any_window for each number of its lowest bits */
#define ALL_KNOWN(c, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && EACH_REST(ANY_STEP_IS, c, wide))
/* For functions that only pass this on, it can be any property. */
#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_all_known(const Codes *c, int wide);
_Bool __CPROVER_uninterpreted_change_known(const Codes *c);
_Bool __CPROVER_uninterpreted_rests_known(const Codes *c);
#undef ALL_KNOWN
#define ALL_KNOWN __CPROVER_uninterpreted_all_known
_Bool __CPROVER_uninterpreted_any_step_is(int r, const Codes *c, int wide);
#undef ANY_STEP_IS
#define ANY_STEP_IS __CPROVER_uninterpreted_any_step_is
#define CHANGE_KNOWN __CPROVER_uninterpreted_change_known
#define RESTS_KNOWN __CPROVER_uninterpreted_rests_known
#endif
/* All tables for fewer bits than this are right. */
#define LESS_IS(r, t, most, left, wide) ((r) >= (left) || BEHIND_IS(t, most, r, wide))
#define EACH_LESS(F, ...) (F(0, __VA_ARGS__) && EACH_REST(F, __VA_ARGS__))

#ifdef CBMC
/* What is known for each number of bits is known for this one. Proof: z3; cases WIDE_TABLE BITS_LESS_ONE:12 */
static void
says_step_known(const Codes *c, int left, int wide)
PROMISE(
	needs(object(c, sizeof(*c)) && left >= 1 && left <= WINDOW && IN_CASE(left) && ((wide) == 0 || (wide) == 1) && ONE_WIDTH)
	writes()
	gives(!ALL_KNOWN(c, wide) || (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && ANY_STEP_IS(left, c, wide)))
	gives(!ALL_KNOWN(c, wide) || (ANY_BEHIND(left, wide) >= 0 && ANY_BEHIND(left, wide) < left))
)
{
	KNOW_WIDTH();
#ifdef BITS_LESS_ONE
	left = BITS_LESS_ONE + 1;
#endif
	(void) c;
	(void) left;
	(void) wide;
}
#endif

/* The start of a block */
#define FIRST_CODE_IS(c) (any_first_code == 0 ? REST_NEXT(any_window, WINDOW) >= (int) (c)->limit[WINDOW] : \
	any_first_code >= 1 && any_first_code <= WINDOW && HAS_LENGTH(c, REST_NEXT(any_window, WINDOW), any_first_code) && any_first_size == SYMBOL_OF(c, REST_NEXT(any_window, WINDOW), any_first_code))
#define ANY_FIRST_LEFT (any_first_code ? FIRST_LEFT(any_first_size, any_first_code) : 0)
#define TAILS_RIGHT(t, most, wide) (IS_WINDOW(any_window) && NOTHING_LEFT && EACH_LESS(LESS_IS, t, most, WINDOW, wide))
#define STARTS_KNOWN(c, t, most, wide) (CHANGE_KNOWN(c) && TAILS_RIGHT(t, most, wide))
#define START_STEP(wide) (any_first_code ? FIRST_SAYS(any_window, any_first_size, any_first_code, any_step[ANY_FIRST_LEFT], any_shown[ANY_FIRST_LEFT], wide) : UNKNOWN_STEP(wide))
#define START_SHOWN(wide) (any_first_code ? FIRST_SHOWN(any_first_size, any_first_code, any_step[ANY_FIRST_LEFT], any_shown[ANY_FIRST_LEFT], wide) : 0)
#define START_IS(t, place, wide) ENTRY_IS(t, place, START_STEP(wide), START_SHOWN(wide), wide)

/* What first_changes() has for the start of a block: how much the first coefficient changes, if that is in the window */
#define ANY_CHANGE (!any_first_code || any_first_size > MOST_DC || FIRST_FAR(any_first_size, any_first_code) ? LONG_CHANGE : \
	EXTENDED(VALUE_BITS(any_window, any_first_size, any_first_code, WINDOW), any_first_size))
#ifndef ANY_TABLES
#define CHANGE_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && FIRST_CODE_IS(c))
#endif
#define CHANGE_RIGHT(t, c) (!CHANGE_KNOWN(c) || (t)[PLACE_OF_REST(any_window, WINDOW)] == ANY_CHANGE)

/* The rest of a long code. Only then there is a step to this table, see NO_STEP(). */
#define LONG_CODES(c) (ONES_OF(c) < WINDOW && ONES_OF(c) >= 16 - WINDOW)
#define REST_CODE_IS(c) (any_rest_code == 0 ? BEHIND_ONES(any_window, ONES_OF(c)) < (int) (c)->limit[WINDOW] || HAS_NONE(c, BEHIND_ONES(any_window, ONES_OF(c))) : \
	any_rest_code > WINDOW && HAS_LENGTH(c, BEHIND_ONES(any_window, ONES_OF(c)), any_rest_code) && any_rest_symbol == SYMBOL_OF(c, BEHIND_ONES(any_window, ONES_OF(c)), any_rest_code))
#ifndef ANY_TABLES
#define RESTS_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && LONG_CODES(c) && REST_CODE_IS(c))
#endif
/* Which of the codes with n bits it is */
#define REST_NUMBER(c, n) ((BEHIND_ONES(any_window, ONES_OF(c)) - (int) (c)->limit[(n) - 1]) >> (16 - (n)))
/* It has fewer bits, or it's one of the first i codes with n bits. */
#define RESTS_BEFORE(c, n, i) (any_rest_code < (n) || (any_rest_code == (n) && REST_NUMBER(c, n) < (i)))
/* The entry has a code with so many bits, or none. */
#define REST_RIGHT(t, n, wide) ((n) ? ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(any_rest_symbol, (n) - ONES_OF(ac), wide), REST_SHOWN(any_rest_symbol), wide) : \
	ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), UNKNOWN_STEP(wide), 0, wide))

/* The last bits of a value */
#define LATER_KNOWN TAILS_RIGHT
#define LATER_IS(t, wide) ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), BOTH_STEPS(LATER_STEP(wide), any_step[WINDOW - LATER]), any_shown[WINDOW - LATER], wide)

/* What the four tables have for any_window, one behind the other: for the start of a block, for its other codes, for the rest of
 * a long one, and for the last bits of a value. A window of only ones has nothing in all of them. */
#define KIND_AT(kind) ((kind) * TABLE + PLACE_OF_REST(any_window, WINDOW))
#define ONLY_ONES (PLACE_OF_REST(any_window, WINDOW) == 0)
#define KIND_IS(t, kind, step, shown, wide) ENTRY_IS(t, KIND_AT(kind), ONLY_ONES ? 0 : (step), ONLY_ONES ? 0 : (shown), wide)
#define STARTS_RIGHT(t, dc, ac, wide) (!ALL_KNOWN(ac, wide) || !CHANGE_KNOWN(dc) || KIND_IS(t, 0, START_STEP(wide), START_SHOWN(wide), wide))
#define OTHERS_RIGHT(t, ac, wide) (!ALL_KNOWN(ac, wide) || KIND_IS(t, 1, any_step[WINDOW], any_shown[WINDOW], wide))
#define RESTS_RIGHT(t, ac, wide) (!RESTS_KNOWN(ac) || KIND_IS(t, 2, any_rest_code ? REST_SAYS(any_rest_symbol, any_rest_code - ONES_OF(ac), wide) : UNKNOWN_STEP(wide), \
	any_rest_code ? REST_SHOWN(any_rest_symbol) : 0, wide))
#define LATERS_RIGHT(t, ac, wide) (!ALL_KNOWN(ac, wide) || KIND_IS(t, 3, BOTH_STEPS(LATER_STEP(wide), any_step[WINDOW - LATER]), any_shown[WINDOW - LATER], wide))
/* For all four, in gives() or keeps() */
#define TABLES_RIGHT(clause, t, dc, ac, wide) clause(STARTS_RIGHT(t, dc, ac, wide)) clause(OTHERS_RIGHT(t, ac, wide)) clause(RESTS_RIGHT(t, ac, wide)) clause(LATERS_RIGHT(t, ac, wide))

#ifdef CBMC
/* Like says_lane_code(), for a first coefficient. Proof: z3 */
static void
says_first_code(const Codes *c, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && n >= 1 && n <= WINDOW && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - WINDOW)) + (i << (WINDOW - n))))
	writes()
	gives(!CODES_READY(c) || !IS_WINDOW(any_window) || !FIRST_CODE_IS(c) || any_window < at || any_window >= at + (1 << (WINDOW - n)) ||
		(any_first_code == n && any_first_size == c->symbols[k]))
)
{
	(void) c;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
#endif

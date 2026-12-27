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

/* Whose numbers a definition is about is its x: `any` for any_window, any_code and so on, which can be any, or `said`
 * for what the program next to the lanes has found. */

/* These definitions are long, and the compiler would read them again for each proof about JPEG files. So a proof needs
 * the option "open-steps" to see them, or "any-tables" to see less. Otherwise prove.mjs refuses it. */
#if defined(OPEN_STEPS) || defined(ANY_TABLES) || defined(NAME_FACTS)
#define SEES_STEPS
#endif
#ifdef CBMC
extern const int only_with_open_steps;
#endif
#define NEEDS_OPEN_STEPS only_with_open_steps
#ifdef SEES_STEPS
#define EACH_BITS EACH_REST
#else
#define EACH_BITS(...) NEEDS_OPEN_STEPS
#endif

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
#ifdef SEES_STEPS
#define STEP_SAYS(symbol, n, r, more, shown, wide) (ALONE(symbol, n, r, wide) ? ALONE_STEP(symbol, n, r, wide) : \
	NOT_BOTH(RUN_OF(symbol) + 1, more, shown, wide) ? CODE_STEP(symbol, n, wide) : BOTH_STEPS(CODE_STEP(symbol, n, wide), more))
#else
#define STEP_SAYS(...) NEEDS_OPEN_STEPS
#endif
#ifdef SEES_STEPS
#define SHOWN_SAYS(window, symbol, n, r, more, shown, wide) (ALONE(symbol, n, r, wide) ? ALONE_SHOWN(symbol, r) : \
	NOT_BOTH(RUN_OF(symbol) + 1, more, shown, wide) ? CODE_SHOWN(window, symbol, n, r) : CODE_SHOWN(window, symbol, n, r) + SHOWN_BEHIND(shown, RUN_OF(symbol) + 1))
#else
#define SHOWN_SAYS(...) NEEDS_OPEN_STEPS
#endif
/* No code is that short. All longer ones begin with so many ones. */
#ifdef ANY_TABLES
int __CPROVER_uninterpreted_ones_of(const Codes *);
#define ONES_OF(c) __CPROVER_uninterpreted_ones_of(c)
#else
#define ONES_OF(c) __builtin_clz(~((uint32_t) (c)->limit[WINDOW] << 16))
#endif
#define NO_STEP(c, r, wide) ((r) == WINDOW && ONES_OF(c) < WINDOW && ONES_OF(c) >= 16 - WINDOW ? NEW_STEP(63, ONES_OF(c), 0, KIND, wide) : 0)

/* The code at the start of the lowest r bits: there is none with so few bits, or it's this one. */
#ifdef SEES_STEPS
#define CODE_IS(r, c, window, code, symbol) ((code)[r] == 0 ? REST_NEXT(window, r) >= (int) (c)->limit[r] : \
	(code)[r] >= 1 && (code)[r] <= (r) && HAS_LENGTH(c, REST_NEXT(window, r), (code)[r]) && (symbol)[r] == SYMBOL_OF(c, REST_NEXT(window, r), (code)[r]))
#else
#define CODE_IS(...) NEEDS_OPEN_STEPS
#endif
#define ANY_BEHIND(x, r, wide) (x##_code[r] ? BEHIND(x##_symbol[r], x##_code[r], r, wide) : 0)
/* This code with n bits is the first one in the lowest r bits, and the numbers for r bits are what it says. */
#define STEP_MEANS(x, r, symbol, n, wide) (x##_step[r] == STEP_SAYS(symbol, n, r, x##_step[BEHIND(symbol, n, r, wide)], x##_shown[BEHIND(symbol, n, r, wide)], wide) && \
	x##_shown[r] == ((wide) ? SHOWN_SAYS(x##_window, symbol, n, r, x##_step[BEHIND(symbol, n, r, wide)], x##_shown[BEHIND(symbol, n, r, wide)], wide) : 0))
#define ANY_STEP_IS(r, x, c, wide) (CODE_IS(r, c, x##_window, x##_code, x##_symbol) && \
	(x##_code[r] ? STEP_MEANS(x, r, x##_symbol[r], x##_code[r], wide) : x##_step[r] == NO_STEP(c, r, wide) && x##_shown[r] == 0))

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
#ifdef SEES_STEPS
#define FIRST_SAYS(window, size, n, more, shown, wide) ((size) > MOST_DC ? UNKNOWN_STEP(wide) : \
	FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? FIRST_STEP(window, size, n, wide) : BOTH_STEPS(FIRST_STEP(window, size, n, wide), more))
#else
#define FIRST_SAYS(...) NEEDS_OPEN_STEPS
#endif
#ifdef SEES_STEPS
#define FIRST_SHOWN(size, n, more, shown, wide) ((size) > MOST_DC || FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? 0 : SHOWN_BEHIND(shown, 1))
#else
#define FIRST_SHOWN(...) NEEDS_OPEN_STEPS
#endif

/* The rest of a long code, which has so many bits */
#ifdef SEES_STEPS
#define REST_SAYS(symbol, bits, wide) ( \
	ENDS(symbol) ? NEW_STEP(63, bits, 0, NEXT_BLOCK - 2 * KIND, wide) : \
	(wide) && SIZE_OF(symbol) ? NEW_STEP(63, (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND - PLAIN, wide) : \
	(bits) + SIZE_OF(symbol) <= MOST_SHIFT ? NEW_STEP((bits) + SIZE_OF(symbol), (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND, wide) : \
	NEW_STEP(63, (bits) + SIZE_OF(symbol) - LATER, RUN_OF(symbol) + 1, KIND, wide))
#else
#define REST_SAYS(...) NEEDS_OPEN_STEPS
#endif
#define REST_SHOWN(symbol) ((uint64_t) SIZE_OF(symbol) << (RUN_OF(symbol) < SHOWN ? SHOWN_AT(RUN_OF(symbol)) : 0))
/* 16 bits, if so many ones are in front of a window */
#define BEHIND_ONES(window, ones) ((((1 << (ones)) - 1) << (16 - (ones))) | ((window) >> ((ones) - (16 - WINDOW))))

/* The last bits of a value, with the codes behind them */
#define LATER_STEP(wide) NEW_STEP(LATER, LATER, 0, -2 * KIND, wide)

/* The place of an entry for the lowest r bits: tables have the bits inverted. */
#define PLACE_OF_REST(window, r) (REST(~(window), r))
/* In the tables for less bits, those for r bits start at entry 1 << r. */
#define ENTRY_BEHIND(x, r) ((1 << (r)) + PLACE_OF_REST(x##_window, r))
#define IS_WINDOW(window) ((window) >= 0 && (window) < 1 << WINDOW)
/* An entry of a wide table has four numbers. Reading them one by one is much easier for CBMC than eight bytes at once. */
#define TWO_AT(t, i) ((uint64_t) (t)[(i) + 1] << 32 | (t)[i])
#define STEP_IN(t, i, wide) ((wide) ? TWO_AT(t, 4 * (size_t) (i) + 2) : (uint64_t) (t)[i])
#define SHOWN_IN(t, i) TWO_AT(t, 4 * (size_t) (i))

/* ---- For the functions that fill a table ---- */

#ifdef CBMC
extern uint64_t any_step[WINDOW + 1], any_shown[WINDOW + 1];
extern const int anything_any_step, anything_any_shown;
/* The entry that a function tells about, counted from the first one that it gets. Its caller says which one. */
static int seen_entry;
static void
see_entry(int i)
PROMISE(writes(seen_entry) gives(seen_entry == i))
{
	seen_entry = i;
}
/* The same for a function that fills one part of a table after the other. If the entry is in a part that is already there, it has these numbers. */
static int seen_place;
static uint64_t kept_step, kept_shown;
static void
see_place(int i, uint64_t step, uint64_t shown)
PROMISE(writes(seen_place, kept_step, kept_shown) gives(seen_place == i && kept_step == step && kept_shown == shown))
{
	seen_place = i;
	kept_step = step;
	kept_shown = shown;
}
#define SEE_PLACE(...) see_place(__VA_ARGS__)
/* CBMC takes memory of a constant size apart, one element at a time. That's too much for a whole table. So sizes are
 * multiplied by this number. It would know that from said_one == 1. */
static int said_one;
#define ONE_SAID (said_one > 0 && said_one < 2)
static void
says_one(void)
PROMISE(writes(said_one) gives(ONE_SAID))
{
	said_one = 1;
}
#define SAYS_ONE() says_one()
#define UNSEEN_SIZE(n) ((n) * said_one)
/* What only the promises know about */
#define SEEN_NOW seen_entry, seen_place, kept_step, kept_shown
#define LANE_SEEN SEEN_NOW, said_one
#define SEE_ENTRY(i) see_entry(i)
#define SAYS_LANE_CODE(...) says_lane_code(__VA_ARGS__)
#define SAYS_FIRST_CODE(...) says_first_code(__VA_ARGS__)
#define SAYS_OWN_SHOWN(...) says_own_shown(__VA_ARGS__)
#define SAYS_STEP_KNOWN(...) says_step_known(__VA_ARGS__)
#define SAYS_REST_NUMBER(...) says_rest_number(__VA_ARGS__)
/* The code of a first coefficient at the start of any_window, and the long code whose rest any_window is. 0: there is none. */
anything(any_first_code);
anything(any_first_size);
anything(any_rest_code);
anything(any_rest_symbol);
#endif
#define SEEN_IN(n) (seen_entry >= 0 && seen_entry < (n))
/* An entry has this step and these values. */
#define ENTRY_IS(t, i, step, shown, wide) (STEP_IN(t, i, wide) == ((wide) ? (step) : (uint32_t) (step)) && (!(wide) || SHOWN_IN(t, i) == (shown)))
/* What a Most says about an entry */
#define MOST_ABOVE(most, step, shown, wide) (PASSED_BY(step, wide) <= (most).passed && (!(wide) || (most).reach >= SHOWN || !((shown) << 8 * ((most).reach < SHOWN ? (most).reach : 0))))
#define MOST_HOLDS(most, step, shown, wide) ((most).passed <= MOST_PASSED && (most).reach <= SHOWN && MOST_ABOVE(most, step, shown, wide))
/* An entry behind a step which passes some coefficients */
#ifdef SEES_STEPS
#define COPY_IS(t, i, passed, values, first, more, shown, wide) (NOT_BOTH(passed, more, shown, wide) ? ENTRY_IS(t, i, first, values, wide) : \
	ENTRY_IS(t, i, BOTH_STEPS(first, more), (values) + SHOWN_BEHIND(shown, passed), wide))
#else
#define COPY_IS(...) NEEDS_OPEN_STEPS
#endif
/* The values of these coefficients are in no other place. */
#define VALUES_FIT(values, passed) ((passed) >= SHOWN || !((values) << 8 * ((passed) < SHOWN ? (passed) : 0)))
/* What is known about any_window for its lowest `left` bits: the codes, and that the entry and the Most for what follows
 * the first code are right. Entry 1 is for no bits. */
#define NOTHING_LEFT(x) (x##_step[0] == 0 && x##_shown[0] == 0)
/* A narrow step has its shift below the coefficients. For r bits it's never more than this, so that a sum stays below 64. */
#define SHIFT_FITS(step, r, wide) ((wide) || (int) ((step) & 255) <= 63 - WINDOW + (r))
#define BEHIND_IS(x, t, most, b, wide) (SHIFT_FITS(x##_step[b], b, wide) && ENTRY_IS(t, ENTRY_BEHIND(x, b), x##_step[b], x##_shown[b], wide) && MOST_HOLDS((most)[b], x##_step[b], x##_shown[b], wide))
/* This is a part of ANY_STEP_IS(). */
#define ANY_CODE_FITS(x, r) (x##_code[r] == 0 || (x##_code[r] >= 1 && x##_code[r] <= (r) && x##_symbol[r] >= 0 && x##_symbol[r] < 256))
#ifdef SEES_STEPS
#define STEPS_KNOWN(x, c, t, most, left, wide) (CODES_READY(c) && IS_WINDOW(x##_window) && NOTHING_LEFT(x) && ANY_STEP_IS(left, x, c, wide) && \
	BEHIND_IS(x, t, most, ANY_BEHIND(x, left, wide), wide))
#else
#define STEPS_KNOWN(...) NEEDS_OPEN_STEPS
#endif

#ifdef CBMC
/* If any_window has one of the entries for code k, that is the code which its lowest bits begin with. at: how many entries
 * the codes in front of it have. Proof: open-steps; z3 */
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

/* The values that code_entries() puts in front of the entries for the codes behind this one are those of the definition.
 * j: the bits of its own value, as they are in the number of an entry. Proof: z3; separate; cases WIDE_TABLE */
#define OWN_SHOWN(symbol, j) (SIZE_OF(symbol) ? (uint64_t) (uint8_t) EXTENDED(~(j) & ((1 << SIZE_OF(symbol)) - 1), SIZE_OF(symbol)) << 8 * (SHOWN - 1 - RUN_OF(symbol)) : 0)
static void
says_own_shown(int symbol, int n, int left, int wide)
PROMISE(
	needs(ONE_WIDTH && (wide == 0 || wide == 1) && left >= 1 && left <= WINDOW && n >= 1 && n <= left && symbol >= 0 && symbol < 256 && !ALONE(symbol, n, left, wide))
	writes()
	gives(!wide || !IS_WINDOW(any_window) || CODE_SHOWN(any_window, symbol, n, left) == OWN_SHOWN(symbol, PLACE_OF_REST(any_window, left - n) >> (left - n - SIZE_OF(symbol))))
)
{
	(void) symbol;
	(void) n;
	(void) left;
	(void) wide;
}
#endif

/* ---- All tables ---- */

/* The codes in any_window for each number of its lowest bits */
#define ALL_KNOWN(x, c, wide) (CODES_READY(c) && IS_WINDOW(x##_window) && NOTHING_LEFT(x) && EACH_BITS(ANY_STEP_IS, x, c, wide))
/* What these conditions say about the numbers alone, see says_numbers() and says_step_known() */
#define FIRST_FITS(x) (x##_first_code == 0 || (x##_first_code >= 1 && x##_first_code <= WINDOW && x##_first_size >= 0 && x##_first_size < 256))
#define REST_FITS(x) (x##_rest_code == 0 || (x##_rest_code > WINDOW && x##_rest_code <= 16 && x##_rest_symbol >= 0 && x##_rest_symbol < 256))
/* All numbers for up to r bits */
#define UP_TO(r, k, number) ((k) <= (r) ? (number) : 0)
#define NUMBERS_UP_TO(x, r) x##_window, x##_code[r], x##_symbol[r], UP_TO(r, 0, x##_step[0]), UP_TO(r, 1, x##_step[1]), UP_TO(r, 2, x##_step[2]), UP_TO(r, 3, x##_step[3]), UP_TO(r, 4, x##_step[4]), UP_TO(r, 5, x##_step[5]), UP_TO(r, 6, x##_step[6]), \
	UP_TO(r, 7, x##_step[7]), UP_TO(r, 8, x##_step[8]), UP_TO(r, 9, x##_step[9]), UP_TO(r, 10, x##_step[10]), UP_TO(r, 11, x##_step[11]), UP_TO(r, 12, x##_step[12]), \
	UP_TO(r, 0, x##_shown[0]), UP_TO(r, 1, x##_shown[1]), UP_TO(r, 2, x##_shown[2]), UP_TO(r, 3, x##_shown[3]), UP_TO(r, 4, x##_shown[4]), UP_TO(r, 5, x##_shown[5]), UP_TO(r, 6, x##_shown[6]), \
	UP_TO(r, 7, x##_shown[7]), UP_TO(r, 8, x##_shown[8]), UP_TO(r, 9, x##_shown[9]), UP_TO(r, 10, x##_shown[10]), UP_TO(r, 11, x##_shown[11]), UP_TO(r, 12, x##_shown[12])
#define THIRTEEN uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t
/* For functions that only pass them on, the rest of them can be any property of the same numbers, and of the codes,
 * which no function changes that has a proof of this kind. */
#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_any_step_is(int, const Codes *, int, int, int, int, THIRTEEN, THIRTEEN);
_Bool __CPROVER_uninterpreted_change_known(const Codes *, int, int, int);
_Bool __CPROVER_uninterpreted_rests_known(const Codes *, int, int, int);
#undef ANY_STEP_IS
#define ANY_STEP_IS(r, x, c, wide) (ANY_CODE_FITS(x, r) && __CPROVER_uninterpreted_any_step_is(r, c, wide, NUMBERS_UP_TO(x, r)))
#define CHANGE_KNOWN(x, c) (IS_WINDOW(x##_window) && FIRST_FITS(x) && __CPROVER_uninterpreted_change_known(c, x##_window, x##_first_code, x##_first_size))
#define RESTS_KNOWN(x, c) (IS_WINDOW(x##_window) && REST_FITS(x) && LONG_CODES(c) && __CPROVER_uninterpreted_rests_known(c, x##_window, x##_rest_code, x##_rest_symbol))
#endif
/* All tables for fewer bits than this are right. */
#define LESS_IS(r, x, t, most, left, wide) ((r) >= (left) || BEHIND_IS(x, t, most, r, wide))
#define EACH_LESS(F, ...) (F(0, __VA_ARGS__) && EACH_BITS(F, __VA_ARGS__))

#ifdef CBMC
/* What is known for each number of bits is known for this one. Proof: open-steps; z3; cases WIDE_TABLE BITS_LESS_ONE:12 */
static void
says_step_known(const Codes *c, int left, int wide)
PROMISE(
	needs(object(c, sizeof(*c)) && left >= 1 && left <= WINDOW && IN_CASE(left) && ((wide) == 0 || (wide) == 1) && ONE_WIDTH)
	writes()
	gives(!ALL_KNOWN(any, c, wide) || (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT(any) && ANY_STEP_IS(left, any, c, wide) && ANY_CODE_FITS(any, left)))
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
#ifdef SEES_STEPS
#define FIRST_CODE_IS(x, c) (x##_first_code == 0 ? REST_NEXT(x##_window, WINDOW) >= (int) (c)->limit[WINDOW] : \
	x##_first_code >= 1 && x##_first_code <= WINDOW && HAS_LENGTH(c, REST_NEXT(x##_window, WINDOW), x##_first_code) && x##_first_size == SYMBOL_OF(c, REST_NEXT(x##_window, WINDOW), x##_first_code))
#else
#define FIRST_CODE_IS(...) NEEDS_OPEN_STEPS
#endif
#define ANY_FIRST_LEFT(x) (x##_first_code ? FIRST_LEFT(x##_first_size, x##_first_code) : 0)
/* This is only about memory that a function reads. So for one that passes it on, it can be any property, too. */
#ifdef ANY_TAILS
_Bool __CPROVER_uninterpreted_tails_right(const uint32_t *t, const void *most, int wide);
#define TAILS_RIGHT(x, t, most, wide) (IS_WINDOW(x##_window) && NOTHING_LEFT(x) && __CPROVER_uninterpreted_tails_right(t, most, wide))
#else
#define TAILS_RIGHT(x, t, most, wide) (IS_WINDOW(x##_window) && NOTHING_LEFT(x) && EACH_LESS(LESS_IS, x, t, most, WINDOW, wide))
#endif
#define STARTS_KNOWN(x, c, t, most, wide) (CHANGE_KNOWN(x, c) && TAILS_RIGHT(x, t, most, wide))
/* A function that doesn't look into the tables for fewer bits doesn't have to know how this follows from the numbers. */
#ifdef ANY_TAILS
uint64_t __CPROVER_uninterpreted_start_step(int, int, int, int, int, int, THIRTEEN, THIRTEEN);
uint64_t __CPROVER_uninterpreted_start_shown(int, int, int, int, int, int, THIRTEEN, THIRTEEN);
#define START_STEP(x, wide) (x##_first_code ? __CPROVER_uninterpreted_start_step(wide, x##_first_code, x##_first_size, NUMBERS_UP_TO(x, WINDOW)) : UNKNOWN_STEP(wide))
#define START_SHOWN(x, wide) (x##_first_code ? __CPROVER_uninterpreted_start_shown(wide, x##_first_code, x##_first_size, NUMBERS_UP_TO(x, WINDOW)) : 0)
#else
#define START_STEP(x, wide) (x##_first_code ? FIRST_SAYS(x##_window, x##_first_size, x##_first_code, x##_step[ANY_FIRST_LEFT(x)], x##_shown[ANY_FIRST_LEFT(x)], wide) : UNKNOWN_STEP(wide))
#define START_SHOWN(x, wide) (x##_first_code ? FIRST_SHOWN(x##_first_size, x##_first_code, x##_step[ANY_FIRST_LEFT(x)], x##_shown[ANY_FIRST_LEFT(x)], wide) : 0)
#endif
#define START_IS(x, t, place, wide) ENTRY_IS(t, place, START_STEP(x, wide), START_SHOWN(x, wide), wide)

/* What first_changes() has for the start of a block: how much the first coefficient changes, if that is in the window */
#define ANY_CHANGE(x) (!x##_first_code || x##_first_size > MOST_DC || FIRST_FAR(x##_first_size, x##_first_code) ? LONG_CHANGE : \
	EXTENDED(VALUE_BITS(x##_window, x##_first_size, x##_first_code, WINDOW), x##_first_size))
#ifndef ANY_TABLES
#define CHANGE_KNOWN(x, c) (CODES_READY(c) && IS_WINDOW(x##_window) && FIRST_CODE_IS(x, c))
#endif
#define CHANGE_RIGHT(x, t, c) (!CHANGE_KNOWN(x, c) || (t)[PLACE_OF_REST(x##_window, WINDOW)] == ANY_CHANGE(x))

/* The rest of a long code. Only then there is a step to this table, see NO_STEP(). */
#define LONG_CODES(c) (ONES_OF(c) < WINDOW && ONES_OF(c) >= 16 - WINDOW)
#ifdef SEES_STEPS
#define REST_CODE_IS(x, c) (x##_rest_code == 0 ? BEHIND_ONES(x##_window, ONES_OF(c)) < (int) (c)->limit[WINDOW] || HAS_NONE(c, BEHIND_ONES(x##_window, ONES_OF(c))) : \
	x##_rest_code > WINDOW && HAS_LENGTH(c, BEHIND_ONES(x##_window, ONES_OF(c)), x##_rest_code) && x##_rest_symbol == SYMBOL_OF(c, BEHIND_ONES(x##_window, ONES_OF(c)), x##_rest_code))
#else
#define REST_CODE_IS(...) NEEDS_OPEN_STEPS
#endif
#ifndef ANY_TABLES
#define RESTS_KNOWN(x, c) (CODES_READY(c) && IS_WINDOW(x##_window) && LONG_CODES(c) && REST_CODE_IS(x, c))
#endif
/* Which of the codes with n bits it is */
#define REST_NUMBER(x, c, n, ones) ((BEHIND_ONES(x##_window, ones) - (int) (c)->limit[(n) - 1]) >> (16 - (n)))
/* It has fewer bits, or it's one of the first i codes with n bits. */
#define RESTS_BEFORE(x, c, n, i, ones) (x##_rest_code < (n) || (x##_rest_code == (n) && REST_NUMBER(x, c, n, ones) < (i)))
/* The entry has a code with so many bits, or none. */
#define REST_RIGHT(x, t, n, ones, wide) ((n) ? ENTRY_IS(t, PLACE_OF_REST(x##_window, WINDOW), REST_SAYS(x##_rest_symbol, (n) - (ones), wide), REST_SHOWN(x##_rest_symbol), wide) : \
	ENTRY_IS(t, PLACE_OF_REST(x##_window, WINDOW), UNKNOWN_STEP(wide), 0, wide))

/* The last bits of a value */
#define LATER_IS(x, t, wide) ENTRY_IS(t, PLACE_OF_REST(x##_window, WINDOW), BOTH_STEPS(LATER_STEP(wide), x##_step[WINDOW - LATER]), x##_shown[WINDOW - LATER], wide)

/* What the four tables have for any_window: for the start of a block, for its other codes, for the rest of a long one, and for
 * the last bits of a value. A window of only ones has nothing in all of them. */
#define ONLY_ONES(x) (PLACE_OF_REST(x##_window, WINDOW) == 0)
#define KIND_IS(x, t, step, shown, wide) ENTRY_IS(t, PLACE_OF_REST(x##_window, WINDOW), ONLY_ONES(x) ? 0 : (step), ONLY_ONES(x) ? 0 : (shown), wide)
#define STARTS_RIGHT(x, t, dc, ac, wide) (!ALL_KNOWN(x, ac, wide) || !CHANGE_KNOWN(x, dc) || KIND_IS(x, t, START_STEP(x, wide), START_SHOWN(x, wide), wide))
#define OTHERS_RIGHT(x, t, ac, wide) (!ALL_KNOWN(x, ac, wide) || KIND_IS(x, t, x##_step[WINDOW], x##_shown[WINDOW], wide))
#define RESTS_RIGHT(x, t, ac, wide) (!RESTS_KNOWN(x, ac) || KIND_IS(x, t, x##_rest_code ? REST_SAYS(x##_rest_symbol, x##_rest_code - ONES_OF(ac), wide) : UNKNOWN_STEP(wide), \
	x##_rest_code ? REST_SHOWN(x##_rest_symbol) : 0, wide))
#define LATERS_RIGHT(x, t, ac, wide) (!ALL_KNOWN(x, ac, wide) || KIND_IS(x, t, BOTH_STEPS(LATER_STEP(wide), x##_step[WINDOW - LATER]), x##_shown[WINDOW - LATER], wide))
/* For all four, one behind the other, in gives() or keeps() */
#define TABLES_RIGHT(x, clause, t, dc, ac, wide) clause(STARTS_RIGHT(x, t, dc, ac, wide)) clause(OTHERS_RIGHT(x, (t) + (TABLE << 2 * (wide)), ac, wide)) \
	clause(RESTS_RIGHT(x, (t) + (2 * TABLE << 2 * (wide)), ac, wide)) clause(LATERS_RIGHT(x, (t) + (3 * TABLE << 2 * (wide)), ac, wide))

#ifdef CBMC
/* Like says_lane_code(), for a first coefficient. Proof: open-steps; z3 */
static void
says_first_code(const Codes *c, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && n >= 1 && n <= WINDOW && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - WINDOW)) + (i << (WINDOW - n))))
	writes()
	gives(!CODES_READY(c) || !IS_WINDOW(any_window) || !FIRST_CODE_IS(any, c) || any_window < at || any_window >= at + (1 << (WINDOW - n)) ||
		(any_first_code == n && any_first_size == c->symbols[k]))
)
{
	(void) c;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
/* Proof: open-steps; z3 */
static void
says_numbers(const Codes *c)
PROMISE(
	needs(object(c, sizeof(*c)))
	writes()
	gives(!CHANGE_KNOWN(any, c) || (IS_WINDOW(any_window) && FIRST_FITS(any)))
	gives(!RESTS_KNOWN(any, c) || (IS_WINDOW(any_window) && REST_FITS(any) && LONG_CODES(c)))
)
{
	(void) c;
}

/* There are no more codes with n bits than the list has. Proof: open-steps; z3 */
static void
says_rest_number(const Codes *c, int n)
PROMISE(
	needs(object(c, sizeof(*c)) && n > WINDOW && n <= 16)
	writes()
	gives(!RESTS_KNOWN(any, c) || any_rest_code != n || (REST_NUMBER(any, c, n, ONES_OF(c)) >= 0 && REST_NUMBER(any, c, n, ONES_OF(c)) < c->counts[n]))
)
{
	(void) c;
	(void) n;
}
#endif

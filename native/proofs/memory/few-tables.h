/* What the entries of the tables for 2 x 2 samples say, for the proofs of ../../jpeg-coefficients.h.
 *
 * Like in lane-tables.h, an entry is made of the codes that begin in its bits. any_few[state][r] is the entry for
 * the lowest r bits of any_window if coefficient state + 1 comes next. */
#pragma once
#include "lane-tables.h"

FITS(FEW_BITS, WINDOW);
FITS(WINDOW, FEW_BITS);

/* Some proofs are easier for one state at a time. */
#ifdef STATE_NUMBER
#define STATE_CASE(state) ((state) == STATE_NUMBER)
#else
#define STATE_CASE(state) 1
#endif

/* Nothing behind these bits matters. With those in front of them, that is FEW_DONE. */
#define FEW_ENDS_IN(r) ((uint64_t) (FEW_DONE - FEW_BITS + (r)))
/* The coefficient that has the value of this code */
#define FEW_AT(symbol, state) ((state) + 1 + RUN_OF(symbol))
#define FEW_LAST(symbol, state) (!SIZE_OF(symbol) || FEW_AT(symbol, state) > 4)
/* Where a sum has it. The third one isn't needed. */
#define FEW_VALUE(value, at) ((at) == 3 ? 0 : (uint64_t) (uint16_t) (value) << ((at) == 1 ? 32 : (at) == 2 ? 16 : 48))
/* A code with n bits at the start of the lowest r bits, and what follows it */
#ifdef SEES_STEPS
#define FEW_SAYS(window, symbol, n, r, state, more) (FEW_LAST(symbol, state) ? FEW_ENDS_IN(r) : (n) + SIZE_OF(symbol) > (r) ? 0 : \
	FEW_VALUE(EXTENDED(VALUE_BITS(window, symbol, n, r), SIZE_OF(symbol)), FEW_AT(symbol, state)) + \
	(FEW_AT(symbol, state) == 4 ? FEW_ENDS_IN(r) : ((uint64_t) (FEW_AT(symbol, state) - (state)) << AT_NEXT) + (n) + SIZE_OF(symbol) + (more)))
#else
#define FEW_SAYS(...) NEEDS_OPEN_STEPS
#endif
/* The bits that are left then, or 0 if they don't matter, and the state */
#define FEW_BEHIND(symbol, n, r, state) (FEW_LAST(symbol, state) || FEW_AT(symbol, state) > 3 || (n) + SIZE_OF(symbol) > (r) ? 0 : (r) - (n) - SIZE_OF(symbol))
#define FEW_THEN(symbol, state) (FEW_AT(symbol, state) > 3 ? 3 : FEW_AT(symbol, state))

#ifdef CBMC
#define SAYS_FEW_FIRST(...) says_few_first(__VA_ARGS__)
#define SAYS_FEW_VALUE(...) says_few_value(__VA_ARGS__)
extern uint64_t any_few[4][FEW_BITS + 1];
#endif
#define FEW_MORE(x, symbol, n, r, state) x##_few[FEW_THEN(symbol, state)][FEW_BEHIND(symbol, n, r, state)]
#define FEW_MEANS(x, symbol, n, r, state) (x##_few[state][r] == FEW_SAYS(x##_window, symbol, n, r, state, FEW_MORE(x, symbol, n, r, state)))
#define ANY_FEW_IS(r, x, c, state) (CODE_IS(r, c, x##_window, x##_code, x##_symbol) && \
	(x##_code[r] ? FEW_MEANS(x, x##_symbol[r], x##_code[r], r, state) : x##_few[state][r] == 0))
#define NO_FEW(x) (x##_few[0][0] == 0 && x##_few[1][0] == 0 && x##_few[2][0] == 0 && x##_few[3][0] == 0)
/* tails: the tables for less bits of the states from `first` on, one behind the other */
#define FEW_PLACE(x, state, first, r) ((((state) - (first)) << FEW_BITS) + ENTRY_BEHIND(x, r))
#define FEW_BEHIND_IS(x, tails, first, state, b) ((b) == 0 || (tails)[FEW_PLACE(x, state, first, b)] == x##_few[state][b])
#define FEW_ANY_BEHIND(x, r, state) FEW_BEHIND(x##_symbol[r], x##_code[r], r, state)
#define FEW_ANY_THEN(x, r, state) FEW_THEN(x##_symbol[r], state)
/* All that the entries for r bits and a state need */
#ifdef SEES_STEPS
#define FEW_KNOWN(x, c, tails, state, r) (CODES_READY(c) && IS_WINDOW(x##_window) && NO_FEW(x) && ANY_FEW_IS(r, x, c, state) && \
	(!x##_code[r] || FEW_BEHIND_IS(x, tails, (state) + 1, FEW_ANY_THEN(x, r, state), FEW_ANY_BEHIND(x, r, state))))
#else
#define FEW_KNOWN(...) NEEDS_OPEN_STEPS
#endif

/* Everything about any_window for a state. For functions that only pass this on, it can be any property. */
#ifdef ANY_TABLES
/* This is right for any_… alone, since nothing changes these numbers. */
#define ONLY_any 1
#define ANY_FEW_ONLY(x) ONLY_##x
_Bool __CPROVER_uninterpreted_all_few(const Codes *c, int state);
#define ALL_FEW(x, c, state) (IS_WINDOW(x##_window) && NO_FEW(x) && ANY_FEW_ONLY(x) && __CPROVER_uninterpreted_all_few(c, state))
_Bool __CPROVER_uninterpreted_any_few_is(int r, const Codes *c, int state);
#undef ANY_FEW_IS
#define ANY_FEW_IS(r, x, c, state) (ANY_FEW_ONLY(x) && ANY_CODE_FITS(x, r) && __CPROVER_uninterpreted_any_few_is(r, c, state))
#else
#define ALL_FEW(x, c, state) (CODES_READY(c) && IS_WINDOW(x##_window) && NO_FEW(x) && EACH_BITS(ANY_FEW_IS, x, c, state))
#endif
#ifdef CBMC
#define SAYS_FEW_KNOWN(...) says_few_known(__VA_ARGS__)
/* What is known for each number of bits is known for this one. Proof: open-steps; z3; cases BITS_LESS_ONE:12 */
static void
says_few_known(const Codes *c, int state, int left)
PROMISE(
	needs(object(c, sizeof(*c)) && state >= 0 && state < 4 && left >= 1 && left <= FEW_BITS && IN_CASE(left))
	writes()
	gives(!ALL_FEW(any, c, state) || (CODES_READY(c) && IS_WINDOW(any_window) && NO_FEW(any) && ANY_FEW_IS(left, any, c, state)))
)
{
#ifdef BITS_LESS_ONE
	left = BITS_LESS_ONE + 1;
#endif
	(void) c;
	(void) state;
	(void) left;
}
#endif
/* The tables of a state for fewer bits than `left` are right, and all of those behind it. */
#define FEW_LESS_IS(r, x, here, state, left) ((r) >= (left) || (here)[ENTRY_BEHIND(x, r)] == x##_few[state][r])
#define FEW_LESS(x, here, state, left) EACH_BITS(FEW_LESS_IS, x, here, state, left)
#define FEW_LATER_IS(r, x, behind, state, s) ((r) >= FEW_BITS || (behind)[FEW_PLACE(x, s, (state) + 1, r)] == x##_few[s][r])
#define FEW_LATER(x, behind, state) (((state) >= 1 || EACH_BITS(FEW_LATER_IS, x, behind, state, 1)) && ((state) >= 2 || EACH_BITS(FEW_LATER_IS, x, behind, state, 2)) && \
	((state) >= 3 || EACH_BITS(FEW_LATER_IS, x, behind, state, 3)))
/* The tables that are used */
#define FEW_NEXT_IS(x, next, state) ((next)[PLACE_OF_REST(x##_window, FEW_BITS)] == x##_few[state][FEW_BITS])
#ifdef SEES_STEPS
#define FEW_CODE_KNOWN(x, c) (CODES_READY(c) && IS_WINDOW(x##_window) && CODE_IS(FEW_BITS, c, x##_window, x##_code, x##_symbol))
#else
#define FEW_CODE_KNOWN(...) NEEDS_OPEN_STEPS
#endif
#define FEW_CODE_IS(x, t) ((t)[PLACE_OF_REST(x##_window, FEW_BITS)] == (x##_code[FEW_BITS] ? x##_code[FEW_BITS] << 8 | x##_symbol[FEW_BITS] : 0))
#define FEW_FIRST_PLACE(x) (PLACE_OF_REST(x##_window, FEW_BITS) >> (FEW_BITS - FEW_DC_BITS))
#define FEW_FIRST_IS(x, t) ((t)[FEW_FIRST_PLACE(x)] == (x##_first_code >= 1 && x##_first_code <= FEW_DC_BITS && x##_first_size <= MOST_DC ? x##_first_code + x##_first_size : NO_LENGTH))

#ifdef CBMC
/* Like says_first_code(), for fewer bits. Proof: open-steps; z3 */
static void
says_few_first(const Codes *c, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && n >= 1 && n <= FEW_DC_BITS && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - FEW_DC_BITS)) + (i << (FEW_DC_BITS - n))))
	writes()
	gives(!CHANGE_KNOWN(any, c) || any_window >> (FEW_BITS - FEW_DC_BITS) < at || any_window >> (FEW_BITS - FEW_DC_BITS) >= at + (1 << (FEW_DC_BITS - n)) ||
		(any_first_code == n && any_first_size == c->symbols[k]))
)
{
	(void) c;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}

/* Like says_own_shown(): a value as few_entries() calculates it is that of the definition. Proof: z3; separate */
static void
says_few_value(int symbol, int state, int n, int left)
PROMISE(
	needs(state >= 0 && state < 4 && left >= 1 && left <= FEW_BITS && n >= 1 && n <= left && symbol >= 0 && symbol < 256 && !FEW_LAST(symbol, state) && n + SIZE_OF(symbol) <= left)
	writes()
	gives(!IS_WINDOW(any_window) || FEW_VALUE(EXTENDED(VALUE_BITS(any_window, symbol, n, left), SIZE_OF(symbol)), FEW_AT(symbol, state)) ==
		FEW_VALUE(EXTENDED(~(PLACE_OF_REST(any_window, left - n) >> (left - n - SIZE_OF(symbol))) & ((1 << SIZE_OF(symbol)) - 1), SIZE_OF(symbol)), FEW_AT(symbol, state)))
)
{
	(void) symbol;
	(void) state;
	(void) n;
	(void) left;
}
#endif

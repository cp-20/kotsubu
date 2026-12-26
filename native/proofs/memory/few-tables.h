/* What the entries of the tables for 2 x 2 samples say, for the proofs of ../../jpeg-coefficients.h.
 *
 * Like in lane-tables.h, an entry is made of the codes that begin in its bits. any_few[state][r] is the entry for
 * the lowest r bits of any_window if coefficient state + 1 comes next. */
#pragma once
#include "lane-tables.h"

FITS(FEW_BITS, WINDOW);
FITS(WINDOW, FEW_BITS);

/* Nothing behind these bits matters. With those in front of them, that is FEW_DONE. */
#define FEW_ENDS_IN(r) ((uint64_t) (FEW_DONE - FEW_BITS + (r)))
/* The coefficient that has the value of this code */
#define FEW_AT(symbol, state) ((state) + 1 + RUN_OF(symbol))
#define FEW_LAST(symbol, state) (!SIZE_OF(symbol) || FEW_AT(symbol, state) > 4)
/* Where a sum has it. The third one isn't needed. */
#define FEW_VALUE(value, at) ((at) == 3 ? 0 : (uint64_t) (uint16_t) (value) << ((at) == 1 ? 32 : (at) == 2 ? 16 : 48))
/* A code with n bits at the start of the lowest r bits, and what follows it */
#define FEW_SAYS(window, symbol, n, r, state, more) (FEW_LAST(symbol, state) ? FEW_ENDS_IN(r) : (n) + SIZE_OF(symbol) > (r) ? 0 : \
	FEW_VALUE(EXTENDED(VALUE_BITS(window, symbol, n, r), SIZE_OF(symbol)), FEW_AT(symbol, state)) + \
	(FEW_AT(symbol, state) == 4 ? FEW_ENDS_IN(r) : ((uint64_t) (FEW_AT(symbol, state) - (state)) << AT_NEXT) + (n) + SIZE_OF(symbol) + (more)))
/* The bits that are left then, or 0 if they don't matter, and the state */
#define FEW_BEHIND(symbol, n, r, state) (FEW_LAST(symbol, state) || FEW_AT(symbol, state) > 3 || (n) + SIZE_OF(symbol) > (r) ? 0 : (r) - (n) - SIZE_OF(symbol))
#define FEW_THEN(symbol, state) (FEW_AT(symbol, state) > 3 ? 3 : FEW_AT(symbol, state))

#ifdef CBMC
#define SAYS_FEW_FIRST(...) says_few_first(__VA_ARGS__)
extern uint64_t any_few[4][FEW_BITS + 1];
#endif
#define FEW_MORE(symbol, n, r, state) any_few[FEW_THEN(symbol, state)][FEW_BEHIND(symbol, n, r, state)]
#define FEW_MEANS(symbol, n, r, state) (any_few[state][r] == FEW_SAYS(any_window, symbol, n, r, state, FEW_MORE(symbol, n, r, state)))
#define ANY_FEW_IS(r, c, state) (CODE_IS(r, c, any_window, any_code, any_symbol) && \
	(any_code[r] ? FEW_MEANS(any_symbol[r], any_code[r], r, state) : any_few[state][r] == 0))
#define NO_FEW (any_few[0][0] == 0 && any_few[1][0] == 0 && any_few[2][0] == 0 && any_few[3][0] == 0)
/* tails: the tables for less bits of the states from `first` on, one behind the other */
#define FEW_PLACE(state, first, r) ((((state) - (first)) << FEW_BITS) + ENTRY_BEHIND(r))
#define FEW_BEHIND_IS(tails, first, state, b) ((b) == 0 || (tails)[FEW_PLACE(state, first, b)] == any_few[state][b])
/* All that the entries for r bits and a state need */
#define FEW_KNOWN(c, tails, state, r) (CODES_READY(c) && IS_WINDOW(any_window) && NO_FEW && ANY_FEW_IS(r, c, state) && \
	(!any_code[r] || FEW_BEHIND_IS(tails, (state) + 1, FEW_THEN(any_symbol[r], state), FEW_BEHIND(any_symbol[r], any_code[r], r, state))))

/* Everything about any_window for a state. For functions that only pass this on, it can be any property. */
#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_all_few(const Codes *c, int state);
#define ALL_FEW __CPROVER_uninterpreted_all_few
#else
#define ALL_FEW(c, state) (CODES_READY(c) && IS_WINDOW(any_window) && NO_FEW && EACH_REST(ANY_FEW_IS, c, state))
#endif
/* The tables of a state for fewer bits than `left` are right, and all of them from a state on. */
#define FEW_LESS_IS(r, tails, state, left) ((r) >= (left) || (tails)[FEW_PLACE(state, 0, r)] == any_few[state][r])
#define FEW_LESS(tails, state, left) EACH_REST(FEW_LESS_IS, tails, state, left)
#define FEW_FROM(tails, state) (((state) > 1 || FEW_LESS(tails, 1, FEW_BITS)) && ((state) > 2 || FEW_LESS(tails, 2, FEW_BITS)) && ((state) > 3 || FEW_LESS(tails, 3, FEW_BITS)))
/* The tables that are used */
#define FEW_NEXT_IS(next, state) ((next)[((state) << FEW_BITS) + PLACE_OF_REST(any_window, FEW_BITS)] == any_few[state][FEW_BITS])
#define FEW_CODE_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && CODE_IS(FEW_BITS, c, any_window, any_code, any_symbol))
#define FEW_CODE_IS(t) ((t)[PLACE_OF_REST(any_window, FEW_BITS)] == (any_code[FEW_BITS] ? any_code[FEW_BITS] << 8 | any_symbol[FEW_BITS] : 0))
#define FEW_FIRST_PLACE (PLACE_OF_REST(any_window, FEW_BITS) >> (FEW_BITS - FEW_DC_BITS))
#define FEW_FIRST_IS(t) ((t)[FEW_FIRST_PLACE] == (any_first_code >= 1 && any_first_code <= FEW_DC_BITS && any_first_size <= MOST_DC ? any_first_code + any_first_size : NO_LENGTH))

#ifdef CBMC
/* Like says_first_code(), for fewer bits. Proof: z3 */
static void
says_few_first(const Codes *c, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && n >= 1 && n <= FEW_DC_BITS && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - FEW_DC_BITS)) + (i << (FEW_DC_BITS - n))))
	writes()
	gives(!CHANGE_KNOWN(c) || any_window >> (FEW_BITS - FEW_DC_BITS) < at || any_window >> (FEW_BITS - FEW_DC_BITS) >= at + (1 << (FEW_DC_BITS - n)) ||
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

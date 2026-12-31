/* At each call compare the actual input, tables, shift and destination
 * with the part being read. In the fast path a pair or the remaining
 * single uses either the first group or the common group at the end. */
#pragma once

#define INITIAL_LAST(s) ((s)->part[(s)->parts - 1])
#define INITIAL_GROUPS(s, b, lumas) ((lumas) == (s)->part[0].blocks && (b)[0].dc_codes == (s)->part[0].dc && \
	(b)[1].dc_codes == INITIAL_LAST(s).dc && INITIAL_LAST(s).slot < 4 && \
	(b)[1].ac == shared[INITIAL_LAST(s).slot].ac && (b)[1].dc == shared[INITIAL_LAST(s).slot].dc)
#define INITIAL_COMMON(s, at, lumas) ((at) < (lumas) ? 0 : INITIAL_LAST(s).slot)
#define INITIAL_BOOK(s, at, lumas) ((at) < (lumas) ? (s)->part[0].dc : INITIAL_LAST(s).dc)
#define INITIAL_READ(input_, in_, values_, table_, codes_, low_) ((input_) == s->bits.bytes && (in_) == in && \
	(values_) == table_of[INITIAL_SOURCE].ac && (table_) == table_of[INITIAL_SOURCE].dc && \
	(codes_) == &s->codes[INITIAL_CODE] && (low_) == s->low)
#define INITIAL_ONE(input_, in_, values_, table_, codes_, low_) ({ \
	__CPROVER_assert(initial >= 0 && initial < s->parts && INITIAL_READ(input_, in_, values_, table_, codes_, low_), \
		"one initial coefficient uses the selected part"); \
	reported = first(input_, in_, values_, table_, codes_, low_); \
	initial++; \
	reported; \
})
#define INITIAL_TWO(input_, in_, pairs_, values_, table_, codes_, low_, out_) ({ \
	__CPROVER_assert(initial >= 0 && initial + 2 <= (initial < lumas ? lumas : parts) && \
		INITIAL_READ(input_, in_, values_, table_, codes_, low_) && (pairs_) == scan_pairs[INITIAL_SOURCE] && (out_) == out + initial, \
		"the pair uses the selected part and the next two places"); \
	first_two(input_, in_, pairs_, values_, table_, codes_, low_, out_); \
	initial += 2; \
})

#define INITIAL_SENT(use, scan_, in_, out_) ({ \
	__CPROVER_assert(!!s->mixed == (use) && (scan_) == s && (in_) == &in && sent == i && \
		(out_) == changes + sent * s->parts, "the next MCU begins just after the preceding differences"); \
	sent++; \
})

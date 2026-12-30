/* What the codes of a JPEG file say, for the proofs of ../../jpeg-bits.h.
 *
 * This is length() and value() in ../Spec/JpegPlaces.lean. There, a theorem says that they are
 * the codes of ITU-T T.81. test/readers/squares.mjs compares both texts. */
#pragma once

/* Any 16 bits that come next in a file, the length of the code that they begin with, and any
 * list of the first codes for each length */
#ifdef CBMC
anything(any_next);
anything(any_length);
extern int any_first[17];
#endif

/* Eight bytes at any address */
typedef struct {
	uint64_t v;
} __attribute__((packed, may_alias)) AnyLong;
#define LONG_AT(p) (((const AnyLong *) (p))->v)

/* For each length after the first one, with the one before it */
#define EACH_LONGER(F, c) (F(c, 2, 1) && F(c, 3, 2) && F(c, 4, 3) && F(c, 5, 4) && F(c, 6, 5) && F(c, 7, 6) && F(c, 8, 7) && \
	F(c, 9, 8) && F(c, 10, 9) && F(c, 11, 10) && F(c, 12, 11) && F(c, 13, 12) && F(c, 14, 13) && F(c, 15, 14) && F(c, 16, 15))

/* The rules for the numbers of codes. first() in Lean is any_first, and k counts the codes. */
#define NOT_ONLY_ONES(c, n) (any_first[n] + (c)->counts[n] < 1 << (n))
#define FIRST_IS(c, n, m) (any_first[n] == 2 * (any_first[m] + (c)->counts[m]) && NOT_ONLY_ONES(c, n))
#define ALL_CODES(c) ((c)->counts[1] + (c)->counts[2] + (c)->counts[3] + (c)->counts[4] + (c)->counts[5] + (c)->counts[6] + (c)->counts[7] + (c)->counts[8] + \
	(c)->counts[9] + (c)->counts[10] + (c)->counts[11] + (c)->counts[12] + (c)->counts[13] + (c)->counts[14] + (c)->counts[15] + (c)->counts[16])
#define VALID_COUNTS(c) (any_first[1] == 0 && NOT_ONLY_ONES(c, 1) && EACH_LONGER(FIRST_IS, c) && ALL_CODES(c) <= 256)

/* 16 bits that begin with a code of n bits are not below this. It's the first one, with zeros behind it. */
#define LOWEST_OF(c, n) ((n) > 1 ? (int) (c)->limit[(n) > 1 ? (n) - 1 : 1] : 0)
/* So many codes have n bits at most, and so many have fewer. */
#define NUMBER_AFTER(c, n) ((c)->offset[n] + ((c)->limit[n] >> (16 - (n))))
#define BEFORE_IT(c, n) ((n) > 1 ? NUMBER_AFTER(c, (n) > 1 ? (n) - 1 : 1) : 0u)
#define LIMIT_FIRST(c) ((c)->limit[1] == (c)->counts[1] << 15 && (c)->offset[1] == 0)
#define LIMIT_IS(c, n, m) ((c)->limit[n] == (c)->limit[m] + ((c)->counts[n] << (16 - (n))) && \
	(c)->offset[n] + ((c)->limit[m] >> (16 - (n))) == NUMBER_AFTER(c, m))
/* codes_ready() has found limit() and value() in Lean, and the code is valid. */
#define CODES_READY(c) (LIMIT_FIRST(c) && EACH_LONGER(LIMIT_IS, c) && NUMBER_AFTER(c, 16) <= 256)

/* length() and value() */
#define HAS_LENGTH(c, next, n) ((n) >= 1 && (n) <= 16 && (int) (next) >= LOWEST_OF(c, n) && (int) (next) < (int) (c)->limit[n])
#define HAS_NONE(c, next) ((int) (next) >= (int) (c)->limit[16])
#define SYMBOL_OF(c, next, n) ((c)->symbols[(uint8_t) ((c)->offset[n] + ((next) >> (16 - (n))))])
/* What the program for a square knows, see jpeg-squares.h */
static struct {
	int status;
	int at;                     /* The next bit is number at + 63 in memory, since bits count down there. */
	uint64_t window;            /* the next 64 bits */
	int k;                      /* the next level, in zigzag order */
	int length, symbol;         /* of the next code. It can be any one in the proofs about a single code. */
	int first, level;           /* the first level, and number any_level */
	int change;                 /* how much the first level differs from that of the square before */
	_Bool placed;               /* The place of level any_level was empty when the square began. */
	/* The codes that begin in the next bits, as any_code, any_symbol and any_sum */
	struct {
		int code[SKIP_BITS + 1], symbol[SKIP_BITS + 1];
		unsigned sum[SKIP_BITS + 1];
	} chain;
} said;
/* If the 64 bits begin with a code of this length */
#define SAID(c, bits) (CODES_READY(c) && HAS_LENGTH(c, (bits) >> 48, said.length))
#define SAID_SYMBOL(c, bits) SYMBOL_OF(c, (bits) >> 48, said.length)

/* extend() in Lean, and the bits that it takes, which follow a code with n bits */
#define EXTENDED(extra, size) ((extra) < 1 << (size) >> 1 ? (extra) - (1 << (size)) + 1 : (extra))
#define EXTRA(bits, n, size) ((int) ((size) ? (bits) << (n) >> (64 - ((size) ? (size) : 1)) : 0))

/* What each kind of entry has to be for a code with n bits */
#define DC_SAYS(symbol, n) ((symbol) > MOST_DC ? 0 : (unsigned) ((n) << 10 | (symbol) << 6 | ((n) + (symbol))))
#define ENTRY(value, step, drops) ((uint32_t) (value) << 16 | ((step) & 255) << 6 | (drops))
#define RUN_OF(symbol) ((symbol) >> 4)
#define SIZE_OF(symbol) ((symbol) & 15)
#define ENDS(symbol) (!SIZE_OF(symbol) && RUN_OF(symbol) < 15)
#define AC_SAYS(symbol, n, bits, shift) (ENDS(symbol) ? ENTRY(RUN_OF(symbol), STEP_END, n) : \
	ENTRY(EXTENDED(EXTRA(bits, n, SIZE_OF(symbol)), SIZE_OF(symbol)) * (1 << (shift)), -1 - RUN_OF(symbol), (n) + SIZE_OF(symbol)))
#define SKIP_SAYS(symbol, n) ((unsigned) ((ENDS(symbol) ? -STEP_END - 1 : RUN_OF(symbol)) << 6 | ((n) + SIZE_OF(symbol))))

/* What a table has to have for any_next, and in a loop, if it has all codes in front of `at` */
#define ANY_CODE(c) (CODES_READY(c) && HAS_LENGTH(c, any_next, any_length))
#define ANY_SYMBOL(c) SYMBOL_OF(c, any_next, any_length)
#define ANY_BITS ((uint64_t) (uint16_t) any_next << 48)
#define DC_ANY(c) (any_length <= DC_BITS ? DC_SAYS(ANY_SYMBOL(c), any_length) : 0)
#define DC_RIGHT(t, c) (!ANY_CODE(c) || (t)[any_next >> (16 - DC_BITS)] == DC_ANY(c))
/* Code i with n bits comes next, and its entries start at `at`. */
#define COMES_NEXT(c, n, i, k, at, bits) (!ready || ((k) == (uint8_t) (BEFORE_IT(c, n) + (i)) && (at) == (LOWEST_OF(c, n) >> (16 - (bits))) + ((i) << ((bits) - (n)))))
/* The same between two lengths. Both are for functions that know whether the codes are ready. */
#define LENGTH_NEXT(c, n, k, at, bits) (!ready || ((k) == (uint8_t) BEFORE_IT(c, n) && (at) == LOWEST_OF(c, n) >> (16 - (bits))))

/* An entry of the AC table with values. Too long codes, and those of a coefficient that doesn't fit in, lead to slower ways. */
#define AC_NONE ENTRY(0, STEP_SLOW, 0)
#define AC_ENTRY(symbol, n, bits, shift, runs, single) ((single) && SIZE_OF(symbol) > 1 ? AC_NONE : \
	(n) + SIZE_OF(symbol) > AC_BITS ? ENTRY((symbol) << 8 | (n), STEP_SLOW, 0) : \
	ENDS(symbol) ? ENTRY((runs) ? RUN_OF(symbol) : 0, STEP_END, n) : AC_SAYS(symbol, n, bits, shift))
#define AC_ANY(c, shift, runs, single) (any_length <= AC_BITS ? AC_ENTRY(ANY_SYMBOL(c), any_length, ANY_BITS, shift, runs, single) : AC_NONE)
#define AC_RIGHT(t, c, shift, runs, single) (!ANY_CODE(c) || (t)[any_next >> (16 - AC_BITS)] == AC_ANY(c, shift, runs, single))
/* The entry for any_next */
#define AC_PLACE ((uint16_t) any_next >> (16 - AC_BITS))

/* ---- Several codes at a time ---- */

/* Any bits for a lookup. For each number of the lowest of them: the code that they begin with, which
 * is 0 if there is none with so few bits, its symbol, and the sum of this and all following codes. */
#ifdef CBMC
anything(any_window);
extern int any_code[SKIP_BITS + 1], any_symbol[SKIP_BITS + 1];
extern unsigned any_sum[SKIP_BITS + 1];
extern const int anything_any_code, anything_any_symbol, anything_any_sum;
#endif
#define REST(window, r) ((window) & ((1 << (r)) - 1))
#define EACH_REST(F, ...) (F(1, __VA_ARGS__) && F(2, __VA_ARGS__) && F(3, __VA_ARGS__) && F(4, __VA_ARGS__) && F(5, __VA_ARGS__) && F(6, __VA_ARGS__) && \
	F(7, __VA_ARGS__) && F(8, __VA_ARGS__) && F(9, __VA_ARGS__) && F(10, __VA_ARGS__) && F(11, __VA_ARGS__) && F(12, __VA_ARGS__))
/* A code passes some levels, from bit 6 on, or 128 with an end, and drops some bits. */
#define ONE_SUM(symbol, n) ((unsigned) ((ENDS(symbol) ? -STEP_END : RUN_OF(symbol) + 1) << 6 | ((n) + SIZE_OF(symbol))))
#define LAST_CODE(symbol, n, r) (ENDS(symbol) || (n) + SIZE_OF(symbol) >= (r))
/* The bits that are left behind a code. Then nothing depends on them if there are none. */
#define LEFT(symbol, n, r) (LAST_CODE(symbol, n, r) ? 0 : (r) - (n) - SIZE_OF(symbol))
/* With the sum of the codes that follow. All of them together don't pass more than 64, except for an end. */
#define TOO_MANY(sum) (((sum) >> 6 & 127) > 64)
#define SUM_SAYS(symbol, n, r, more) (LAST_CODE(symbol, n, r) || TOO_MANY(ONE_SUM(symbol, n) + (more)) ? ONE_SUM(symbol, n) : ONE_SUM(symbol, n) + (more))
/* What a sum says: whether the block ends, and how many levels it passes */
#define SUM_ENDS(sum) ((int) ((sum) >> 13 & 1))
#define SUM_LEVELS(sum) ((int) ((sum) >> 6 & 127))
/* The last code begins in r bits, and is followed by up to 15 others. */
#define SUM_FITS(sum, r) ((int) ((sum) & 63) <= (r) + MOST_AC && SUM_LEVELS(sum) <= 64 && (sum) < 1 << 14)
/* The lowest r bits, with zeros behind them */
#define REST_NEXT(window, r) (REST(window, r) << (16 - (r)))
#define CHAIN_IS(r, c, window, code, symbol, sum) ((code)[r] == 0 ? REST_NEXT(window, r) >= (int) (c)->limit[r] && (sum)[r] == 0 : \
	(code)[r] <= (r) && HAS_LENGTH(c, REST_NEXT(window, r), (code)[r]) && (symbol)[r] == SYMBOL_OF(c, REST_NEXT(window, r), (code)[r]) && \
	(sum)[r] == SUM_SAYS((symbol)[r], (code)[r], r, (sum)[LEFT((symbol)[r], (code)[r], r)]) && SUM_FITS((sum)[r], r))
#define CHAINS(c, window, code, symbol, sum) (CODES_READY(c) && (window) >= 0 && (window) < 1 << SKIP_BITS && (sum)[0] == 0 && EACH_REST(CHAIN_IS, c, window, code, symbol, sum))
#define ANY_CHAIN(c) CHAINS(c, any_window, any_code, any_symbol, any_sum)
/* The bits behind the first of any codes */
#define ANY_LEFT(bits) (any_code[bits] ? LEFT(any_symbol[bits], any_code[bits], bits) : 0)
/* The same for only one number of bits. The table for them has this sum if a shorter one has that of the codes behind the first one. */
#define ANY_CHAIN_OF(c, bits) (CODES_READY(c) && any_window >= 0 && any_window < 1 << SKIP_BITS && any_sum[0] == 0 && \
	CHAIN_IS(bits, c, any_window, any_code, any_symbol, any_sum) && SUM_FITS(any_sum[ANY_LEFT(bits)], ANY_LEFT(bits)))
#define SHORTER_IS(r, t, bits) ((r) >= (bits) || ANY_LEFT(bits) != (r) || (t)[(1 << (r)) + REST(any_window, r)] == any_sum[r])
#define SHORTER_RIGHT(t, bits) ((ANY_LEFT(bits) || (t)[1] == 0) && EACH_REST(SHORTER_IS, t, bits))
/* The tables for less bits stay as they are, and they all have the right sums. */
#define SHORTER_STAYS(r, t, bits) ((r) >= (bits) || (t)[(1 << (r)) + REST(any_window, r)] == before((t)[(1 << (r)) + REST(any_window, r)]))
#define SHORTER_KNOWN(r, t, bits) ((r) >= (bits) || (t)[(1 << (r)) + REST(any_window, r)] == any_sum[r])
/* In the table itself, there is one less, and a long code passes nothing. */
#define SKIP_ENTRY(sum) (((sum) ? (sum) : -STEP_SLOW * PASSED_ONE) - PASSED_ONE)
#define SKIP_RIGHT(t, c) (!ANY_CHAIN(c) || (t)[any_window] == SKIP_ENTRY(any_sum[SKIP_BITS]))

#ifdef ANY_TABLES
/* For functions that change no table and only pass on that they are right. This can be any property of a table then. So what
 * is proven is true for the real one, too. */
_Bool __CPROVER_uninterpreted_codes_ready(const Codes *c);
_Bool __CPROVER_uninterpreted_dc_right(const uint16_t *t, const Codes *c);
_Bool __CPROVER_uninterpreted_ac_right(const uint32_t *t, const Codes *c, int shift, int runs, int single);
_Bool __CPROVER_uninterpreted_skip_right(const uint16_t *t, const Codes *c);
_Bool __CPROVER_uninterpreted_chains(const Codes *c, int window, const int *code);
#undef CODES_READY
#undef DC_RIGHT
#undef AC_RIGHT
#undef SKIP_RIGHT
#undef CHAINS
#define CODES_READY __CPROVER_uninterpreted_codes_ready
#define DC_RIGHT __CPROVER_uninterpreted_dc_right
#define AC_RIGHT __CPROVER_uninterpreted_ac_right
#define SKIP_RIGHT __CPROVER_uninterpreted_skip_right
#define CHAINS(c, window, code, symbol, sum) __CPROVER_uninterpreted_chains(c, window, code)
#endif

#ifdef CBMC
/* If any_window has one of the entries for code k, that is the code which it begins with. Proof: z3 */
static void
says_any_code(const Codes *c, int bits, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && bits >= 1 && bits <= SKIP_BITS && n >= 1 && n <= bits && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - bits)) + (i << (bits - n))))
	writes()
	gives(!ANY_CHAIN_OF(c, bits) || REST(any_window, bits) < at || REST(any_window, bits) >= at + (1 << (bits - n)) ||
		(any_code[bits] == n && any_symbol[bits] == c->symbols[k]))
)
{
	(void) c;
	(void) bits;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
#endif

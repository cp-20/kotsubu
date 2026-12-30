/* What a square of a JPEG file has to be, for the proofs of ../../jpeg-reader.c.
 *
 * says_first() and says_step() are begin() and step() in ../Spec/JpegPlaces.lean, line by line.
 * There, a theorem says that they give the levels of ITU-T T.81. The reader calls them for each
 * code. The compiler doesn't see that, and nothing else changes these variables.
 * test/readers/squares.mjs compares both programs. */
#pragma once

enum { SQUARE_RUNNING, SQUARE_COMPLETE, SQUARE_WRONG };
#define SAID_RUNNING (said.status == SQUARE_RUNNING)
#define SAID_STATUS (said.status >= SQUARE_RUNNING && said.status <= SQUARE_WRONG)
/* This is true, unless the file breaks a rule. */
#define KNOWN(...) (said.status == SQUARE_WRONG || (__VA_ARGS__))
/* What was true before is still known then: after a broken rule, nothing is right again. `was`: before or entered */
#define WRONG_STAYS(was) (was(said.status) != SQUARE_WRONG || said.status == SQUARE_WRONG)
/* What a step changes, and all codes at once */
#define SAID_STEPS said.status, said.at, said.window, said.k, said.symbol, said.level, said.length
#define SAID_SKIPS SAID_STEPS, said.chain

/* Any level behind the first one */
anything(any_level);
#include "jpeg-waves.h"
#include "jpeg-walk.h"
/* any_wave is the one that has this level in the file. There is one for each level. */
#define THE_WAVE (any_level >= 1 && any_wave >= 1 && any_wave < 64 && jpeg_waves[any_wave >= 1 && any_wave < 64 ? any_wave : 0] == any_level)
/* The level is where a block with 1 << scale rows has its wave, if it has that. */
#define LEVEL_PLACED(block, scale) (!said.placed || !THE_WAVE || !WAVE_AT(1 << (scale), any_wave) || \
	*(const int16_t *) ((const uint8_t *) (block) + WAVE_AT(1 << (scale), any_wave)) == said.level)

/* 64 bits from this number on. Most proofs take them from an endless table with any content. So they are true for
 * the real ones, too, since nothing here changes these bytes. */
#if defined(CBMC) && !defined(KNOWN_BYTES)
extern uint64_t any_windows[__CPROVER_constant_infinity_uint];
#define WINDOW(bytes, at) any_windows[at]
#else
#define WINDOW(bytes, at) (LONG_AT((bytes) + ((at) >> 3)) >> ((at) & 7) | (uint64_t) (bytes)[((at) >> 3) + 8] << 56 << (8 - ((at) & 7)))
#endif
/* What a reader may do with it */
#define SAID_INSIDE(bytes) (said.at >= 0 && said.at <= 8 * INPUT_TOP + 63 && said.window == WINDOW(bytes, said.at))

/* These bits are gone. Proof: known-bytes; tables */
static void
says_drop(const uint8_t *bytes, int n)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && SAID_INSIDE(bytes) && n >= 0 && n <= 32 && n <= said.at)
	writes(said.at, said.window)
	gives(said.at == before(said.at) - n && SAID_INSIDE(bytes))
	gives(said.window >> n == before(said.window) << n >> n)
)
{
	said.at -= n;
	said.window = WINDOW(bytes, said.at);
}

/* The eight bytes from here on have the next bits, and `count` bits behind these are used.
 * Proof: known-bytes; tables */
static void
says_bytes(const uint8_t *bytes, const uint8_t *from, int count)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && SAID_INSIDE(bytes) && within(bytes, from, bytes + INPUT_TOP))
	needs(count >= 0 && count <= 63 && said.at == 8 * (int) (from - bytes) + count)
	writes()
	gives(LONG_AT(from) >> count == said.window << count >> count)
)
{
	(void) bytes;
	(void) from;
	(void) count;
}

/* Find the next code. */
#define LENGTH_OF(c, next) ( \
	(next) < (c)->limit[1] ? 1 : (next) < (c)->limit[2] ? 2 : (next) < (c)->limit[3] ? 3 : (next) < (c)->limit[4] ? 4 : \
	(next) < (c)->limit[5] ? 5 : (next) < (c)->limit[6] ? 6 : (next) < (c)->limit[7] ? 7 : (next) < (c)->limit[8] ? 8 : \
	(next) < (c)->limit[9] ? 9 : (next) < (c)->limit[10] ? 10 : (next) < (c)->limit[11] ? 11 : (next) < (c)->limit[12] ? 12 : \
	(next) < (c)->limit[13] ? 13 : (next) < (c)->limit[14] ? 14 : (next) < (c)->limit[15] ? 15 : (next) < (c)->limit[16] ? 16 : 17)
static void
says_code(const Codes *c)
PROMISE(
	needs(object(c, sizeof(*c)) && CODES_READY(c))
	writes(said.length, said.symbol)
	gives(said.length == 17 || (SAID(c, said.window) && said.symbol == SAID_SYMBOL(c, said.window)))
	gives(said.length >= 1 && said.length <= 17 && said.symbol >= 0 && said.symbol <= 255)
)
{
	const uint32_t next = said.window >> 48;
	said.length = LENGTH_OF(c, next);
	said.symbol = said.length > 16 ? 0 : SYMBOL_OF(c, next, said.length);
}

/* The lines of the program are macros, because the one next to the lanes has other bytes, see lane-squares.h. drop(n): these bits are gone. */
#define SQUARE_FIRST(drop, before) \
	const int n = said.length, size = said.symbol; \
	said.status = n == 17 || size > 11 ? SQUARE_WRONG : SQUARE_RUNNING; \
	said.k = 1; \
	said.level = 0; \
	if (said.status != SQUARE_RUNNING) \
		return; \
	const int extra = EXTRA(said.window, n, size); \
	said.first = (uint32_t) before + EXTENDED(extra, size); \
	drop(n + size);
static void
says_first(const uint8_t *bytes, int before)
{
#define DROP(n) says_drop(bytes, n)
	SQUARE_FIRST(DROP, before)
#undef DROP
}

#define SQUARE_STEP(drop) \
	if (said.status != SQUARE_RUNNING) \
		return; \
	const int n = said.length, run = said.symbol / 16, size = said.symbol % 16, k = said.k + run + 1; \
	if (n == 17) \
		said.status = SQUARE_WRONG; \
	else if (!size && run < 15) { \
		said.status = run ? SQUARE_WRONG : SQUARE_COMPLETE; \
		drop(n); \
	} else if (k > 64 || (!size && k == 64) || size > 10) \
		said.status = SQUARE_WRONG; \
	else { \
		const int extra = EXTRA(said.window, n, size); \
		said.status = k == 64 ? SQUARE_COMPLETE : SQUARE_RUNNING; \
		said.k = k; \
		if (size && k - 1 == any_level) \
			said.level = EXTENDED(extra, size); \
		drop(n + size); \
	}
static void
says_step(const uint8_t *bytes)
{
#define DROP(n) says_drop(bytes, n)
	SQUARE_STEP(DROP)
#undef DROP
}

/* ---- What the tables have for the next code ---- */

#define SAID_CODE(c) (CODES_READY(c) && (said.length == 17 || (SAID(c, said.window) && said.symbol == SAID_SYMBOL(c, said.window))))

/* What is right for any code is right for the next one. Proof: choose */
static void
says_dc_entry(const uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << DC_BITS) && object(c, sizeof(*c)) && SAID_CODE(c) && DC_RIGHT(t, c))
	needs(choose(any_next, said.window >> 48) && choose(any_length, said.length))
	writes()
	gives(said.length == 17 || t[said.window >> (64 - DC_BITS)] == (said.length <= DC_BITS ? DC_SAYS(said.symbol, said.length) : 0))
)
{
	(void) t;
	(void) c;
}

/* The same for the others. Proof: choose */
static void
says_ac_entry(const uint32_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << AC_BITS) && object(c, sizeof(*c)) && SAID_CODE(c) && AC_RIGHT(t, c, 0, 0, 0))
	needs(choose(any_next, said.window >> 48) && choose(any_length, said.length))
	writes()
	gives(said.length == 17 || t[said.window >> (64 - AC_BITS)] == (said.length <= AC_BITS ? AC_ENTRY(said.symbol, said.length, said.window, 0, 0, 0) : AC_NONE))
)
{
	(void) t;
	(void) c;
}

/* ---- Several codes at a time ---- */

#define SAID_WINDOW ((int) (said.window >> (64 - SKIP_BITS)))
#define SAID_CHAIN(c) CHAINS(c, SAID_WINDOW, said.chain.code, said.chain.symbol, said.chain.sum)
#define CHAIN_WAS(m, c, window) (m >= r || CHAIN_IS(m, c, window, said.chain.code, said.chain.symbol, said.chain.sum))

static void
says_chain(const Codes *c)
PROMISE(
	needs(object(c, sizeof(*c)) && CODES_READY(c))
	writes(said.chain)
	gives(SAID_CHAIN(c))
)
{
	const int window = SAID_WINDOW;
	said.chain.sum[0] = 0;
	for (int r = 1; r <= SKIP_BITS; r++)
	LOOP(
		writes(r, said.chain)
		keeps(r >= 1 && r <= SKIP_BITS + 1 && said.chain.sum[0] == 0 && EACH_REST(CHAIN_WAS, c, window))
		lessens(SKIP_BITS + 1 - r)
	)
	{
		const int next = REST_NEXT(window, r), n = LENGTH_OF(c, next);
		said.chain.code[r] = said.chain.symbol[r] = said.chain.sum[r] = 0;
		if (n <= r) {
			const int symbol = SYMBOL_OF(c, next, n);
			const unsigned more = said.chain.sum[LEFT(symbol, n, r)];
			said.chain.code[r] = n;
			said.chain.symbol[r] = symbol;
			said.chain.sum[r] = SUM_SAYS(symbol, n, r, more);
		}
	}
}

/* What is right for any window is right for the next one. Proof: choose; no-tables */
#define CHOOSE_REST(r, any, said) choose(any[r], (said)[r])
static void
says_skip_entry(const uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << SKIP_BITS) && object(c, sizeof(*c)) && SAID_CHAIN(c) && SKIP_RIGHT(t, c))
	needs(choose(any_window, SAID_WINDOW) && choose(any_sum[0], 0))
	needs(EACH_REST(CHOOSE_REST, any_code, said.chain.code) && EACH_REST(CHOOSE_REST, any_symbol, said.chain.symbol) && EACH_REST(CHOOSE_REST, any_sum, said.chain.sum))
	writes()
	gives(t[SAID_WINDOW] == SKIP_ENTRY(said.chain.sum[SKIP_BITS]))
)
{
	(void) t;
	(void) c;
}

/* The sum of all these codes */
#define SAID_ALL said.chain.sum[SKIP_BITS]
/* The program can take a step. */
#define SAID_READY(bytes) (SAID_GOING(bytes) && said.at >= 63)
#define SAID_GOING(bytes) (SAID_RUNNING && SAID_INSIDE(bytes) && said.k >= 1 && said.k <= 63 && (any_level < said.k || !said.level))
/* So many bits are gone. */
#define SAID_GONE(bytes, bits) (SAID_INSIDE(bytes) && said.at == before(said.at) - (int) (bits) && \
	said.window >> (bits) == before(said.window) << (bits) >> (bits))
/* The next bits are the lowest r bits of a window. */
#define SAID_REST(all, r) (said.window >> 1 >> (63 - (r)) == (unsigned) REST(all, r))
/* What is left behind the first code for r bits */
#define SAID_BEHIND(r) LEFT(said.chain.symbol[r], said.chain.code[r], r)

/* What the bits are from here on, after `gone` bits behind this place. Proof: known-bytes; tables */
static void
says_behind(const uint8_t *bytes, int at, uint64_t window, int gone)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && at >= 0 && at <= 8 * INPUT_TOP + 63 && gone >= 0 && gone <= 32)
	needs(SAID_INSIDE(bytes) && said.at == at - gone && window == WINDOW(bytes, at))
	writes()
	gives(said.window >> gone == window << gone >> gone)
	gives(gone > SKIP_BITS || SAID_REST((int) (window >> (64 - SKIP_BITS)), SKIP_BITS - gone))
)
{
	(void) bytes;
	(void) at;
	(void) window;
	(void) gone;
}

/* The code at the start of the lowest r bits. Proof: z3 */
static void
says_next(const uint8_t *bytes, const Codes *c, int window, int r)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(c, sizeof(*c)) && SAID_GOING(bytes) && said.at >= MOST_CODE + MOST_AC && r >= 1 && r <= SKIP_BITS)
	needs(CHAINS(c, window, said.chain.code, said.chain.symbol, said.chain.sum))
	needs(said.chain.sum[r] && SAID_REST(window, r))
	writes(SAID_STEPS)
	gives(said.chain.code[r] >= 1 && said.chain.code[r] <= r && said.chain.symbol[r] >= 0 && said.chain.symbol[r] <= 255 && SUM_FITS(said.chain.sum[r], r) && SUM_FITS(said.chain.sum[SAID_BEHIND(r)], SAID_BEHIND(r)))
	gives(!said.chain.sum[SAID_BEHIND(r)] || said.chain.sum[SAID_BEHIND(r)] >= PASSED_ONE)
	gives(said.chain.sum[r] == SUM_SAYS(said.chain.symbol[r], said.chain.code[r], r, said.chain.sum[SAID_BEHIND(r)]))
	gives(SAID_STATUS && KNOWN(SAID_GONE(bytes, said.chain.code[r] + SIZE_OF(said.chain.symbol[r]))))
	gives(KNOWN(ENDS(said.chain.symbol[r]) ? said.status == SQUARE_COMPLETE && said.k == before(said.k) :
		said.k == before(said.k) + RUN_OF(said.chain.symbol[r]) + 1 && said.k <= 64 && said.status == (said.k == 64 ? SQUARE_COMPLETE : SQUARE_RUNNING)))
	gives((said.level == before(said.level) || any_level >= before(said.k)) && (any_level < said.k || !said.level))
)
{
	(void) window;
	(void) r;
	says_code(c);
	says_step(bytes);
}

/* These codes come one after the other, if they don't lead behind the end of the square.
 * Proof: any-tables; z3 */
static void
says_codes(const uint8_t *bytes, const Codes *c, int window)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(c, sizeof(*c)))
	needs(CHAINS(c, window, said.chain.code, said.chain.symbol, said.chain.sum))
	needs(window == SAID_WINDOW && SAID_READY(bytes) && !said.chain.sum[0] && SAID_ALL && SUM_FITS(SAID_ALL, SKIP_BITS) && SUM_LEVELS(SAID_ALL) + SUM_ENDS(SAID_ALL) <= 64 - said.k)
	writes(SAID_STEPS)
	gives(KNOWN(SAID_INSIDE(bytes)))
	gives(KNOWN(said.at == before(said.at) - (int) (SAID_ALL & 63)))
	gives(KNOWN((SUM_ENDS(SAID_ALL) ? said.status == SQUARE_COMPLETE && said.k >= 1 && said.k <= 64 : said.k == before(said.k) + SUM_LEVELS(SAID_ALL) &&
		said.status == (said.k == 64 ? SQUARE_COMPLETE : SQUARE_RUNNING))))
	gives(SAID_STATUS && (said.level == before(said.level) || any_level >= before(said.k)) && (any_level < said.k || !said.level))
	gives(KNOWN(said.window >> (SAID_ALL & 63) == before(said.window) << (SAID_ALL & 63) >> (SAID_ALL & 63)))
)
{
	const int at = said.at;
	known(int, k, said.k);
	known(int, level, said.level);
	const uint64_t next = said.window;
	int r = SKIP_BITS;
	while (said.status == SQUARE_RUNNING && r > 0 && said.chain.sum[r])
	LOOP(
		writes(r, SAID_STEPS)
		keeps(r >= 0 && r <= SKIP_BITS && SAID_STATUS && (said.level == level || any_level >= k) && (any_level < said.k || !said.level))
		keeps(KNOWN(at - said.at >= 0 && at - said.at <= SKIP_BITS + MOST_AC && SAID_INSIDE(bytes)))
		keeps(KNOWN(said.status == SQUARE_COMPLETE || !r || at - said.at == SKIP_BITS - r))
		keeps(KNOWN(at - said.at == (int) (SAID_ALL & 63) - (SAID_RUNNING ? (int) (said.chain.sum[r] & 63) : 0) && SUM_FITS(said.chain.sum[r], r)))
		keeps(KNOWN(SAID_RUNNING ? said.k >= k && said.k <= 63 && said.k - k == SUM_LEVELS(SAID_ALL) - SUM_LEVELS(said.chain.sum[r]) &&
			SUM_ENDS(SAID_ALL) == SUM_ENDS(said.chain.sum[r]) : SUM_ENDS(SAID_ALL) ? said.k >= k && said.k <= 63 : said.k == 64 && said.k - k == SUM_LEVELS(SAID_ALL)))
		lessens(r)
	)
	{
		says_behind(bytes, at, next, at - said.at);
		says_next(bytes, c, window, r);
		const int n = said.chain.code[r], symbol = said.chain.symbol[r];
		r = said.chain.sum[r] == ONE_SUM(symbol, n) ? 0 : LEFT(symbol, n, r);
	}
	if (said.status != SQUARE_WRONG)
		says_behind(bytes, at, next, at - said.at);
}

/* ---- For the reader ---- */

/* Each of these does what the program does for one look-up of the reader, and tells it with the entry e that the
 * reader finds. So the proofs of its loops don't have to look into codes and tables. */
#define SAID_SAME (SAID_RUNNING && said.at == before(said.at) && said.window == before(said.window) && said.k == before(said.k) && said.level == before(said.level))
/* This was one code, whose entry in a table with values is e. */
#define SAID_COUNTS(e) (STEP_OF(e) == STEP_END ? said.status == SQUARE_COMPLETE && said.k == before(said.k) : \
	said.k == before(said.k) - STEP_OF(e) && said.k <= 64 && said.status == (said.k == 64 ? SQUARE_COMPLETE : SQUARE_RUNNING))
#define SAID_PUTS(e) (said.level == (STEP_OF(e) != STEP_END && any_level == said.k - 1 ? VALUE_OF(e) : before(said.level)))
#define SAID_ONE(bytes, e) (SAID_GONE(bytes, (e) & 63) && SAID_COUNTS(e) && SAID_PUTS(e))
/* If the first entry for it was e, its upper half can have the symbol and the length. */
#define HINT_RIGHT(c, window, e) (!((e) >> 16 & 15) || \
	(HAS_LENGTH(c, (window) >> 48, (int) ((e) >> 16 & 15)) && (int) ((e) >> 24) == SYMBOL_OF(c, (window) >> 48, (int) ((e) >> 16 & 15))))
/* Entry e has several codes without values. After them, so many levels are left, or it was an end. */
#define SAID_LEFT(e) (64 - before(said.k) - (int) PASSED(e))
#define SAID_FITS(e) (SAID_LEFT(e) >= 0 || (SAID_LEFT(e) < STEP_SLOW && SAID_LEFT(e) > STEP_END))
#define SAID_REACHES(e) (SAID_LEFT(e) > 0 ? SAID_RUNNING && said.k == 64 - SAID_LEFT(e) : said.status == SQUARE_COMPLETE && said.k >= 1 && said.k <= 64)
#define SAID_SOME(bytes, e) (SAID_GONE(bytes, (e) & 63) && SAID_REACHES(e))
#define SAID_LEVEL_STAYS (said.level == before(said.level) || any_level >= before(said.k))

/* The first level: `before_it` is that of the square before. */
static void
says_dc(const uint8_t *bytes, const uint16_t *t, const Codes *c, int before_it)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(t, sizeof(*t) << DC_BITS) && object(c, sizeof(*c)))
	needs(SAID_RUNNING && SAID_INSIDE(bytes) && said.at >= 63 && CODES_READY(c) && DC_RIGHT(t, c))
	writes(SAID_STEPS, said.first, said.change)
	gives(SAID_STATUS && KNOWN(SAID_RUNNING && said.k == 1 && !said.level && SAID(c, before(said.window)) &&
		said.symbol == SAID_SYMBOL(c, before(said.window)) && said.symbol <= MOST_DC && SAID_GONE(bytes, said.length + said.symbol)))
	gives(KNOWN((uint32_t) said.first == (uint32_t) before_it + said.change && said.change == EXTENDED(EXTRA(before(said.window), said.length, said.symbol), said.symbol)))
	gives(KNOWN(t[before(said.window) >> (64 - DC_BITS)] == (said.length <= DC_BITS ? DC_SAYS(said.symbol, said.length) : 0)))
)
{
	says_code(c);
	says_dc_entry(t, c);
	says_first(bytes, before_it);
	said.change = (uint32_t) said.first - (uint32_t) before_it;
}

/* One of the others, if its code is in the table */
static void
says_ac(const uint8_t *bytes, const uint32_t *t, const Codes *c)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(t, sizeof(*t) << AC_BITS) && object(c, sizeof(*c)))
	needs(SAID_READY(bytes) && CODES_READY(c) && AC_RIGHT(t, c, 0, 0, 0))
	writes(SAID_STEPS)
	gives(SAID_STATUS && KNOWN((t[before(said.window) >> (64 - AC_BITS)] & 63) <= AC_BITS))
	gives(KNOWN(t[before(said.window) >> (64 - AC_BITS)] & 63 ? SAID_ONE(bytes, t[before(said.window) >> (64 - AC_BITS)]) : SAID_SAME))
	gives(KNOWN(t[before(said.window) >> (64 - AC_BITS)] & 63 || (STEP_OF(t[before(said.window) >> (64 - AC_BITS)]) == STEP_SLOW &&
		HINT_RIGHT(c, before(said.window), t[before(said.window) >> (64 - AC_BITS)]))))
)
{
	says_code(c);
	says_ac_entry(t, c);
	if (said.length == 17)
		said.status = SQUARE_WRONG;
	else if (t[said.window >> (64 - AC_BITS)] & 63)
		says_step(bytes);
}

/* As many as are in the table without values, if they fit in */
static void
says_skip(const uint8_t *bytes, const uint16_t *t, const Codes *c)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(t, sizeof(*t) << SKIP_BITS) && object(c, sizeof(*c)))
	needs(SAID_READY(bytes) && CODES_READY(c) && SKIP_RIGHT(t, c))
	writes(SAID_SKIPS)
	gives(t[before(said.window) >> (64 - SKIP_BITS)] <= 0x3fff && (t[before(said.window) >> (64 - SKIP_BITS)] & 63) <= SKIP_BITS + MOST_AC &&
		SAID_LEFT(t[before(said.window) >> (64 - SKIP_BITS)]) != STEP_SLOW)
	gives(SAID_FITS(t[before(said.window) >> (64 - SKIP_BITS)]) ? KNOWN(SAID_SOME(bytes, t[before(said.window) >> (64 - SKIP_BITS)])) : SAID_SAME)
	gives(SAID_STATUS && SAID_LEVEL_STAYS && (any_level < said.k || !said.level))
)
{
	says_chain(c);
	says_skip_entry(t, c);
	if (SAID_ALL && SUM_LEVELS(SAID_ALL) + SUM_ENDS(SAID_ALL) <= 64 - said.k)
		says_codes(bytes, c, SAID_WINDOW);
}

/* One code. single_step() finds this entry for it. */
static void
says_single(const uint8_t *bytes, const Codes *c)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(c, sizeof(*c)) && SAID_READY(bytes) && CODES_READY(c))
	writes(SAID_STEPS)
	gives(KNOWN(SAID(c, before(said.window)) && said.symbol == SAID_SYMBOL(c, before(said.window)) &&
		SAID_FITS(SKIP_SAYS(said.symbol, said.length)) && SAID_SOME(bytes, SKIP_SAYS(said.symbol, said.length))))
	gives(SAID_STATUS && SAID_LEVEL_STAYS && (any_level < said.k || !said.level))
)
{
	says_code(c);
	says_step(bytes);
}

/* A square begins at this place. */
static void
says_square_at(const uint8_t *bytes, int at)
{
	(void) bytes;
	said.at = at;
	said.window = WINDOW(bytes, at);
}

/* In promises: the reader is at the same bit. It has at least as many of the next ones as it counts, with zeros behind them. */
#define SAME_PLACE(bytes, in) (said.at == POSITION(bytes, (in)->at, (in)->count))
#define SAME_FIRST_BITS(in) (!(((in)->bits ^ said.window) >> 1 >> (63 - ((in)->count & 63))))
#define SAME_LAST_BITS(in) (!((in)->bits & ~said.window))

/* The first bit of the next square is where the last one ended. In memory, bits count down, and those of
 * the scan count up. This sum of both only changes when the reader gets more bytes. */
static uint64_t said_top;
#define WALK_THERE(bytes) (SAID_INSIDE(bytes) && said_walk.bit + (uint64_t) said.at == said_top)

static void
says_walk_begins(const uint8_t *bytes, int clear)
{
	(void) bytes;
	said.status = said_walk.status == WALK_WRONG ? SQUARE_WRONG : SQUARE_RUNNING;
	/* Check the final value even when the decoder leaves a zero in place. */
	said.placed = clear;
	if (said.status == SQUARE_WRONG)
		return;
	said.at = said_top - said_walk.bit;
	said.window = WINDOW(bytes, said.at);
}

/* The square ends here. It belongs to this component. */
static void
says_walk_ends(int parts, unsigned component)
{
	if (said.status == SQUARE_WRONG)
		said_walk.status = WALK_WRONG;
	jpeg_says_next(parts, component, said_top - (uint64_t) said.at, said.change);
}
/* No proof has the promises that a scan needs. */
static void
says_no_walk(void)
{
	said_walk.status = WALK_WRONG;
	said_walk.lost = 1;
}
#define SAYS_NO_WALK() says_no_walk()
#ifdef SCAN_SAYS
/* The bits that the reader has loaded already */
#define REGISTER_AT(b) (8 * (b)->at + (int) ((b)->count & 63))
#define REGISTER_RIGHT(b) (!(((b)->bits ^ WINDOW((b)->bytes, REGISTER_AT(b))) >> 1 >> (63 - ((b)->count & 63))) && !((b)->bits & ~WINDOW((b)->bytes, REGISTER_AT(b))))
/* So many bits are left. */
#define REGISTER_LEFT(b) (((b)->at + 8 - (b)->end) * 8 + (int) ((b)->count & 63))
#define WALK_BEFORE(b) SCAN_KNOWN(said_walk.bit + (uint64_t) (int64_t) REGISTER_LEFT(b) == 8 * (uint64_t) said_scan.passed)

/* The proof of read_scan_row() only passes on that these bits and all bytes are right, see CLOSED() in contracts.h. */
#ifdef CLOSED_TABLES
static _Bool register_says, bytes_say;
#endif
#define REGISTER_SAID(b) CLOSED(register_says, REGISTER_RIGHT(b))
#define BYTES_SAID(bytes, end) CLOSED(bytes_say, SCAN_HOLDS(bytes, end, INPUT_ROOM, said_scan.first, 0))

/* The next bit is where the program for the blocks has stopped. Proof: known-bytes; tables */
static void
says_register(const Bits *b)
PROMISE(
	needs(object(b, sizeof(*b)) && object(b->bytes, INPUT_ROOM) && b->at >= 0 && b->at <= INPUT_TOP)
	needs(WALK_STATUS && WALK_KNOWN(WALK_THERE(b->bytes) && said.at == REGISTER_AT(b) && SAME_FIRST_BITS(b) && SAME_LAST_BITS(b)))
	writes()
	gives(WALK_KNOWN(REGISTER_SAID(b)))
)
{
	(void) b;
}

/* The reader may have more bytes than before. The next bit is still the same, but maybe at another place in memory.
 * Proof: known-bytes; tables */
static void
says_walk_here(const Bits *b)
PROMISE(
	needs(object(b, sizeof(*b)) && object(b->bytes, INPUT_ROOM) && b->at >= 0 && b->at <= INPUT_TOP && b->end >= 0 && b->end <= INPUT_ROOM)
	needs(WALK_STATUS && WALK_KNOWN(REGISTER_SAID(b)) && WALK_KNOWN(WALK_BEFORE(b)))
	writes(said.at, said.window, said_top)
	gives(WALK_KNOWN(WALK_THERE(b->bytes) && said.at == REGISTER_AT(b) && SAME_FIRST_BITS(b) && SAME_LAST_BITS(b)))
)
{
	if (said_walk.status == WALK_WRONG)
		return;
	__CPROVER_assert(WALK_BEFORE(b), "so many bits of the scan are left behind the next one");
	said.at = REGISTER_AT(b);
	said.window = WINDOW(b->bytes, said.at);
	said_top = said_walk.bit + (uint64_t) said.at;
}
/* Neither program follows this scan. It doesn't matter where they were. */
static void
says_lost(const uint8_t *bytes, int end)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && end >= 0 && end <= INPUT_ROOM)
	writes(said_scan, said_walk.status, said_walk.lost ALSO(register_says) ALSO(bytes_say))
	gives(said_walk.status == WALK_WRONG && said_walk.lost && said_scan.status == SCAN_WRONG && SCAN_NUMBERS(0) && BYTES_SAID(bytes, end))
)
{
	(void) bytes, (void) end;
	jpeg_says_scan(0);
	jpeg_says_lost();
	says_no_walk();
}
#define SAYS_LOST(s) says_lost((s)->bits.bytes, (s)->bits.end)
static void
says_broken(const uint8_t *bytes, int end)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && end >= 0 && end <= INPUT_ROOM)
	writes(said_scan.status, said_walk.status ALSO(register_says) ALSO(bytes_say))
	gives(said_walk.status == WALK_WRONG && said_scan.status == SCAN_WRONG && BYTES_SAID(bytes, end))
)
{
	(void) bytes, (void) end;
	said_walk.status = WALK_WRONG;
	jpeg_says_lost();
}
/* The reader stops, or goes on where no block is any more. ../Spec/JpegBroken.lean proves that a valid file has no such place. */
#define SAYS_BROKEN(s, holds) do { \
		__CPROVER_assert(said_walk.status == WALK_WRONG || said_scan.status == SCAN_WRONG || (holds), "the file breaks a rule"); \
		says_broken((s)->bits.bytes, (s)->bits.end); \
	} while (0)
/* All MCUs up to the next marker have been read. */
#define WALK_AT_END(s) (!said_walk.part && (((s)->interval && said_walk.done == (s)->interval) || said_walk.y == (s)->down))
/* The blocks have more bits than the segment. The proofs know this number of bits only modulo 2^64. But no file is so large that it could overflow, */
#define BROKEN_BITS (said_scan.status == SCAN_MARKER && said_walk.bit - 8 * (uint64_t) said_scan.passed - 1 < (uint64_t) 1 << 31)
/* or the segment has more bytes than the blocks, */
#define BROKEN_REST(s) (WALK_AT_END(s) && 8 * (uint64_t) said_scan.passed - said_walk.bit - 8 < (uint64_t) 1 << 31)
/* or there are more MCUs, but no restart marker, */
#define BROKEN_MARKER(s, img) (WALK_AT_END(s) && said_walk.y < (s)->down && said_walk.x < (s)->across && said_scan.status == SCAN_MARKER && ((img)->src[said_scan.at] & 0xf8) != 0xd0)
/* or the file ends without any marker. */
#define BROKEN_FILE(img) (said_scan.status == SCAN_READING && SCAN_ONLY_FF((img)->src, said_scan.at, (img)->len))
#define SAYS_ROW(s) do { \
		if ((s)->coding) SAYS_LOST(s); \
		else says_walk_here(&(s)->bits); \
	} while (0)
#define SAYS_REGISTER(s) says_register(&(s)->bits)
#define SAYS_RESTART(s, img) do { jpeg_says_segment((img)->src, (img)->len); jpeg_says_restart((s)->interval, 8 * (uint64_t) said_scan.passed); } while (0)
#else
#define SAYS_BROKEN(s, holds) ((void) 0)
#define SAYS_LOST(s) ((void) 0)
#define SAYS_ROW(s) says_no_walk()
#define SAYS_REGISTER(s) ((void) 0)
#define SAYS_RESTART(s, img) says_no_walk()
#endif
#define SAYS_ROW_END(s) jpeg_says_row_end((s)->across)
#ifdef CBMC
#define SAYS_BLOCK_BEGINS(bytes, clear) says_walk_begins(bytes, clear)
#else
#define SAYS_BLOCK_BEGINS(bytes, clear) says_walk_begins(bytes, 0)
#endif
#define SAYS_BLOCK_ENDS(s) says_walk_ends((s)->parts, (s)->part[said_walk.part >= 0 && said_walk.part < (s)->parts ? said_walk.part : 0].component)
/* No proof has the promises that a square needs. */
static void
says_nothing(void)
{
	said.status = SQUARE_WRONG;
}
#define SAYS_NOTHING() says_nothing()
#define SAYS_REFILL(bytes, in) do { remember((in)->at, bytes); if (SAID_RUNNING) says_bytes(bytes, (in)->at, (in)->count & 63); } while (0)
#define SAYS_DC(bytes, t, c, before_it) do { if (SAID_RUNNING) says_dc(bytes, t, c, before_it); } while (0)
#define SAYS_AC(bytes, t, c) do { if (SAID_RUNNING) says_ac(bytes, t, c); } while (0)
#define SAYS_SKIP(bytes, t, c) do { if (SAID_RUNNING) says_skip(bytes, t, c); } while (0)
#define SAYS_SINGLE(bytes, c) do { if (SAID_RUNNING) says_single(bytes, c); } while (0)
/* behind_table() needs both. */
#define SAYS_CODE(c) do { if (SAID_RUNNING) says_code(c); } while (0)
#define SAYS_STEP(bytes) says_step(bytes)

#define SAME_BITS(bytes, in) (SAID_INSIDE(bytes) && SAME_PLACE(bytes, in) && SAME_FIRST_BITS(in) && SAME_LAST_BITS(in))
/* Four promises. For the solver, one at a time is much easier. */
#define EACH_SAME(clause, bytes, in) clause(KNOWN(SAID_INSIDE(bytes))) clause(KNOWN(SAME_PLACE(bytes, in))) clause(KNOWN(SAME_FIRST_BITS(in))) clause(KNOWN(SAME_LAST_BITS(in)))
/* The same after the reader has dropped the bits of entry e. If `if_so` is false, nothing is known. */
#define SAME_AFTER(clause, if_so, bytes, in, e) clause(KNOWN(!(if_so) || SAID_INSIDE(bytes))) \
	clause(KNOWN(!(if_so) || said.at == POSITION(bytes, (in)->at, (in)->count - (e)))) \
	clause(KNOWN(!(if_so) || !((((in)->bits << ((e) & 63)) ^ said.window) >> 1 >> (63 - (((in)->count - (e)) & 63))))) \
	clause(KNOWN(!(if_so) || !(((in)->bits << ((e) & 63)) & ~said.window)))
/* Before a look-up: there are more levels, and the next bits are there. */
#define SAID_NEXT(clause, bytes, in, bits) clause(SAID_STATUS && said.status != SQUARE_COMPLETE && KNOWN(SAID_READY(bytes) && ((in)->count & 63) >= (bits))) EACH_SAME(clause, bytes, in)
/* Level any_level is at its place, if this size of a block needs it. */
#define ANY_PLACE(to) ((any_level) >= 1 && (any_level) <= 63 ? (to)[63 - any_level] : 0)
#define SAME_LEVEL(block, to) (!said.placed || !ANY_PLACE(to) || *(const int16_t *) ((const uint8_t *) (block) + ANY_PLACE(to)) == said.level)
/* So many levels are left, as in the program, and the ones behind any_level are 0. */
#define SAME_COUNT(left) (SAID_STATUS && KNOWN(said.k >= 1 && said.k <= 64 && (any_level < said.k || !said.level) && (SAID_RUNNING ? (left) == 64 - said.k && (left) > 0 : (left) <= 0)))
#define SAME_REST(clause, bytes, in, left) clause(SAME_COUNT(left)) EACH_SAME(clause, bytes, in)

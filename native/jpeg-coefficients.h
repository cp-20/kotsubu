/* Take the coefficients out of the blocks that the lanes have found, see
 * jpeg-lanes.h. Rows and columns are exchanged, see jpeg-pixels.h. The first
 * coefficients are written later. */
#pragma once
#include "jpeg-lanes.h"

/* The last index that matters for each size of a block, by its binary
 * logarithm */
static const uint8_t last_index[4] = { 0, 4, 24, 63 };
/* Where a coefficient is in such a block, in bytes, by how many follow it in
 * the file. Others go to the place of the first one, which is written last.
 * That includes those behind the end of a block, for all steps that a table can
 * have. */
enum { BEYOND = 256 };
static const uint8_t places[4][BEYOND + 64] = {
	{ 0 },
	{ [BEYOND + 59] = 6, 0, 2, 4 },
	{ [BEYOND + 39] = 30, 0, 0, 0, 0, 0, 22, 28, 0, 0, 0, 26, 20, 14, 0, 6, 12, 18, 24, 16, 10, 4, 2, 8 },
	{ [BEYOND] = 126, 110, 124, 122, 108, 94, 78, 92, 106, 120, 118, 104, 90, 76, 62, 46, 60, 74, 88, 102, 116, 114,
		100, 86, 72, 58, 44, 30, 14, 28, 42, 56, 70, 84, 98, 112, 96, 82, 68, 54, 40, 26, 12, 10, 24, 38, 52, 66, 80,
		64, 50, 36, 22, 8, 6, 20, 34, 48, 32, 18, 4, 2, 16 },
};
#define PLACES_OF(scale) (places[scale] + BEYOND)
#define BLOCK_BYTES(scale) (2u << 2 * (scale))

/* Store a coefficient. left: how many follow it in the block. Proof: values */
INLINE void
store(int16_t *block, int scale, const uint8_t *to, int left, int value)
PROMISE(
	needs(scale >= 0 && scale <= 3 && left >= -BEYOND && left <= 63 && object(block, BLOCK_BYTES(scale)))
	needs(within(PLACES_OF(scale), to, PLACES_OF(scale)))
	writes(*(int16_t *) ((uint8_t *) block + to[left]))
	tells(*(int16_t *) ((uint8_t *) block + to[left]) == (int16_t) value)
)
{
	(void) scale;
	*(int16_t *) ((uint8_t *) block + to[left]) = value;
}

/* The place where store() would write */
INLINE int16_t *
place_in(int16_t *block, int scale, const uint8_t *to, int left)
PROMISE(
	needs(scale >= 0 && scale <= 3 && left >= 0 && left <= 63 && object(block, BLOCK_BYTES(scale)))
	needs(within(PLACES_OF(scale), to, PLACES_OF(scale)))
	writes()
	gives(within(block, returned, block + (BLOCK_BYTES(scale) / 2 - 1)))
)
{
	(void) scale;
	return (int16_t *) ((uint8_t *) block + to[left]);
}

/* In promises: n blocks in a row, `step` apart, and the numbers in the lists for
 * the same part of n MCUs */
enum { GROUP = 64 };                   /* the most at a time */
#define BLOCKS_BYTES(n, step, scale) ((((n) - 1) * (step) + 1) * BLOCK_BYTES(scale))
#define SOME_BLOCKS(out, n, step, scale) \
	needs((n) >= 1 && (n) <= GROUP && (step) >= 1 && (step) <= 2 && object(out, BLOCKS_BYTES(n, step, scale)))
#define SOME_NUMBERS(from, n) \
	needs(lanes.parts >= 1 && lanes.parts <= MCU_BLOCKS && LANE_LISTS && (from) <= lanes.room - (n) * lanes.parts)

/* ---- For 2 x 2 samples ----
 *
 * These need only coefficients 1, 2 and 4, so it's enough to look at the start
 * of each block. All entries for it are added up: they have the bits to drop,
 * how much the index of the next coefficient grows, and in the upper quarters
 * coefficients 2, 1 and 4. */
enum {
	FEW_BITS = 12, FEW_DC_BITS = 9,
	FEW_TABLE = 1 << FEW_BITS,
	AT_NEXT = 12,                  /* the index of the next coefficient, less one */
	FEW_DONE = 63,                 /* instead of the bits to drop: nothing else matters */
	NO_LENGTH = 255,
};
/* A word is for a first coefficient and three lookups, or for a code of any
 * length in the table and two of them. */
FITS(FEW_DC_BITS + MOST_DC + 3 * FEW_BITS, AHEAD + 1);
FITS(FEW_BITS + MOST_AC + 2 * FEW_BITS, AHEAD + 1);
typedef struct {
	/* By the index of the next coefficient, less one */
	uint64_t next[4 * FEW_TABLE];
	/* The next code of another coefficient: its length from bit 8 and its symbol,
	 * or zero if it's longer */
	uint16_t code[FEW_TABLE];
	/* How many bits belong to a first coefficient */
	uint8_t dc[1 << FEW_DC_BITS];
} Few;
/* Where the coefficients are in a sum, by their index. The third one and those
 * behind the fourth aren't needed. */
static const uint8_t few_at[32] = { 0, 32, 16, 0, 48 };

/* In promises: the tables for a state and for those behind it. Coefficients only
 * lead to later ones. */
#define NEXT_TABLES(t, n) object(t, (sizeof(*(t)) << FEW_BITS) * (n))
#define STATE(state, left) (state >= 0 && state < 4 && left >= 1 && left <= FEW_BITS)
#ifdef CBMC
#include "proofs/memory/few-tables.h"
#include "proofs/memory/lane-few.h"
#else
#define SAYS_FEW_FIRST(...) ((void) 0)
#define SAYS_FEW_VALUE(...) ((void) 0)
#define SAYS_FEW_KNOWN(...) ((void) 0)
#endif

/* In promises: a function fills all of a table, see OWN_TABLES in jpeg-steps.h. */
#ifdef OWN_TABLES
#define FEW_FILLED(t) whole(t)
#define FEW_OWN(t) (__CPROVER_POINTER_OFFSET(t) == 0 && __CPROVER_OBJECT_SIZE(t) == sizeof(*(t)) * FEW_TABLE)
#else
#define FEW_FILLED(t) bytes(t, sizeof(*(t)) * UNSEEN_SIZE(FEW_TABLE))
#define FEW_OWN(t) ONE_SAID
#endif

/* Fill n entries, which are a power of two. */
INLINE void
fill_few(uint64_t *out, int n, uint64_t e)
PROMISE(
	needs(n >= 1 && n <= FEW_TABLE && !(n & (n - 1)) && object(out, sizeof(*out) * n))
	writes(bytes(out, sizeof(*out) * n))
	gives(!SEEN_IN(n) || out[seen_entry] == e)
)
{
	*out = e;
	for (int i = 0; i < (n & ~1); i += 2)
	LOOP(
		writes(i, bytes(out, sizeof(*out) * n))
		keeps(i >= 0 && i <= n && !(i & 1))
		keeps((i <= seen_entry && seen_entry) || !SEEN_IN(n) || out[seen_entry] == e)
		lessens(n - i)
	)
		wasm_v128_store(out + i, wasm_i64x2_splat(e));
}

/* n entries like those in `from`, but with something in front. Proof: values; separate */
INLINE void
add_few(uint64_t *out, const uint64_t *from, int n, uint64_t before_it)
PROMISE(
	needs(n >= 2 && n <= FEW_TABLE && !(n & (n - 1)) && object(out, sizeof(*out) * n) && object(from, sizeof(*from) * n))
	writes(bytes(out, sizeof(*out) * n))
	gives(!SEEN_IN(n) || out[seen_entry] == before_it + from[seen_entry])
)
{
	const vec add = wasm_i64x2_splat(before_it);
	for (int i = 0; i < n; i += 2)
	LOOP(
		writes(i, bytes(out, sizeof(*out) * n))
		keeps(i >= 0 && i <= n && !(i & 1))
		keeps(i <= seen_entry || !SEEN_IN(n) || out[seen_entry] == before_it + from[seen_entry])
		lessens(n - i)
	)
		wasm_v128_store(out + i, wasm_i64x2_add(wasm_v128_load(from + i), add));
}

/* Both for part j of a table for `rest` bits: `add`, and what `from` has if something follows. A part has 1 << tail
 * entries. The parts in front of it stay. Proof: z3; separate */
INLINE void
few_part(uint64_t *out, int rest, int j, const uint64_t *from, int tail, uint64_t add, int follows)
PROMISE(
	needs((follows == 0 || follows == 1) && rest >= 0 && rest <= FEW_BITS && tail >= follows && tail <= rest && j >= 0 && j < 1 << (rest - tail))
	needs(object(out, sizeof(*out) << rest) && (!follows || object(from, sizeof(*from) << tail)))
	needs(seen_place < 0 || (seen_place < 1 << rest && (seen_place >> tail >= j || out[seen_place] == kept_step)))
	writes(bytes(out, sizeof(*out) << rest), seen_entry)
	gives(seen_place < 0 || seen_place >> tail >= j || out[seen_place] == kept_step)
	gives(seen_place < 0 || seen_place >> tail != j || out[seen_place] == add + (follows ? from[OF_PART] : 0))
)
{
	(void) rest;
	SEE_ENTRY(OF_PART);
	if (follows)
		add_few(out + (j << tail), from, 1 << tail, add);
	else
		fill_few(out + (j << tail), 1 << tail, add);
}

/* In promises: any_window has this code, and everything is known about it. */
#define FEW_CODE (IS_WINDOW(any_window) && NO_FEW(any) && FEW_MEANS(any, symbol, n, left, state) && \
	FEW_BEHIND_IS(any, tails, state + 1, FEW_THEN(symbol, state), FEW_BEHIND(symbol, n, left, state)))
#define FEW_PLACED (out[PLACE_OF_REST(any_window, left - n)] == any_few[state][left])

/* The entries for the lowest `left` bits of a window if they start with a code
 * of n bits, and `state` is the index of the next coefficient, less one. See
 * few_codes(). Proof: open-steps; z3; separate */
INLINE void
few_entries(uint64_t *out, const uint64_t *tails, int symbol, int state, int n, int left)
PROMISE(
	needs(STATE(state, left) && n >= 1 && n <= left && symbol >= 0 && symbol < 256)
	needs(object(out, sizeof(*out) << (left - n)) && NEXT_TABLES(tails, 3 - state))
	writes(bytes(out, sizeof(*out) << (left - n)), SEEN_NOW)
	gives(!FEW_CODE || FEW_PLACED)
)
{
	/* With the bits in front of these, that is FEW_DONE. */
	const uint64_t done = FEW_DONE - FEW_BITS + left;
	const int run = symbol >> 4, size = symbol & 15, rest = left - n, at = state + 1 + run, tail = rest - size, follows = at < 4 && tail > 0;
	known(int, any, FEW_CODE);
	known(int, place, PLACE_OF_REST(any_window, left - n));
	SEE_ENTRY(PLACE_OF_REST(any_window, left - n));
	if (!size || at > 4 || tail < 0) {
		fill_few(out, 1 << rest, size && at <= 4 ? 0 : done);
		return;
	}
	SAYS_FEW_VALUE(symbol, state, n, left);
	SEE_PLACE(any ? place : -1, any_few[state][left], 0);
	for (int j = 0; j < 1 << size; j++)
	LOOP(
		writes(j, bytes(out, sizeof(*out) << (left - n)), seen_entry)
		keeps(j >= 0 && j <= 1 << size)
		keeps(!any || place >> tail >= j || out[place] == any_few[state][left])
		lessens((1 << size) - j)
	)
	{
		const uint64_t value = at == 3 ? 0 : (uint64_t) (uint16_t) extend(~j & ((1 << size) - 1), size) << few_at[at];
		few_part(out, rest, j, tails + (follows ? (run << FEW_BITS) + (1 << tail) : 0), tail,
			value + (at == 4 ? done : ((uint64_t) (at - state) << AT_NEXT) + n + size), follows);
	}
}

/* What to do for the lowest `left` bits of a window. tails has the same for less
 * bits, from entry 1 << bits on, for each state behind this one. An entry is zero
 * if its code isn't complete. Proof: open-steps; z3 */
INLINE void
few_codes(uint64_t *out, const uint64_t *tails, const Codes *c, int state, int left)
PROMISE(
	needs(STATE(state, left) && object(c, sizeof(*c)))
	needs(object(out, sizeof(*out) << left) && NEXT_TABLES(tails, 3 - state))
	writes(bytes(out, sizeof(*out) << left), SEEN_NOW)
	gives(!FEW_KNOWN(any, c, tails, state, left) || out[PLACE_OF_REST(any_window, left)] == any_few[state][left])
)
{
	known(int, ready, CODES_READY(c));
	known(int, any, FEW_KNOWN(any, c, tails, state, left));
	known(int, place, PLACE_OF_REST(any_window, left));
	int at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	LOOP(
		writes(n, k, at, bytes(out, sizeof(*out) << left), SEEN_NOW)
		keeps(n >= 1 && n <= left + 1 && at >= 0 && at <= 1 << left)
		keeps(LENGTH_NEXT(c, n, k, (1 << left) - at, left))
		keeps(!any || place < at || out[place] == any_few[state][left])
		lessens(left + 1 - n)
	)
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(out, sizeof(*out) << left), SEEN_NOW)
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << left)
			keeps(COMES_NEXT(c, n, i, k, (1 << left) - at, left))
			keeps(!any || place < at || out[place] == any_few[state][left])
			lessens(c->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(c, left, n, i, k, (1 << left) - at);
			at -= 1 << (left - n);
			few_entries(out + at, tails, c->symbols[k], state, n, left);
		}
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, bytes(out, sizeof(*out) << left))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || out[place] == any_few[state][left])
		lessens(at - i)
	)
		out[i] = 0;
}

#define FEW_TABLES needs(state >= 0 && state < 4 && STATE_CASE(state) && NEXT_TABLES(here, 1) && NEXT_TABLES(behind, 3 - state) && object(ac, sizeof(*ac)) && FEW_OWN(here))

/* The same for one of the shorter tables of a state. `behind` has those of the next ones.
 * Proof: own-tables; any-tables; z3; cases STATE_NUMBER:4 */
INLINE void
few_shorter(uint64_t *here, const uint64_t *behind, const Codes *ac, int state, int left)
PROMISE(
	FEW_TABLES
	needs(left >= 1 && left < FEW_BITS && (!ALL_FEW(any, ac, state) || !FEW_LATER(any, behind, state) || FEW_LESS(any, here, state, left)))
	writes(FEW_FILLED(here), SEEN_NOW)
	gives(!ALL_FEW(any, ac, state) || !FEW_LATER(any, behind, state) || FEW_LESS(any, here, state, left + 1))
)
{
#ifdef STATE_NUMBER
	state = STATE_NUMBER;
#endif
	SAYS_FEW_KNOWN(ac, state, left);
	few_codes(here + (1 << left), behind, ac, state, left);
}

/* The table next[] for a state. here, behind: the shorter ones, which are not needed later
 * Proof: own-tables; any-tables; z3; cases STATE_NUMBER:4 */
INLINE void
few_state(uint64_t *next, const Codes *ac, uint64_t *here, const uint64_t *behind, int state)
PROMISE(
	FEW_TABLES
	needs(NEXT_TABLES(next, 1) && FEW_OWN(next))
	writes(FEW_FILLED(next), FEW_FILLED(here), LANE_SEEN)
	gives(!ALL_FEW(any, ac, state) || !FEW_LATER(any, behind, state) || (FEW_LESS(any, here, state, FEW_BITS) && FEW_NEXT_IS(any, next, state)))
)
{
#ifdef STATE_NUMBER
	state = STATE_NUMBER;
#endif
	known(int, any, ALL_FEW(any, ac, state) && FEW_LATER(any, behind, state));
	SAYS_ONE();
	for (int left = 1; left < FEW_BITS; left++)
	LOOP(
		writes(left, FEW_FILLED(here), SEEN_NOW)
		keeps(left >= 1 && left <= FEW_BITS)
		keeps(!any || FEW_LESS(any, here, state, left))
		lessens(FEW_BITS - left)
	)
		few_shorter(here, behind, ac, state, left);
	SAYS_FEW_KNOWN(ac, state, FEW_BITS);
	few_codes(next, behind, ac, state, UNSEEN_SIZE(FEW_BITS));
}

/* The codes and their lengths. Proof: open-steps; own-tables; z3 */
INLINE void
few_next_codes(uint16_t *t, const Codes *ac)
PROMISE(
	needs(object(t, sizeof(*t) * FEW_TABLE) && object(ac, sizeof(*ac)) && FEW_OWN(t))
	writes(FEW_FILLED(t))
	gives(!FEW_CODE_KNOWN(any, ac) || FEW_CODE_IS(any, t))
)
{
	known(int, ready, CODES_READY(ac));
	known(int, any, FEW_CODE_KNOWN(any, ac));
	known(int, place, PLACE_OF_REST(any_window, FEW_BITS));
	int at = FEW_TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= FEW_BITS; n++)
	LOOP(
		writes(n, k, at, FEW_FILLED(t))
		keeps(n >= 1 && n <= FEW_BITS + 1 && at >= 0 && at <= FEW_TABLE)
		keeps(LENGTH_NEXT(ac, n, k, FEW_TABLE - at, FEW_BITS))
		keeps(!any || place < at || FEW_CODE_IS(any, t))
		lessens(FEW_BITS + 1 - n)
	)
		for (int i = 0; i < ac->counts[n] && at >= 1 << (FEW_BITS - n); i++, k++)
		LOOP(
			writes(i, k, at, FEW_FILLED(t))
			keeps(i >= 0 && i <= ac->counts[n] && at >= 0 && at <= FEW_TABLE)
			keeps(COMES_NEXT(ac, n, i, k, FEW_TABLE - at, FEW_BITS))
			keeps(!any || place < at || FEW_CODE_IS(any, t))
			lessens(ac->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(ac, FEW_BITS, n, i, k, FEW_TABLE - at);
			const int stop = at - (1 << (FEW_BITS - n));
			while (at > stop)
			LOOP(
				writes(at, FEW_FILLED(t))
				keeps(at >= stop && at <= entered(at))
				keeps(!any || place < at || FEW_CODE_IS(any, t))
				lessens(at - stop)
			)
				t[--at] = n << 8 | ac->symbols[k];
		}
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, FEW_FILLED(t))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || FEW_CODE_IS(any, t))
		lessens(at - i)
	)
		t[i] = 0;
}

/* The bits of first coefficients. Proof: open-steps; z3 */
INLINE void
few_first_bits(uint8_t *t, const Codes *dc)
PROMISE(
	needs(object(t, 1 << FEW_DC_BITS) && object(dc, sizeof(*dc)))
	writes(bytes(t, 1 << FEW_DC_BITS))
	gives(!CHANGE_KNOWN(any, dc) || FEW_FIRST_IS(any, t))
)
{
	known(int, ready, CODES_READY(dc));
	known(int, any, CHANGE_KNOWN(any, dc));
	int at = 1 << FEW_DC_BITS;
	uint8_t k = 0;
	for (int n = 1; n <= FEW_DC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, 1 << FEW_DC_BITS))
		keeps(n >= 1 && n <= FEW_DC_BITS + 1 && at >= 0 && at <= 1 << FEW_DC_BITS)
		keeps(LENGTH_NEXT(dc, n, k, (1 << FEW_DC_BITS) - at, FEW_DC_BITS))
		keeps(!any || FEW_FIRST_PLACE(any) < at || FEW_FIRST_IS(any, t))
		lessens(FEW_DC_BITS + 1 - n)
	)
		for (int i = 0; i < dc->counts[n] && at >= 1 << (FEW_DC_BITS - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, 1 << FEW_DC_BITS))
			keeps(i >= 0 && i <= dc->counts[n] && at >= 0 && at <= 1 << FEW_DC_BITS)
			keeps(COMES_NEXT(dc, n, i, k, (1 << FEW_DC_BITS) - at, FEW_DC_BITS))
			keeps(!any || FEW_FIRST_PLACE(any) < at || FEW_FIRST_IS(any, t))
			lessens(dc->counts[n] - i)
		)
		{
			SAYS_FEW_FIRST(dc, n, i, k, (1 << FEW_DC_BITS) - at);
			at -= 1 << (FEW_DC_BITS - n);
			memset(t + at, dc->symbols[k] <= MOST_DC ? n + dc->symbols[k] : NO_LENGTH, 1 << (FEW_DC_BITS - n));
		}
	memset(t, NO_LENGTH, at);
}

#define EACH_FEW(c) (ALL_FEW(any, c, 0) && ALL_FEW(any, c, 1) && ALL_FEW(any, c, 2) && ALL_FEW(any, c, 3))
/* The tables for all states behind this one are right. */
#define FEW_NEXT_FROM(state, s) ((state) >= (s) || FEW_NEXT_IS(any, next + ((s) << FEW_BITS), s))
#define FEW_NEXT_RIGHT(state) (FEW_NEXT_FROM(state, 0) && FEW_NEXT_FROM(state, 1) && FEW_NEXT_FROM(state, 2) && FEW_NEXT_FROM(state, 3))
/* next[] for all states. tails: room for as much, which is not needed later. Proof: any-tables; z3; object-bits 9; separate; parts 4 */
STEP void
few_steps(uint64_t *next, const Codes *ac, uint64_t *tails)
PROMISE(
	needs(NEXT_TABLES(next, 4) && NEXT_TABLES(tails, 4) && object(ac, sizeof(*ac)))
	writes(whole(next), whole(tails), LANE_SEEN)
	gives(!EACH_FEW(ac) || FEW_NEXT_RIGHT(-1))
)
{
	known(int, any, EACH_FEW(ac));
	for (int state = 3; state >= 0; state--)
	LOOP(
		writes(state, whole(next), whole(tails), LANE_SEEN)
		keeps(state >= -1 && state <= 3)
		keeps(!any || FEW_LATER(any, tails + ((state + 1) << FEW_BITS), state))
		keeps(!any || FEW_NEXT_RIGHT(state))
		lessens(state + 1)
	) {
		SAYS_ONE();
		few_state(next + (state << FEW_BITS), ac, tails + (state << FEW_BITS), tails + ((state + 1) << FEW_BITS), state);
	}
}

/* What the tables have for the next bits. It can be anything. */
INLINE uint64_t
few_entry(const Few *t, uint32_t state, uint64_t word)
PROMISE(needs(object(t, sizeof(*t)) && state < 4) writes()
	gives(returned == t->next[state * FEW_TABLE + FEW_INDEX(word)]))
{
	return t->next[state << FEW_BITS | (word >> (AHEAD + 1 - FEW_BITS) & (FEW_TABLE - 1))];
}

INLINE uint32_t
few_code(const Few *t, uint64_t word)
PROMISE(needs(object(t, sizeof(*t))) writes() gives(returned == t->code[FEW_INDEX(word)]))
{
	return t->code[word >> (AHEAD + 1 - FEW_BITS) & (FEW_TABLE - 1)];
}

/* The bits of the first coefficient of a block, whose number in a list has the bits
 * that follow */
INLINE uint32_t
few_first(const Few *t, uint64_t number)
PROMISE(needs(object(t, sizeof(*t))) writes() gives(returned == t->dc[FEW_LENGTH(number)]))
{
	return t->dc[number >> (AT_SEEN + WINDOW - FEW_DC_BITS) & ((1 << FEW_DC_BITS) - 1)];
}

/* Take the bits of an entry from the word, and add it to the sum. The tests with
 * sanitizers and the proofs see what the C code does instead of the assembly. */
#if __has_feature(address_sanitizer)
#define FEW_DROP(word, bits) ((word) <<= (bits) & 63)
#define FEW_LOOK(word, all, table, state) do { \
	const uint64_t e_ = few_entry(table, state(all), word); \
	only_proof(FEW_ADVANCE(word, all, table, e_);) \
	(all) += e_; \
	FEW_DROP(word, e_); \
} while (0)
#define FEW_FIRST(sum) 0
#define FEW_NEXT(sum) ((sum) >> AT_NEXT & 3)
#else
#define FEW_DROP(word, bits) __asm__(GET "%[w]\n" GET "%[e]\ni64.shl\n" SET "%[w]\n" : [w] "+r"(word) : [e] "r"((uint64_t) (bits)))
#define FEW_ENTRY(state) GET "%[w]\ni64.const %[down]\ni64.shr_u\ni64.const %[window]\ni64.and\ni32.wrap_i64\n" GET "%[t]\ni32.add\n" state \
	"i64.load 0\n" SET "%[e]\n" GET "%[sum]\n" GET "%[e]\ni64.add\n" SET "%[sum]\n" GET "%[w]\n" GET "%[e]\ni64.shl\n" SET "%[w]\n"
#define FEW_LOOK(word, all, table, state) ({ uint64_t e_; __asm__(FEW_ENTRY(state) : [w] "+r"(word), [sum] "+r"(all), [e] "=&r"(e_) : [t] "r"((table)->next), \
	[down] "i"(AHEAD + 1 - FEW_BITS - 3), [window] "i"((FEW_TABLE - 1) << 3), [states] "i"(3 << AT_NEXT), [up] "i"(FEW_BITS + 3 - AT_NEXT)); })
#define FEW_FIRST ""
#define FEW_NEXT GET "%[sum]\ni32.wrap_i64\ni32.const %[states]\ni32.and\ni32.const %[up]\ni32.shl\ni32.add\n"
#endif

/* Whether the coefficients of a block aren't complete, as one bit */
INLINE uint32_t
few_open(uint64_t sum)
{
	return ((uint32_t) sum - FEW_DONE) >> 7 & 1;
}

/* Go on with single codes of any length. place: where the last word was. Proof: values; separate; no-tables */
static uint64_t
few_slowly(uint64_t sum, uint32_t place, const Codes *dc, const Codes *ac)
PROMISE(needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac))) writes() gives(!(returned & 0xffff)))
{
#define NEXT_BITS(place) ~(lane_word((place) & PLACE_MASK) << (63 - AHEAD))
	only_proof(const uint32_t from_place = place; const uint64_t start_sum = sum;)
	int at = (sum >> AT_NEXT & 3) + 1;
	if ((sum & 255) == NO_LENGTH) {
		place -= long_dc(dc, NEXT_BITS(place)) & 63;
		at = 1;
		sum = 0;
	}
	else
		place -= sum & 255;
	sum &= ~(uint64_t) 0xffff;
	only_proof(
		__CPROVER_assert((start_sum & 255) == NO_LENGTH ?
			at == 1 && !sum && FEW_LONG(dc, from_place, place) :
			at == FEW_STATE(start_sum) + 1 && sum == (start_sum & ~(uint64_t) 0xffff) && place == from_place - (uint32_t) (start_sum & 255),
			"the slow path starts after the DC difference");
	)
	while (at <= 4)
	LOOP(writes(at, sum, place) keeps(at >= 1 && at <= 4 + BEYOND && !(sum & 0xffff)) lessens(5 + BEYOND - at))
	{
		const uint32_t e = slow_code(ac, NEXT_BITS(place), 0);
		only_proof(
			const uint32_t prev = place;
			const int first = at;
			const uint64_t prior = sum;
			__CPROVER_assert(FEW_AMPLITUDE(ac, place, e), "each slow code starts at the remaining word");
		)
		if (!e || STEP_OF(e) == STEP_END)
			break;
		place -= e & 63;
		at -= STEP_OF(e);
		if (at <= 5 && at != 4)
			sum += (uint64_t) (uint16_t) VALUE_OF(e) << few_at[at - 1];
		only_proof(
			__CPROVER_assert(place == prev - (e & 63) && at == first - STEP_OF(e) &&
				sum == prior + FEW_ADD(VALUE_OF(e), first - STEP_OF(e) - 1),
				"the slow path visits each of the three frequencies in order");
		)
	}
	return sum;
#undef NEXT_BITS
}

/* Go on with a block: one code of any size, then as many as fit in. place: where
 * its last word was. Returns whether there are more. Proof: values; separate; z3 */
INLINE uint32_t
few_again(uint64_t *out, uint32_t *place, const Few *t, const Codes *dc, const Codes *ac only_proof(, uint32_t *again))
PROMISE(
	needs(object(out, sizeof(*out)) && object(place, sizeof(*place)))
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	needs(object(again, sizeof(*again)))
	writes(*out, *place, *again)
	gives(returned == *again && returned <= 1)
	gives(!returned || (FEW_PENDING(*out) && *place == FEW_HERE(before(*place), before(*out))))
)
{
	uint64_t sum = *out;
	const uint32_t last = *place, here = (last - (uint32_t) (sum & 255)) & PLACE_MASK;
	uint64_t w = lane_word(here);
	const uint32_t c = few_code(t, w);
	only_proof(
		__CPROVER_assert(here == FEW_HERE(*place, *out) && c == t->code[FEW_INDEX(w)], "the continuation begins at the first unread bit");
		const uint64_t word = w, start = sum;
	)
	if (__builtin_expect(!c | ((sum & 255) == NO_LENGTH), 0)) {
		*out = few_slowly(sum, last, dc, ac);
		only_proof(*again = 0;)
		return 0;
	}
	const int size = c & 15, at = (sum >> AT_NEXT & 3) + 1 + (c >> 4 & 15), n = c >> 8 & 15;
	const uint64_t u = w << (63 - AHEAD) << n;
	const int value = (~(int) ((int64_t) u >> 63) & ((1 << size) - 1)) - (int) (u >> 1 >> (63 - size));
	const uint64_t bits = (!size | (at > 3)) ? FEW_DONE : n + size;
	sum = (((sum & ~(uint64_t) 0xffff) + ((uint64_t) (uint16_t) value << few_at[at])) & ~(uint64_t) 0xffff) | (uint64_t) (at & 3) << AT_NEXT | bits;
	only_proof(
		const int k = FEW_STEP_AT(c, start), count = c >> 8 & 15, width = c & 15;
		const unsigned eaten = !width || k > 3 ? FEW_DONE : count + width;
		const int level = EXTENDED(EXTRA(FEW_BITS_OF(word), count, width), width);
		__CPROVER_assert(at == k && value == level && bits == eaten &&
			sum == (start & ~(uint64_t) 0xffff) + FEW_ADD(level, k) + ((uint64_t) (k % 4) << AT_NEXT) + eaten,
			"a long code contributes its signed amplitude");
		FEW_WALK(word, sum);
	)
	FEW_DROP(w, bits);
	FEW_LOOK(w, sum, t, FEW_NEXT);
	FEW_LOOK(w, sum, t, FEW_NEXT);
	*out = sum;
	*place = here;
	only_proof(
		__CPROVER_assert(*out == total && *place == here && w == take && looks == 2, "two lookups follow a long code");
		*again = FEW_PENDING(total);
	)
	return few_open(sum);
}

/* Finish the blocks in `open`, which are `step` apart. place: where the last
 * word of each one was. Proof: separate; no-tables */
STEP void
few_more(uint64_t *out, int step, uint64_t open, uint32_t *place, const Few *t, const Codes *dc, const Codes *ac only_proof(, uint64_t *visited))
PROMISE(
	needs(step >= 1 && step <= 2 && open && object(out, sizeof(*out) * (step * (63 - __builtin_clzll(open)) + 1)) && object(place, sizeof(*place) * GROUP))
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	needs(object(visited, sizeof(*visited)))
	writes(whole(out), whole(place), *visited)
	gives(*visited == before(open))
)
{
	/* The index of the next coefficient grows each time. */
	only_proof(
		const uint64_t first = open;
		uint64_t stalled = 0;
		*visited = 0;
	)
	for (int pass = 0; open && pass < 4; pass++)
	LOOP(
		writes(pass, open, whole(out), whole(place), stalled, *visited)
		keeps(pass >= 0 && pass <= 4 && !(open & ~first) && *visited == (pass ? first : 0))
		keeps(pass || open == first)
		keeps(!FEW_HAS(open) || FEW_HAS(stalled) || FEW_STATE(out[FEW_I * step]) >= (unsigned) pass)
		lessens(4 - pass)
	)
		for (uint64_t left = open; left; left &= left - 1)
		LOOP(
			writes(left, open, whole(out), whole(place), stalled, *visited)
			keeps(entered(left) == entered(open) && !(left & ~open) && !(open & ~entered(open)))
			keeps(*visited == ((pass ? first : 0) | (entered(open) & ~left)))
			keeps(!FEW_HAS(open) || FEW_HAS(stalled) || FEW_STATE(out[FEW_I * step]) >= (unsigned) pass + !FEW_HAS(left))
			lessens(left)
		)
		{
			const int i = __builtin_ctzll(left);
			only_proof(
				const uint64_t was = open, state = FEW_STATE(out[i * step]);
				uint32_t again;
			)
			open &= ~((uint64_t) (few_again(out + i * step, place + i, t, dc, ac only_proof(, &again)) ^ 1) << i);
			only_proof(
				__CPROVER_assert(FEW_FLAG(i) == (left & -left) && open == (again ? was : was & ~FEW_FLAG(i)),
					"the next pass contains exactly the unfinished blocks");
				if (again && FEW_STATE(out[i * step]) <= state)
					stalled |= FEW_FLAG(i);
				*visited |= FEW_FLAG(i);
			)
		}
	only_proof(__CPROVER_assert(!FEW_HAS(open) || FEW_HAS(stalled), "four strictly advancing passes finish each block");)
}

/* The coefficients of n blocks. from: the number of the first one in the lists.
 * They are `step` apart in the row. Proof: values; separate; z3 */
STEP void
read_few(uint32_t from, int n, const Few *t, const Codes *dc, const Codes *ac, uint64_t *out, int step only_proof(, SmallRow *used))
PROMISE(
	SOME_BLOCKS(out, n, step, 1)
	SOME_NUMBERS(from, n)
	/* For a page, the length of the last block also needs the entry after it. FOR_MCUS leaves room for 16. */
	needs(!lanes.flat || from + (n - 1) * lanes.parts + 1 < lanes.room)
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	needs(object(used, sizeof(*used)))
	writes(whole(out), *used)
	gives(used->from == from && used->n == n && used->step == step && used->out == out)
	gives(used->table == t && used->dc == dc && used->ac == ac)
)
{
	uint32_t place[GROUP];
	uint64_t open = 0;
	const uint32_t parts = lanes.parts, flat = lanes.flat;
	only_proof(uint64_t visited = 0; *used = (SmallRow) { from, n, step, out, t, dc, ac };)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, open, whole(place), whole(out))
		keeps(i >= 0 && i <= n && !(open >> 1 >> (i ? i - 1 : 0)) && (i || !open))
		lessens(n - i)
	)
	{
		const uint64_t x = lane_lists[from + i * parts];
		place[i] = place_of(x);
		only_proof(
			const uint32_t number = from + i * lanes.parts;
			const uint64_t mask = open;
			__CPROVER_assert(x == FEW_NUMBER(number) && place[i] == FEW_PLACED_AT(FEW_NUMBER(number)), "each small block starts at its own list entry");
		)
		if (flat && place[i] - place_of(lane_lists[from + i * parts + 1]) <= flat) {
			out[i * step] = 0;
			only_proof(__CPROVER_assert(FEW_SHORT(number, lanes.flat) && !out[i * step] && open == mask,
				"only a short block on a page can be discarded");)
			continue;
		}
		uint64_t w = lane_word(place[i]), sum = few_first(t, x);
		only_proof(
			__CPROVER_assert(!FEW_SHORT(number, lanes.flat) && sum == t->dc[FEW_LENGTH(x)], "the first drop is this block's DC length");
			FEW_WALK(w, t->dc[FEW_LENGTH(x)]);
		)
		FEW_DROP(w, sum);
		FEW_LOOK(w, sum, t, FEW_FIRST);
		FEW_LOOK(w, sum, t, FEW_NEXT);
		FEW_LOOK(w, sum, t, FEW_NEXT);
		out[i * step] = sum;
		open |= (uint64_t) few_open(sum) << i;
		only_proof(__CPROVER_assert(looks == 3 && w == take && out[i * step] == total && open == (mask | ((uint64_t) FEW_PENDING(total) << i)),
			"the first three lookups and their positions are saved");)
	}
	if (open)
		few_more(out, step, open, place, t, dc, ac only_proof(, &visited));
	only_proof(__CPROVER_assert(visited == open, "all open small blocks go through the remaining passes");)
}

/* ---- From the slots ---- */

/* Pick a wave that the output block has. Its number in the file is
 * any_level. The vectors of a slot hold groups of sixteen such levels,
 * from right to left. Its first coefficient comes from store_firsts. */
anything(any_slot_block);
#define SLOT_VISIBLE(scale) (THE_WAVE && WAVE_AT(1 << (scale), any_wave))
#define SLOT_WAVE(scale) (WAVE_AT(1 << (scale), any_wave & 63) / 2)
#define SLOT_GROUP ((any_level & 63) / 16)
#define SLOT_SAMPLE(v) ((int8_t) wasm_u8x16_extract_lane((v)[SLOT_GROUP], 15 - (any_level & 15)))
#define SLOT_LEVEL(slot) ((int8_t) lane_slots[(slot) + SLOT - 1 - (any_level & 63)])
#define SLOT_COLUMN(n, step) ((uint32_t) any_slot_block <= (uint32_t) (((n) - 1) * (step)) ? (uint32_t) any_slot_block : 0u)
#define SLOT_MCU(n, step) (SLOT_COLUMN(n, step) / (uint32_t) (step))
#define SLOT_ENTRY(from, n, step) (((from) + 1 + SLOT_MCU(n, step) * lanes.parts) * SLOT)
#define COPIED_WAVE(out, n, scale, step) (out)[(SLOT_COLUMN(n, step) << (2 * (scale))) + SLOT_WAVE(scale)]
/* A column between the blocks of this part still has the other part's level. */
#define COPIED_SLOTS(old, done) (!SLOT_VISIBLE(scale) || COPIED_WAVE(out, n, scale, step) == \
	(SLOT_COLUMN(n, step) % (uint32_t) step || SLOT_MCU(n, step) >= (uint32_t) (done) ? old(COPIED_WAVE(out, n, scale, step)) : \
	SLOT_LEVEL(SLOT_ENTRY(from, n, step))))

/* A high byte replaces sign extension of the low byte. If an index is
 * repeated, the last write wins. An unrelated level remains untouched. */
#define AT_HIGH(slot, n, k) ((n) >= (k) && (slot)[k] == any_level)
#define LAST_HIGH(slot, n) (AT_HIGH(slot, n, 7) ? 7 : AT_HIGH(slot, n, 6) ? 6 : AT_HIGH(slot, n, 5) ? 5 : AT_HIGH(slot, n, 4) ? 4 : \
	AT_HIGH(slot, n, 3) ? 3 : AT_HIGH(slot, n, 2) ? 2 : AT_HIGH(slot, n, 1) ? 1 : 0)
#define LIFT_BYTE(slot, k) ((int16_t) ((slot)[MOST_LARGE + (k)] << 8 | (slot)[SLOT - 1 - (any_level & 63)]))
#define LIFTED(old, slot, n) (!SLOT_VISIBLE(scale) || block[SLOT_WAVE(scale)] == \
	(LAST_HIGH(slot, n) ? LIFT_BYTE(slot, LAST_HIGH(slot, n)) : old(block[SLOT_WAVE(scale)])))
#define LARGE_AT(number) (lane_slots + SLOT_OFFSET(number))

/* With too many high bytes, go back to the bit recorded for the block
 * and follow the individual codes. As in strange_changes, the length in
 * SAID can select any one of the codes in the current window. */
#define LIFT_START(n) DELTA_BIT(lane_lists[(n) < lanes.room ? (n) : 0])
#define LIFT_WINDOW(b) LANE_WINDOW((LANE_TOP - 64 - (b)) & PLACE_MASK)
#define LIFT_DC(c, b, next) ((b) > LANE_TOP - 64 || !SAID(c, LIFT_WINDOW(b)) || \
	(next) == (b) + (DC_SAYS(SAID_SYMBOL(c, LIFT_WINDOW(b)), said.length) & 63))
#define LIFT_AC(c, b, e) ((b) > LANE_TOP - 64 || !SAID(c, LIFT_WINDOW(b)) || \
	(e) == AC_SAYS(SAID_SYMBOL(c, LIFT_WINDOW(b)), said.length, LIFT_WINDOW(b), 0))
#define LIFT_LAST(k) ((k) == 1 ? 4 : (k) == 2 ? 24 : 63)

/* For large_blocks: the exact write requested for one selected slot.
 * This record lives only in the caller, for just one visit. */
only_proof(typedef struct {
	uint32_t number;
	int part, scale;
	int16_t *out;
} Lift;)

/* Add the coefficients of a block that have more bits than their place in the
 * slot. Proof: values; separate; z3; parts 3 */
static void
large_values(uint32_t number, int part, int16_t *block, int scale only_proof(, Lift *use))
PROMISE(
	needs(scale >= 1 && scale <= 3 && object(block, BLOCK_BYTES(scale)) && lanes.values && LANE_LISTS && LANE_SLOTS && LANE_CODES)
	needs(object(use, sizeof(*use)))
	writes(bytes(block, BLOCK_BYTES(scale)), *use)
	gives(use->number == number && use->part == part && use->scale == scale && points(use->out, block))
	tells(*LARGE_AT(number) > MOST_LARGE || LIFTED(before, LARGE_AT(number), *LARGE_AT(number)))
)
{
	only_proof(*use = (Lift) { number, part, scale, block };)
	const uint8_t *const slot = slot_at(number), *const to = PLACES_OF(scale);
	const int large = *slot;
	if (large <= MOST_LARGE) {
		for (int i = 1; i <= large; i++)
		LOOP(
			writes(i, bytes(block, BLOCK_BYTES(scale)))
			keeps(i >= 1 && i <= large + 1 && LIFTED(entered, slot, i - 1))
			lessens(large + 1 - i)
		)
			store(block, scale, to, FOLLOWING(slot[i]), slot[MOST_LARGE + i] << 8 | slot[SLOT - 1 - slot[i]]);
		return;
	}
	/* These are too many, so read the block again. */
	const Codes *const ac = ac_of(part);
	uint32_t bit = bit_of(*number_at(number));
	only_proof(const uint32_t start = LIFT_START(number);)
	bit += long_dc(dc_of(part), lane_bits(bit)) & 63;
	only_proof(
		__CPROVER_assert(LIFT_DC(PART_DC(part), start, bit), "the second pass skips exactly the DC code");
		int failed = 0;
	)
	int left = 63;
	only_proof(__CPROVER_assert(left == 63, "the second pass starts with the first AC level");)
	while (left > FOLLOWING(last_index[scale]))
	LOOP(
		writes(left, bit, failed, bytes(block, BLOCK_BYTES(scale)))
		keeps(left <= 63 && left >= -BEYOND && !failed)
		lessens(left + BEYOND)
	)
	{
		const uint32_t e = slow_code(ac, lane_bits(bit), 0);
		only_proof(
			__CPROVER_assert(LIFT_AC(PART_AC(part), bit, e), "the second pass takes this part's AC code");
			const uint32_t next = bit + (e & 63);
			const int after_run = left + STEP_OF(e);
			const int16_t prior = block[SLOT_WAVE(scale)];
			failed = !e;
		)
		if (!e)
			break;
		left += STEP_OF(e);
		store(block, scale, to, left, VALUE_OF(e));
		bit += e & 63;
		only_proof(
			__CPROVER_assert(left == after_run && bit == next, "a second pass consumes the run and all bits of the code");
			__CPROVER_assert(!SLOT_VISIBLE(scale) || block[SLOT_WAVE(scale)] ==
				(after_run == 63 - any_level ? (int16_t) VALUE_OF(e) : prior), "only the coefficient at the end of the run is replaced");
		)
	}
	only_proof(__CPROVER_assert(failed || left <= 63 - LIFT_LAST(scale), "the second pass reaches the last visible level");)
}

/* Bytes of a slot in the order of the block. The index of a coefficient is 127
 * less its place in the slot. */
#define SLOT_BYTE(from, k) ((k) >= 16 * (from) && (k) < 16 * (from) + 16 ? 15 - ((k) & 15) : -1)
#define SLOT_ORDER(from, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) \
	KEPT8(SLOT_BYTE(from, a), SLOT_BYTE(from, b), SLOT_BYTE(from, c), SLOT_BYTE(from, d), SLOT_BYTE(from, e), SLOT_BYTE(from, f), \
	SLOT_BYTE(from, g), SLOT_BYTE(from, h), SLOT_BYTE(from, i), SLOT_BYTE(from, j), SLOT_BYTE(from, k), SLOT_BYTE(from, l), \
	SLOT_BYTE(from, m), SLOT_BYTE(from, n), SLOT_BYTE(from, o), SLOT_BYTE(from, p))
/* 16 coefficients, of which those from 16 * i on are in v[i] */
#define SLOT_PART(i, ...) pick(v[i], SLOT_ORDER(i, __VA_ARGS__))
#define SLOT_STORE(out, bytes) ({ const vec b_ = bytes; wasm_v128_store(out, wasm_i16x8_extend_low_i8x16(b_)); \
	wasm_v128_store((out) + 8, wasm_i16x8_extend_high_i8x16(b_)); })



/* One block. v: its slot, with the first coefficients at the end of v[0]. Proof: values; separate */
INLINE void
read_slot(const vec *v, int16_t *out, int scale)
PROMISE(
	needs(scale >= 1 && scale <= 3 && object(v, 4 * sizeof(*v)) && object(out, BLOCK_BYTES(scale)))
	writes(bytes(out, BLOCK_BYTES(scale)))
	tells(!SLOT_VISIBLE(scale) || out[SLOT_WAVE(scale)] == SLOT_SAMPLE(v))
)
{
	if (scale == 1)
		wasm_v128_store64_lane(out, wasm_i16x8_extend_low_i8x16(pick(v[0], KEPT8(15, 13, 14, 11, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1))), 0);
	else if (scale == 2) {
#define ALL(f, i) f(i, 0, 2, 3, 9, 1, 4, 8, 11, 5, 7, 12, 18, 6, 13, 17, 24)
		SLOT_STORE(out, wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)));
#undef ALL
	}
	else {
#define ALL(f, i) f(i, 0, 2, 3, 9, 10, 20, 21, 35, 1, 4, 8, 11, 19, 22, 34, 36)
		SLOT_STORE(out, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), ALL(SLOT_PART, 2)));
#undef ALL
#define ALL(f, i) f(i, 5, 7, 12, 18, 23, 33, 37, 48, 6, 13, 17, 24, 32, 38, 47, 49)
		SLOT_STORE(out + 16, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), wasm_v128_or(ALL(SLOT_PART, 2), ALL(SLOT_PART, 3))));
#undef ALL
#define ALL(f, i) f(i, 14, 16, 25, 31, 39, 46, 50, 57, 15, 26, 30, 40, 45, 51, 56, 58)
		SLOT_STORE(out + 32, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), wasm_v128_or(ALL(SLOT_PART, 2), ALL(SLOT_PART, 3))));
#undef ALL
#define ALL(f, i) f(i, 27, 29, 41, 44, 52, 55, 59, 62, 28, 42, 43, 53, 54, 60, 61, 63)
		SLOT_STORE(out + 48, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 1), ALL(SLOT_PART, 2)), ALL(SLOT_PART, 3)));
#undef ALL
	}
}

/* The coefficients of n blocks of a part that matter at a scale. from: the
 * number of the first one in the lists. They are `step` apart in the row.
 * large_blocks() adds the values that have more bits than their place. Without
 * them, this loop has few enough variables to keep them all in registers.
 * Proof: values; bytewise; separate; z3 */
INLINE void
read_slots(uint32_t from, int n, int scale, int16_t *out, int step)
PROMISE(
	needs(scale >= 1 && scale <= 3 && lanes.values && LANE_SLOTS)
	SOME_BLOCKS(out, n, step, scale)
	SOME_NUMBERS(from, n)
	writes(bytes(out, BLOCKS_BYTES(n, step, scale)))
	tells(COPIED_SLOTS(before, n))
)
{
	const uint8_t *const slots = lane_slots;
	const uint32_t parts = lanes.parts;
	uint32_t slot = (from + 1) * SLOT, at = 0;
	for (int left = n; left; left--, slot += parts * SLOT, at += step << (2 * scale))
	LOOP(
		writes(left, slot, at, bytes(out, BLOCKS_BYTES(n, step, scale)))
		keeps(left >= 0 && left <= n && slot == (from + 1 + (n - left) * parts) * SLOT && at == (uint32_t) ((n - left) * step) << (2 * scale))
		keeps(COPIED_SLOTS(entered, n - left))
		lessens(left)
	)
	{
		vec v[4];
		for (int i = 0; i < 1 << scale >> 1; i++)
		LOOP(
			writes(i, whole(v))
			keeps(i >= 0 && i <= 1 << scale >> 1)
			keeps(SLOT_GROUP >= i || SLOT_SAMPLE(v) == SLOT_LEVEL(slot))
			lessens((1 << scale >> 1) - i)
		)
			v[i] = wasm_v128_load(slots + slot + SLOT - 16 - 16 * i);
		only_proof(__CPROVER_assert(!SLOT_VISIBLE(scale) || SLOT_SAMPLE(v) == SLOT_LEVEL(slot),
			"the vectors have the signed byte of the selected level");)
		read_slot(v, out + at, scale);
	}
}

/* Send every part to its own columns. Proof: values; separate */
STEP void
slots_to_row(uint32_t from, int n, int scale, int16_t *out, int step)
PROMISE(
	needs(scale >= 1 && scale <= 3 && lanes.values && LANE_SLOTS)
	SOME_BLOCKS(out, n, step, scale)
	SOME_NUMBERS(from, n)
	writes(bytes(out, BLOCKS_BYTES(n, step, scale)))
	tells(COPIED_SLOTS(before, n))
)
{
	if (scale == 1)
		read_slots(from, n, 1, out, step);
	else if (scale == 2)
		read_slots(from, n, 2, out, step);
	else
		read_slots(from, n, 3, out, step);
}

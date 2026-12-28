/* Reads the levels of the frequencies, which VP8 stores as tokens (RFC 6386, 13). */
#pragma once
#include "bools.h"
#include "draw.h"

static const uint8_t vp8_bands[17] = { 0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 0 };

/* Where the levels go which follow each other */
static const uint8_t vp8_scan[16] = { ZIGZAG_PAIRED };

/* With these numbers, tables are only bytes for the prover. That is much faster. */
enum { TABLES_SIZE = sizeof(Tables), CHANCES_SIZE = 8 * sizeof(Chances) };

/* ---- One bool after the other ---- */

/* A bool of a block */
INLINE int
token_bool(Bools *b, int chance, How how)
{
	vp8_says_before(b, chance);
	const int one = read_bool(b, chance, how);
	vp8_says_after(b, one);
	return one;
}

/* The chances for the bits of what is above 11, 19, 35 or 67: up to 11 for each. The prover would
 * not know them in a table with two dimensions, or in a function. */
static const uint8_t vp8_rest[4 * 11] = {
	173, 148, 140, 0, 0, 0, 0, 0, 0, 0, 0,
	176, 155, 140, 135, 0, 0, 0, 0, 0, 0, 0,
	180, 157, 141, 134, 130, 0, 0, 0, 0, 0, 0,
	254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129,
};

/* A level above 4, without its sign, when its first bool was read. Meaning: inline checked_bool */
INLINE int
huge_level(Bools *b, const uint8_t p[16], How how)
PROMISE(
	needs(BOOLS(b) && object(p, 16) && (how == GET_MORE || how == CHECKED)) writes(READING(b)) gives(PARTITION(b) && returned >= 5 && returned <= 67 + 2047)
	VP8_MEANS(
		needs(VP8_READING && said.question == SAYS_ABOVE_10 && VP8_BOOLS(b) && VP8_ROW_CHANCES(p, 16))
		writes(said.question, said_size, said_bools)
		gives(said.question == SAYS_SIGN && said_size.least == returned && VP8_BOOLS(b) && VP8_GOES_ON(b, before))
	)
)
{
	if (!token_bool(b, p[6], how)) {
		if (!token_bool(b, p[7], how))
			return 5 + token_bool(b, 159, how);
		const int high = token_bool(b, 165, how);
		return 7 + 2 * high + token_bool(b, 145, how);
	}
	const int high = token_bool(b, p[8], how), kind = 2 * high + token_bool(b, p[9 + high], how), bits = kind < 3 ? 3 + kind : 11;
	int extra = 0;
	for (int i = 0; i < bits; i++)
	LOOP(
		writes(i, extra, READING(b) VP8_ALSO(said.question, said_size, said_bools))
		keeps(i >= 0 && i <= bits && extra >= 0 && extra < 1 << i && PARTITION(b))
		VP8_MEANS(
			keeps(VP8_BOOLS(b) && (i < bits ? said.question == SAYS_REST && said_size.range == 2 + kind && said_size.bits == i &&
				said_size.number == extra && said_size.least == 3 + (8 << kind) : said.question == SAYS_SIGN && said_size.least == 3 + (8 << kind) + extra))
			keeps(VP8_GOES_ON(b, entered))
		)
		lessens(bits - i)
	)
		extra = 2 * extra + token_bool(b, vp8_rest[11 * kind + i], how);
	return 3 + (8 << kind) + extra;
}

/* A level above 1, without its sign */
INLINE int
large_level(Bools *b, const uint8_t p[16], How how)
{
	if (token_bool(b, p[3], how))
		return huge_level(b, p, how);
	return !token_bool(b, p[4], how) ? 2 : 3 + token_bool(b, p[5], how);
}

#define BLOCK(levels) object(levels, 16 * sizeof(int16_t))

/* Read the levels of a block from this place on. Returns the place where they end.
 * Meaning: no-tables; inline checked_bool */
STEP int
next_block(Bools *b, const Chances *chances, int place, int before, int16_t *levels)
PROMISE(
	needs(BOOLS(b) && object(chances, CHANCES_SIZE) && BLOCK(levels) && place >= 0 && place <= 1 && before >= 0 && before <= 3)
	writes(READING(b), bytes(levels, 32))
	gives(PARTITION(b) && returned >= 0 && returned <= 16)
	VP8_MEANS(
		needs(VP8_BEGINS && said.place == place && said.context == before && VP8_BOOLS(b) && VP8_LOADED(b, b->value) && VP8_CHANCES(chances, said.kind) && VP8_LEVELS(levels))
		writes(VP8_SAID)
		gives(VP8_ENDED && returned == said.place && VP8_BOOLS(b) && VP8_LEVELS(levels) && VP8_GOES_ON(b, before))
		gives((!VP8_START && returned) || levels[0] == before(levels[0]))
	)
)
{
	while (place < 16)
	LOOP(
		writes(place, before, READING(b), bytes(levels, 32) VP8_ALSO(VP8_SAID)) keeps(place >= 0 && place <= 16 && before >= 0 && before <= 3 && PARTITION(b))
		VP8_MEANS(
			keeps(said.place == place && said.context == before && !said.after_zero && (place < 16 ? VP8_ASKS : said.status == VP8_COMPLETE))
			keeps(VP8_BOOLS(b) && VP8_LEVELS(levels) && VP8_GOES_ON(b, entered) && ((!VP8_START && place) || levels[0] == entered(levels[0])))
		)
		lessens(16 - place)
	)
	{
		if (!token_bool(b, chances[vp8_bands[place]][before][0], CHECKED))
			return place;
		while (!token_bool(b, chances[vp8_bands[place]][before][1], CHECKED))
		LOOP(
			writes(place, before, READING(b) VP8_ALSO(VP8_SAID)) keeps(place >= entered(place) && place < 16 && before >= 0 && before <= 3 && PARTITION(b))
			VP8_MEANS(
				keeps(said.place == place && said.context == before && VP8_READING && said.question == SAYS_LEVEL && VP8_BOOLS(b) && VP8_LEVELS(levels))
				keeps(VP8_GOES_ON(b, entered))
			)
			lessens(16 - place)
		)
		{
			if (++place == 16)
				return 16;
			before = 0;
		}
		const uint8_t *const p = chances[vp8_bands[place]][before];
		const int level = token_bool(b, p[2], CHECKED) ? large_level(b, p, CHECKED) : 1;
		before = level > 1 ? 2 : 1;
		levels[vp8_scan[place++]] = token_bool(b, 128, CHECKED) ? -level : level;
	}
	return 16;
}

/* ---- Several bools at once ---- */

/* With tables, see state.h. Some thresholds need more than 16 bits, if the chances are
 * strange. Then `large` or `huge` stands for all answers that are possible, and it
 * has this mark. */
enum { INEXACT = 1 << 15 };

#define TABLES(tables) object(tables, TABLES_SIZE)

/* Distances in bytes, and the bits of an answer that have them */
enum {
	CONTEXT_SIZE = sizeof(((Tables *) 0)->first[0]),
	RANGES_MASK = 127 * sizeof(Small),
	ROW_SIZE = sizeof(((Tables *) 0)->next[0][0]),
	ROWS_MASK = (ROWS - 1) * ROW_SIZE,
	LARGE_MASK = 511 * sizeof(Large),
};

/* Where the questions for each place start */
#define NEXT(band) (offsetof(Tables, next) + ((band) - 1) / 2 * sizeof(((Tables *) 0)->next[0]) + ((band) - 1) % 2 * sizeof(Small))
static const uint32_t vp8_next[16] = {
	0, NEXT(1), NEXT(2), NEXT(3), NEXT(6), NEXT(4), NEXT(5), NEXT(6), NEXT(6), NEXT(6), NEXT(6), NEXT(6), NEXT(6), NEXT(6), NEXT(6), NEXT(7),
};
#undef NEXT
#define LARGE(band) (offsetof(Tables, large) + (band) * sizeof(((Tables *) 0)->large[0]))
static const uint16_t vp8_large[16] = {
	LARGE(0), LARGE(1), LARGE(2), LARGE(3), LARGE(6), LARGE(4), LARGE(5), LARGE(6),
	LARGE(6), LARGE(6), LARGE(6), LARGE(6), LARGE(6), LARGE(6), LARGE(6), LARGE(7),
};
#undef LARGE

/* ---- Making the tables ---- */

/* Eight intervals of values for the next bits, each with the same result for all
 * bools up to some point */
typedef struct {
	vec least;                   /* the first 16 bits of the first value */
	vec range;                   /* 128 to 255 */
	vec moves;                   /* by how many places the bits have moved */
	vec unit;                    /* 1 of the range in these 16 bits, or 0 if it's too small for them */
} Intervals;

/* Move the bits until the range is at least 128. */
INLINE Intervals
stretched(Intervals v)
{
	const vec high = wasm_u16x8_shr(v.range, 4);
	/* One of these numbers is always 0: those for ranges from 16 on, and those for all others. */
#define LOOK_UP(a, b) wasm_v128_or(pick(a, high), wasm_i8x16_swizzle(b, v.range))
	const vec moves = LOOK_UP(KEPT8(0, 3, 2, 2, 1, 1, 1, 1), KEPT8(0, 7, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4));
	const vec times = LOOK_UP(KEPT8(0, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1),
		KEPT8(0, -128, 64, 64, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16));
	const vec rest = LOOK_UP(KEPT8(0, 16, 32, 32, 64, 64, 64, 64, -128, -128, -128, -128, -128, -128, -128, -128),
		KEPT8(0, 1, 2, 2, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8));
#undef LOOK_UP
	v.range = wasm_i16x8_mul(v.range, times);
	v.moves = wasm_i16x8_add(v.moves, moves);
	v.unit = wasm_u16x8_shr(wasm_i16x8_mul(v.unit, rest), 7);
	return v;
}

/* The next bool is zero in the first part of the intervals, which stays in v.
 * Returns the other part. */
INLINE Intervals
split(Intervals *v, vec chance)
{
	const vec one = SPLAT16(1);
	const vec size = wasm_i16x8_add(wasm_u16x8_shr(wasm_i16x8_mul(wasm_i16x8_sub(v->range, one), chance), 8), one);
	Intervals ones = *v;
	ones.least = wasm_i16x8_add(v->least, wasm_i16x8_mul(size, v->unit));
	ones.range = wasm_i16x8_sub(v->range, size);
	v->range = size;
	*v = stretched(*v);
	return stretched(ones);
}

/* Put four answers for each of eight rows into a table. `low` has the lower halves. */
INLINE void
put_answers(char *to, int distance, const vec least[4], const vec low[4])
PROMISE(
	needs((distance == 16 || distance == 32) && object(to, 7 * distance + 16) && object(least, 4 * sizeof(vec)) && object(low, 4 * sizeof(vec)))
	writes(bytes(to, 7 * distance + 16))
)
{
	for (int half = 0; half < 2; half++) {
		char *const at = to + half * 4 * distance;
#define WORDS(i) (half ? zip_high16(low[i], least[i]) : zip_low16(low[i], least[i]))
		const vec a = WORDS(0), b = WORDS(1), c = WORDS(2), d = WORDS(3);
#undef WORDS
		const vec e = zip_low32(a, b), f = zip_low32(c, d), g = zip_high32(a, b), h = zip_high32(c, d);
		wasm_v128_store(at, low_halves(e, f));
		wasm_v128_store(at + distance, high_halves(e, f));
		wasm_v128_store(at + 2 * distance, low_halves(g, h));
		wasm_v128_store(at + 3 * distance, high_halves(g, h));
	}
}

/* The place of a range in a table, from this bit on */
INLINE vec
place_of(vec range, int bit)
{
	return wasm_i16x8_shl(wasm_v128_and(range, SPLAT16(127)), bit);
}

/* The answers of Small, for eight ranges
 * Meaning: formula lossy_answers lossy_put */
INLINE void
make_small(Answer *to, int distance, vec range, const uint8_t *p, int context, int can_end)
PROMISE(
	needs((distance == 16 || distance == 32) && object(to, 7 * distance + 16) && object(p, 3) && context >= 0 && context <= 2)
	writes(VP8_TABLE_BYTES(to, 7 * distance + 16))
	VP8_MEANS(
		needs(VP8_BAND_CHANCES(p, context, 3) && can_end == (distance == 16 || context > 0) && said_tables.band >= (distance == 32))
		needs(distance == 16 ? said_tables.band == VP8_START && EIGHT(VP8_FIRST_PLACE, to, range, context) : EIGHT(VP8_NEXT_PLACE, to, range, context))
		gives(VP8_MAKES(to, distance))
	)
)
{
	enum { ROW = 5, LEVEL = 14 };
	const vec none = wasm_i16x8_const_splat(0);
	Intervals v = { none, range, none, wasm_i16x8_const_splat(256) };
	if (can_end)
		v = split(&v, wasm_i16x8_splat(p[0]));
	Intervals ones = split(&v, wasm_i16x8_splat(p[1]));
	const Intervals start = ones, large = split(&ones, wasm_i16x8_splat(p[2]));
	/* The sign splits the interval into halves. */
	const vec half = wasm_u16x8_shr(wasm_i16x8_add(ones.range, SPLAT16(1)), 1), exact = wasm_i16x8_ne(ones.unit, none);
	const vec minus = wasm_i16x8_add(ones.least, wasm_i16x8_mul(half, ones.unit)), moves = wasm_i16x8_add(ones.moves, SPLAT16(1));
#define ROW_OF(half) wasm_i16x8_shl(wasm_i16x8_add(half, SPLAT16(AFTER_ONE - 64)), ROW)
	const vec context_row = wasm_i16x8_splat(context << 11);
#define CHOOSE(a, b) wasm_v128_bitselect(a, b, exact)
	const vec least[4] = { v.least, CHOOSE(ones.least, start.least), CHOOSE(minus, start.least), CHOOSE(large.least, start.least) };
	const vec low[4] = {
		wasm_v128_or(place_of(v.range, ROW), v.moves),
		wasm_v128_or(wasm_v128_or(wasm_i16x8_const_splat(1 << LEVEL), ROW_OF(half)), moves),
		wasm_v128_or(wasm_v128_or(wasm_i16x8_const_splat(-1 * (1 << LEVEL)), ROW_OF(wasm_i16x8_sub(ones.range, half))), moves),
		wasm_v128_or(context_row, CHOOSE(wasm_v128_or(place_of(large.range, 4), large.moves),
			wasm_v128_or(wasm_v128_or(place_of(start.range, 4), start.moves), wasm_i16x8_const_splat(-INEXACT)))),
	};
#undef CHOOSE
#undef ROW_OF
	put_answers((char *) to, distance, least, low);
}

/* The answers of Large, for eight ranges
 * Meaning: formula lossy_answers2 lossy_put */
INLINE void
make_large(Large *to, vec range, const uint8_t *p)
PROMISE(
	needs(object(to, 8 * sizeof(Large)) && object(p, 6)) writes(VP8_TABLE_BYTES(to, 8 * sizeof(Large)))
	VP8_MEANS(
		needs(VP8_BAND_CHANCES(p, said_tables.context, 6) && EIGHT(VP8_LARGE_PLACE, to, range, said_tables.context))
		gives(VP8_MAKES(to, 16))
	)
)
{
	enum { RANGE = 5, LEVEL = 13 };
	const vec none = wasm_i16x8_const_splat(0);
	Intervals two = { none, range, none, wasm_i16x8_const_splat(256) };
	const Intervals huge = split(&two, wasm_i16x8_splat(p[3]));
	Intervals three = split(&two, wasm_i16x8_splat(p[4]));
	const vec exact = wasm_i16x8_ne(three.unit, none);
	const Intervals four = split(&three, wasm_i16x8_splat(p[5]));
#define LOW(v) wasm_v128_or(place_of(v.range, RANGE), v.moves)
	const vec least[4] = { two.least, three.least, four.least, wasm_v128_and(huge.least, exact) };
	const vec low[4] = {
		wasm_v128_or(LOW(two), wasm_i16x8_const_splat(2 << LEVEL)),
		wasm_v128_or(LOW(three), wasm_i16x8_const_splat(3 << LEVEL)),
		wasm_v128_or(LOW(four), wasm_i16x8_const_splat(-(4 << LEVEL))),
		wasm_v128_bitselect(LOW(huge), wasm_v128_or(place_of(range, RANGE), wasm_i16x8_const_splat(-INEXACT)), exact),
	};
#undef LOW
	put_answers((char *) to, sizeof(*to), least, low);
}

/* Reading takes the probabilities from the same place as the tables.
 * Meaning: formula lossy_chances */
INLINE void
keep_chances(Chances *to, const Chances chances[8])
PROMISE(
	needs(object(to, CHANCES_SIZE) && object(chances, CHANCES_SIZE))
	writes(VP8_CHANCE_BYTES(to, CHANCES_SIZE))
	VP8_MEANS(needs(VP8_CHANCES(chances, said.kind) && __CPROVER_POINTER_OFFSET(to) == offsetof(Tables, chances)) gives(said_tables.chance == 1))
)
{
	memcpy(to, chances, CHANCES_SIZE);
}

/* For a range: if the next 32 bits are less than this, four blocks behind each other have no levels. The first bool of
 * each one says so, with the same chance. A 0 only makes the range smaller, and the bits move by up to 7 places. So 24 +
 * 8 bits are enough for all four. */
INLINE uint32_t
end_of_four(uint32_t range, uint32_t chance)
PROMISE(needs(range >= 128 && range <= 255 && chance <= 255) writes())
{
	int place = 24;
	for (int i = 0; i < 3; i++)
	LOOP(
		writes(i, range, place)
		keeps(i >= 0 && i <= 3 && range >= 128 && range <= 255 && place <= 24 && place >= 24 - 7 * i)
		lessens(3 - i)
	)
	{
		const uint32_t end = 1 + ((range - 1) * chance >> 8);
		const int moves = __builtin_clz(end) - 24;
		range = end << moves;
		place -= moves;
	}
	return (1 + ((range - 1) * chance >> 8)) << place;
}

/* The same for all ranges. There is no context 3, so its place in the first table is free.
 * Meaning: formula lossy_four_ends */
STEP void
four_ends(Small first[128], uint32_t chance)
PROMISE(
	needs(object(first, CONTEXT_SIZE) && chance <= 255)
	writes(VP8_TABLE_BYTES(first, 128 * sizeof(uint32_t)))
	VP8_MEANS(
		needs(__CPROVER_POINTER_OFFSET(first) == offsetof(Tables, first[3]))
		needs(any_chance != VP8_CHANCE(said.kind, said.kind == WITHOUT_FIRST, 0, SAYS_MORE) || chance == any_probability)
		writes(said_tables.four)
		gives(said_tables.four == 1)
		gives(said_tables.row == (VP8_HAS_BYTE(said.kind) && VP8_BYTE(said.kind) >= __CPROVER_POINTER_OFFSET(first) &&
			VP8_BYTE(said.kind) - __CPROVER_POINTER_OFFSET(first) < 512 ? 0 : before(said_tables.row)))
	)
)
{
	for (uint32_t i = 0; i < 128; i++)
	LOOP(writes(i, bytes(first, 128 * sizeof(uint32_t))) keeps(i <= 128) lessens(128 - i))
	{
		const uint32_t end = end_of_four(128 + i, chance);
		memcpy((char *) first + i * sizeof(end), &end, sizeof(end));
	}
}

/* Fill the tables for a kind of blocks.
 * Meaning: values */
STEP void
level_tables(Tables *t, const Chances chances[8], int first_band)
PROMISE(
	needs(TABLES(t) && object(chances, CHANCES_SIZE) && first_band >= 0 && first_band <= 1)
	writes(VP8_TABLE_BYTES(t, TABLES_SIZE))
	VP8_MEANS(
		needs(said.kind >= 0 && said.kind < KINDS && first_band == (said.kind == WITHOUT_FIRST) && VP8_CHANCES(chances, said.kind))
		writes(said_tables)
		gives(VP8_TABLES(t, said.kind))
	)
)
{
	vp8_says_tables();
	keep_chances(t->chances, chances);
	for (int band = first_band; band < 8; band++)
	LOOP(
		writes(band, VP8_TABLE_BYTES(t, TABLES_SIZE) VP8_ALSO(said_tables)) keeps(band >= first_band && band <= 8)
		VP8_MEANS(keeps(VP8_MADE(band, 0, 0)))
		lessens(8 - band)
	)
		for (int context = 0; context < 3; context++)
		LOOP(
			writes(context, VP8_TABLE_BYTES(t, TABLES_SIZE) VP8_ALSO(said_tables)) keeps(context >= 0 && context <= 3)
			VP8_MEANS(keeps(VP8_MADE(band, context, 0)))
			lessens(3 - context)
		)
		{
			vp8_says_row(band, context);
			const uint8_t *const p = chances[band][context];
			const vec start = wasm_i16x8_const(128, 129, 130, 131, 132, 133, 134, 135);
			Small (*const next)[2] = band == first_band ? NULL : t->next[(band - 1) / 2] + (context == 2 ? AFTER_LARGE : context ? AFTER_ONE : 0);
			for (int i = 0; i < 128; i += 8)
			LOOP(
				writes(i, VP8_TABLE_BYTES(t, TABLES_SIZE)) keeps(i >= 0 && i <= 128 && i % 8 == 0)
				VP8_MEANS(keeps(VP8_MADE(band, context, i)))
				lessens(128 - i)
			)
			{
				const vec range = wasm_i16x8_add(start, wasm_i16x8_splat(i));
				if (!next)
					make_small(&t->first[context][i].zero, sizeof(Small), range, p, context, 1);
				else if (!context)
					make_small(&next[i][(band - 1) % 2].zero, ROW_SIZE, range, p, context, 0);
				else if (i < 64)
					make_small(&next[i][(band - 1) % 2].zero, ROW_SIZE, wasm_i16x8_sub(wasm_i16x8_shl(range, 1), wasm_i16x8_const_splat(128)), p, context, 1);
				make_large(&t->large[band][context][i], range, p);
			}
		}
	four_ends(t->first[3], chances[first_band][0][0]);
	vp8_says_tables_end(t);
}

/* ---- Reading with tables ---- */

/* Two answers at this place of the tables, the first one in the lower half */
INLINE uint64_t
two_answers(const char *tables, uint32_t at)
PROMISE(needs(TABLES(tables) && at <= sizeof(Tables) - 8) writes())
{
	uint64_t answers;
	memcpy(&answers, tables + at, 8);
	return answers;
}

INLINE Answer
answer_at(const char *tables, uint32_t at)
{
	Answer answer;
	memcpy(&answer, tables + at, 4);
	return answer;
}

/* Add 32 bits if there are less than 32, or return if there are too few. */
#define REFILL(b, bits, failure) \
	if (!(uint32_t) (bits)) { \
		if ((b)->end - (b)->at < 4) \
			return failure; \
		(b)->value = (bits); \
		vp8_says_filling(b); \
		add_bits(b); \
		vp8_says_filled(b); \
		(bits) = (b)->value; \
	}

/* The bits behind an answer */
INLINE uint64_t
behind(uint64_t value, Answer answer)
{
	return (value - ((uint64_t) (answer & 0xffff0000) << 32)) << (answer & 31);
}

/* Read the rest of a level without a table. It's one from `least` on, which can be
 * 1, 2 or 5. Returns the row for the next one. */
STEP uint32_t
read_huge(Bools *b, uint64_t value, uint32_t range, const uint8_t *chances, int least, int16_t *to)
PROMISE(
	needs(BOOLS(b) && range >= 128 && range <= 255 && least >= 1 && least <= 5 && object(chances, 16) && object(to, sizeof(*to)))
	writes(b->at, b->value, *to)
	gives(PARTITION(b) && returned <= ROWS_MASK)
	VP8_MEANS(
		needs(VP8_READING && VP8_AT(b, value, range) && VP8_ROW_CHANCES(chances, 16))
		needs(least == 1 ? said.question == SAYS_LARGE : least == 2 ? said.question == SAYS_ABOVE_4 : least == 5 && said.question == SAYS_ABOVE_10)
		writes(VP8_SAID)
		gives(said.place == before(said.place) + 1 && said.context > 0 && VP8_AFTER_LEVEL && returned == VP8_NEXT(said_bools.range, said.context))
		gives(VP8_AT(b, b->value, said_bools.range) && said_bools.range >= 128 && said_bools.range <= 255 && VP8_LOADED(b, b->value))
		gives(said.found == (VP8_PLACE(before(said.place)) == any_place ? *to : before(said.found)))
	)
)
{
	Bools s = *b;
	s.value = value;
	s.range = range;
	int level = least;
	if (least > 2)
		level = huge_level(&s, chances, GET_MORE);
	else if (least == 2 || token_bool(&s, chances[2], GET_MORE))
		level = large_level(&s, chances, GET_MORE);
	const int negative = token_bool(&s, 128, GET_MORE);
	*to = negative ? -level : level;
	b->at = s.at;
	b->value = s.value;
	return ((level > 1 ? AFTER_LARGE : AFTER_ONE) - 64 + s.range / 2) * ROW_SIZE;
}

/* Read a level that isn't one of the usual ones. Returns the row for the next one,
 * and puts the next bits into b->value. */
INLINE uint32_t
read_large(Bools *b, uint64_t value, const char *tables, Answer large, int place, int16_t *to)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && place >= 0 && place < 16 && object(to, sizeof(*to)))
	writes(b->at, b->value, *to)
	gives(PARTITION(b) && returned <= ROWS_MASK + ROW_SIZE)
)
{
	const uint32_t at = vp8_large[place] + (large & LARGE_MASK);
	const uint64_t low = two_answers(tables, at), high = two_answers(tables, at + 8);
	const Answer two = low, three = low >> 32, four = high, huge = high >> 32;
	const uint8_t *const chances = (const uint8_t *) tables + offsetof(Tables, chances) + sizeof(Chances) * vp8_bands[place] + 16 * (large >> 11 & 3);
	value = behind(value, large & ~16);
	const uint32_t bits = (uint32_t) (value >> 32) | 0xffff;
	if (large & INEXACT)
		return read_huge(b, value, 128 + (large >> 4 & 127), chances, 1, to);
	if (bits >= huge)
		return read_huge(b, behind(value, huge), 128 + (huge >> 5 & 127), chances, huge & INEXACT ? 2 : 5, to);
	Answer answer = bits >= three ? three : two;
	answer = bits >= four ? four : answer;
	value = behind(value, answer);
	/* The sign splits the range into halves. The first one can be larger by one. That
	 * could only lead behind the last row for a range of 255, which no answer has. */
	const uint32_t range = answer >> 5 & 127, half = (range + 1) >> 1;
	const uint64_t least = (uint64_t) (64 + half) << 56;
	const int negative = value >= least, level = answer >> 13;
	*to = negative ? -(level & 7) : level & 7;
	b->value = (negative ? value - least : value) << 1;
	return (AFTER_LARGE + (negative ? range >> 1 : half)) * ROW_SIZE;
}

/* Where a block is being read */
typedef struct {
	uint64_t value;
	uint32_t next;               /* the row in the table for the next place */
	/* If the bits are less than this, the block ends. So it's also the size of the interval for that. */
	Answer end;
} Token;

/* Read the level for a place of a block, from the table that starts at `from`.
 * Returns 0 if the block ends before it.
 * Meaning: formula lossy_token lossy_interval lossy_places */
INLINE int
read_token(Token *t, Bools *b, const char *tables, uint32_t from, int place, int16_t *block)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && object(t, sizeof(*t)) && object(block, 32) && place >= 0 && place < 16)
	needs(t->next <= ROWS_MASK + ROW_SIZE && from <= sizeof(Tables) - 16 - ROWS_MASK - ROW_SIZE)
	writes(*t, b->at, b->value, bytes(block, 32))
	gives(PARTITION(b) && returned >= 0 && returned <= 1 && t->next <= ROWS_MASK + ROW_SIZE)
	VP8_MEANS(
		needs(VP8_TABLES(tables, said.kind) && VP8_ASKS && said.place == place && from == VP8_FROM(place) && t->next == VP8_ROW)
		needs(VP8_AT(b, t->value, said_bools.range) && (uint32_t) t->value && VP8_LEVELS(block))
		writes(VP8_SAID)
		gives(VP8_LEVELS(block) && said_bools.at == b->at && VP8_LOADED(b, t->value))
		gives(VP8_UNREAD && ((returned && !place) || block[0] == before(block[0])))
		gives(returned ? said.place == place + 1 && VP8_AFTER_LEVEL && said_bools.value == t->value && t->next == VP8_NEXT(said_bools.range, said.context) :
			said.status == VP8_COMPLETE && said.place == place && (uint32_t) t->value && VP8_BEHIND_END(t))
	)
)
{
	const uint64_t low = two_answers(tables, from + t->next), high = two_answers(tables, from + t->next + 8);
	const uint32_t bits = (uint32_t) (t->value >> 32) | 0xffff;
	/* The upper halves of these don't matter. */
	const uint64_t plus = low >> 32;
	uint64_t answer = bits >= plus ? plus : low;
	IN_ORDER(answer);
	answer = bits >= (uint32_t) high ? high : answer;
	IN_ORDER(answer);
	t->end = low;
	if (bits < t->end)
		return 0;
	int16_t *const to = block + vp8_scan[place];
	if (bits < high >> 32) {
		t->value = behind(t->value, answer);
		*to = (int16_t) answer >> 14;
		t->next = answer & ROWS_MASK;
	}
	else {
		t->next = read_large(b, t->value, tables, high >> 32, place, to);
		t->value = b->value;
	}
	return 1;
}

/* Read the levels of a block from place 0 or 1 on. t->next is its place in the first
 * table. Returns whether it has levels, or TOO_FEW near the end of the data. Then
 * t->end is the size of the range, in the highest byte.
 *
 * The first places, which are frequent, have code of their own. For all of them, it
 * would not fit into the caches for code. */
enum { TOO_FEW = -1 };
INLINE int
read_block(Token *t, Bools *b, const char *tables, int first, int16_t *block)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && object(t, sizeof(*t)) && object(block, 32) && first >= 0 && first <= 1)
	needs(t->next <= RANGES_MASK + 3 * CONTEXT_SIZE)
	writes(*t, b->at, b->value, bytes(block, 32))
	gives(PARTITION(b) && returned >= TOO_FEW && returned <= MANY)
	VP8_MEANS(
		needs(VP8_TABLES(tables, said.kind) && VP8_BEGINS && said.place == first && t->next == VP8_ROW)
		needs(VP8_AT(b, t->value, said_bools.range) && (uint32_t) t->value && VP8_LEVELS(block))
		writes(VP8_SAID)
		gives(returned == TOO_FEW || (VP8_ENDED && VP8_LEVELS(block) && returned == VP8_KEPT(first)))
		gives(returned == TOO_FEW || (!first && returned) || block[0] == before(block[0]))
		gives(returned == TOO_FEW || (said_bools.at == b->at && VP8_LOADED(b, said_bools.value) && VP8_BEHIND_END(t)))
	)
)
{
	int kept = EMPTY;
	if (first) {
		if (!read_token(t, b, tables, offsetof(Tables, first), 1, block))
			return kept;
	}
	else {
		if (!read_token(t, b, tables, offsetof(Tables, first), 0, block))
			return kept;
		kept = ONE;
		REFILL(b, t->value, TOO_FEW);
		if (!read_token(t, b, tables, vp8_next[1], 1, block))
			return kept;
	}
	kept = MANY;
	REFILL(b, t->value, TOO_FEW);
	if (!read_token(t, b, tables, vp8_next[2], 2, block))
		return kept;
	REFILL(b, t->value, TOO_FEW);
	if (!read_token(t, b, tables, vp8_next[3], 3, block))
		return kept;
	for (int place = 4; place < 16; place++)
	LOOP(
		writes(place, *t, b->at, b->value, bytes(block, 32) VP8_ALSO(VP8_SAID))
		keeps(place >= 4 && place <= 16 && t->next <= ROWS_MASK + ROW_SIZE && PARTITION(b))
		VP8_MEANS(
			keeps(said.place == place && VP8_AFTER_LEVEL && VP8_AT(b, t->value, said_bools.range) && t->next == VP8_NEXT(said_bools.range, said.context))
			keeps(VP8_LOADED(b, t->value) && VP8_LEVELS(block) && block[0] == entered(block[0]))
		)
		lessens(16 - place)
	)
	{
		REFILL(b, t->value, TOO_FEW);
		if (!read_token(t, b, tables, vp8_next[place], place, block))
			return kept;
	}
	/* It also ends here, and the range stays. */
	const uint32_t row = t->next / ROW_SIZE;
	t->end = (128 + (row < AFTER_ONE ? row : 2 * (row % 64))) << 24;
	return kept;
}

/* ---- Macroblocks ---- */

/* 13.3: the context of a block is the number of blocks with levels above and on the
 * left of it. All contexts of a macroblock are in one number, with 2 bits for each
 * block, and the next one always is in the lowest bits. These are the two blocks
 * for which a block counts, if they are in the same macroblock. */
#define RIGHT (1 << 2)
#define BELOW(across) (1 << 2 * (across))
static const uint16_t vp8_counts[BLOCKS] = {
	0,
#define ROW RIGHT | BELOW(4), RIGHT | BELOW(4), RIGHT | BELOW(4), BELOW(4)
	ROW, ROW, ROW, RIGHT, RIGHT, RIGHT, 0,
#undef ROW
	RIGHT | BELOW(2), BELOW(2), RIGHT, 0, RIGHT | BELOW(2), BELOW(2), RIGHT, 0,
};
#undef RIGHT
#undef BELOW

/* The last blocks of a macroblock count for the first ones of the next macroblocks. */
static void
keep_full(uint64_t *above, uint64_t *left, Found found, int large)
{
#define BIT(block) (1ull << 2 * (block))
	const uint64_t full = found | found >> 1, second = large ? full & 1 : 0;
	*above = (large ? second : *above & 1) | (full >> 2 * 12 & (BIT(1) | BIT(2) | BIT(3) | BIT(4))) |
		(full >> 2 * 2 & (BIT(17) | BIT(18) | BIT(21) | BIT(22)));
	*left = (large ? second : *left & 1) | (full >> 2 * 3 & (BIT(1) | BIT(5) | BIT(9) | BIT(13))) |
		(full >> 2 & (BIT(17) | BIT(19) | BIT(21) | BIT(23)));
#undef BIT
}

/* The levels of all blocks of a macroblock */
#define LEVELS_SIZE (BLOCKS * 16 * sizeof(int16_t))
#define IS_BLOCK(p, levels, i) (together(p, levels) && moved(p, levels) == 32 * (i))

/* Where each of the three parts of a macroblock ends */
static const uint8_t vp8_stops[3] = { FIRST_BRIGHTNESS, FIRST_COLOR, BLOCKS };

/* The kind of the blocks in one of these parts */
INLINE int
kind_of(int part, int large)
{
	return part == 0 ? SECOND : part == 2 ? COLOR : large ? WITHOUT_FIRST : COMPLETE;
}

/* Read the levels of a macroblock, one bool after the other. Without a large
 * prediction, there is no block for the first levels.
 * Meaning: no-tables */
STEP Found
read_slowly(const Chances (*chances)[8], Bools *b, int large, uint64_t contexts, int16_t (*levels)[16])
PROMISE(
	needs(BOOLS(b) && object(chances, KINDS * CHANCES_SIZE) && object(levels, LEVELS_SIZE) && large >= 0 && large <= 1)
	writes(READING(b), bytes(levels, LEVELS_SIZE))
	gives(PARTITION(b) && returned >> 2 * BLOCKS == 0)
	VP8_MEANS(
		needs(VP8_BOOLS(b) && VP8_LOADED(b, b->value) && VP8_OUTSIDE(contexts) && VP8_ALL_CHANCES(chances) && VP8_NO_CHANGE((const Changes *) levels))
		writes(VP8_SAID_BLOCKS)
		gives(VP8_BOOLS(b) && returned == said_blocks.found && VP8_ONLY_LEVELS((const Changes *) levels) && VP8_GOES_ON(b, before))
		gives(VP8_BITS_FIT(BLOCKS) && (large || !(returned & 3)))
		gives(said_blocks.next == BLOCKS && said_blocks.large == large && said_blocks.outside == contexts && VP8_CHANGED_BLOCKS(VP8_NO_CHANGE((const Changes *) levels), returned, 0ull))
	)
)
{
	Found found = 0;
	vp8_says_blocks(large, contexts);
	contexts >>= 2 * !large;
	for (int i = !large; i < BLOCKS; i++)
	LOOP(
		writes(i, contexts, found, READING(b), bytes(levels, LEVELS_SIZE) VP8_ALSO(VP8_SAID_BLOCKS))
		keeps(i >= 0 && i <= BLOCKS && found >> 2 * i == 0 && PARTITION(b))
		VP8_MEANS(
			keeps(said_blocks.next == i && said_blocks.large == large && found == said_blocks.found && contexts == VP8_CONTEXTS >> 2 * i)
			keeps(VP8_BOOLS(b) && VP8_OUTSIDE(said_blocks.outside) && said_blocks.outside == entered(said_blocks.outside) && VP8_GOES_ON(b, entered))
			keeps(VP8_EMPTY(levels, i, large) && VP8_KEPT_LEVELS(levels) && VP8_CHANGED_BLOCKS(VP8_NO_LEVEL(levels), found, 0ull))
			keeps(i >= !large && VP8_BITS_FIT(i) && VP8_FIRSTS_ARE(levels, 0) && (large || !(found & 3)))
		)
		lessens(BLOCKS - i)
	)
	{
		const int kind = kind_of((i >= FIRST_BRIGHTNESS) + (i >= FIRST_COLOR), large), first = kind == WITHOUT_FIRST;
		vp8_says_block(i);
		const int end = next_block(b, chances[kind], first, contexts & 3, levels[i]);
		vp8_says_block_end(i, levels[i]);
		if (end > first) {
			contexts += vp8_counts[i];
			found |= (Found) (end > 1 ? MANY : ONE) << 2 * i;
		}
		contexts >>= 2;
	}
	return found;
}

/* What four_ends() has for the range of this row. Meaning: formula lossy_end_at */
INLINE uint32_t
end_at(const char *tables, uint32_t row)
PROMISE(
	needs(TABLES(tables) && row <= RANGES_MASK) writes()
	VP8_MEANS(
		needs(VP8_TABLES(tables, VP8_KIND(said_blocks.next)) && VP8_ROW_IS(row))
		writes(said_four)
		gives(VP8_FOUR_IS(said_bools.range, returned))
	)
)
{
	vp8_says_end_at(tables);
	return answer_at(tables, offsetof(Tables, first[3]) + row / sizeof(Small) * sizeof(uint32_t));
}

/* Are the next four blocks empty, if none of their neighbours has levels? Then the bits move behind them, and t->next is
 * the row for the range. */
INLINE int
four_empty(const Bools *b, Token *t, const char *tables, uint32_t row)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && object(t, sizeof(*t)) && row <= RANGES_MASK)
	writes(t->value, t->next)
	gives(returned >= 0 && returned <= 1 && (!returned || (t->next <= RANGES_MASK && t->next % sizeof(Small) == 0)))
	VP8_MEANS(
		needs(said_blocks.next >= 1 && said_blocks.next <= BLOCKS - 4 && VP8_TABLES(tables, VP8_KIND(said_blocks.next)) && VP8_KIND(said_blocks.next) == VP8_KIND(said_blocks.next + 3))
		needs(VP8_AT(b, t->value, said_bools.range) && VP8_ROW_IS(row) && (uint32_t) t->value && !(VP8_CONTEXTS >> 2 * said_blocks.next & 255))
		writes(VP8_SAID_BLOCKS)
		gives(said_blocks.next == before(said_blocks.next) + 4 * returned && said_blocks.large == before(said_blocks.large))
		gives(said_blocks.found == before(said_blocks.found) && said_blocks.outside == before(said_blocks.outside))
		gives(said_blocks.level == (returned && any_block >= before(said_blocks.next) && any_block < said_blocks.next ? 0 : before(said_blocks.level)))
		gives(said_bools.missing == before(said_bools.missing) && VP8_AT(b, t->value, said_bools.range))
		gives(returned ? VP8_ROW_IS(t->next) && VP8_LOADED(b, t->value) : t->value == before(t->value) && said_bools.range == before(said_bools.range))
	)
)
{
	(void) b;
	const uint32_t end = end_at(tables, row);
	if (t->value >> 32 >= end)
		return 0;
	vp8_says_four_empty(b, t->value);
	const int moves = __builtin_clz(end);
	t->value <<= moves;
	t->next = end << moves >> 20 & RANGES_MASK;
	return 1;
}

/* The last four blocks have no levels, but maybe a first number. */
INLINE void
spread_firsts(int16_t *blocks, int step)
{
#define SPREAD(i) spread_first(blocks + 16 * i, step); vp8_says_changed(said_blocks.next - 4 + i)
	SPREAD(0);
	SPREAD(1);
	SPREAD(2);
	SPREAD(3);
#undef SPREAD
}

/* Which parts of a macroblock get something from these levels: brightness from bit 0
 * on, and colors from bit 1 on. `spread` is what second_transform() returned. */
INLINE int
parts_of(Found found, Found spread)
{
	const uint32_t brightness = found >> 2 * FIRST_BRIGHTNESS | spread;
	return (brightness != 0) | (found >> 2 * FIRST_COLOR != 0) << 1;
}

/* The same with tables, and turn the levels into changes. Each block does that while
 * the processor waits for the levels of the next one. Returns 0 if it comes near the
 * end of the data. Then the changes and bools are wrong.
 * Meaning: no-tables */
STEP int
read_quickly(const Tables *all, Bools *b, const Steps steps[KINDS], int large, uint64_t contexts, int16_t (*levels)[16], Found *found, int *parts)
PROMISE(
	needs(BOOLS(b) && object(all, KINDS * TABLES_SIZE) && object(steps, KINDS * sizeof(Steps)) && large >= 0 && large <= 1)
	needs(object(levels, LEVELS_SIZE) && (uintptr_t) levels % 32 == 0 && object(found, sizeof(*found)) && object(parts, sizeof(*parts)))
	writes(b->at, b->value, b->range, *found, *parts, bytes(levels, LEVELS_SIZE))
	gives(PARTITION(b) && (!returned || (*found >> 2 * BLOCKS == 0 && *parts >= 0 && *parts <= 3)))
	VP8_MEANS(
		needs(VP8_BOOLS(b) && VP8_LOADED(b, b->value) && VP8_OUTSIDE(contexts) && VP8_ALL_TABLES(all) && VP8_NO_CHANGE((const Changes *) levels) && VP8_UNCHANGED)
		writes(VP8_SAID_BLOCKS, VP8_SAID_CHANGES)
		gives(!returned || (VP8_SECOND_IS(1, before(VP8_SECOND_STEP(steps))) &&
			VP8_CHANGE_IS(VP8_IN_CHANGES((const Changes *) levels), before(VP8_ANY_STEP(steps, large)))))
		gives(!returned || (VP8_BOOLS(b) && VP8_LOADED(b, b->value) && *found == said_blocks.found && said_blocks.next == BLOCKS))
		gives(!returned || (said_blocks.large == large && said_blocks.outside == contexts && VP8_CHANGED_PARTS(VP8_NO_CHANGE((const Changes *) levels), *parts)))
		gives(!returned || VP8_PARTS_ARE(*parts))
	)
)
{
	vp8_says_blocks(large, contexts);
	Token t = { .value = b->value };
	REFILL(b, t.value, 0);
	uint32_t row = (b->range - 128) * sizeof(Small);
	int16_t *block = levels[!large];
	/* The contexts are where they select a table. What is found goes to the other end. */
	uint64_t state = (contexts >> 2 * !large) * CONTEXT_SIZE;
	Found spread = 0;
	for (int part = !large; part < 3; part++)
	LOOP(
		writes(part, block, state, t, row, spread, b->at, b->value, bytes(levels, LEVELS_SIZE) VP8_ALSO(VP8_SAID_BLOCKS, VP8_SAID_CHANGES))
		keeps(part >= !large && part <= 3 && IS_BLOCK(block, levels, part == 0 ? 0 : vp8_stops[part - 1]))
		keeps(row <= RANGES_MASK && row % sizeof(Small) == 0 && PARTITION(b))
		VP8_MEANS(
			keeps(said_blocks.next == (part == 0 ? 0 : vp8_stops[part - 1]) && VP8_STATE(state) && VP8_ROW_IS(row) && (uint32_t) t.value)
			keeps(VP8_AT(b, t.value, said_bools.range) && VP8_OUTSIDE(said_blocks.outside) && said_blocks.outside == entered(said_blocks.outside) && said_blocks.large == large)
			keeps(VP8_EMPTY(levels, said_blocks.next, large) && (part != 1 || VP8_KEPT_LEVELS(levels)))
			keeps(VP8_CHANGED_BLOCKS(VP8_NO_LEVEL(levels), said_blocks.found, spread) && (part <= 1 || any_block != 0 || VP8_NO_LEVEL(levels)))
			keeps(VP8_CHANGES_UP_TO(levels, steps, part > 1) && (spread != 0) == VP8_SPREADS && spread >> 32 == 0)
		)
		lessens(3 - part)
	)
	{
		remember(block, levels[0]);
		/* The top bits are about the block before. */
		if (part == 1)
			vp8_says_second(levels[0]);
		if (part == 1 && state >> 62)
			spread = second_transform(levels[0], steps[SECOND], levels + 1);
		int16_t *const stop = levels[vp8_stops[part]];
		const int kind = kind_of(part, large), first = kind == WITHOUT_FIRST;
		const char *const tables = (const char *) &all[kind];
		const vec others = wasm_i16x8_splat(steps[kind][1]), start = wasm_i16x8_replace_lane(others, 0, steps[kind][0]);
		/* Often, a part starts with empty blocks whose neighbours are empty, too. That stays so for the last ones of four if the
		 * first ones are empty. */
		while (part && block != stop && !(state & 255 * CONTEXT_SIZE))
		LOOP(
			writes(block, state, t, row, b->at, b->value, bytes(levels, LEVELS_SIZE) VP8_ALSO(VP8_SAID_BLOCKS, VP8_SAID_CHANGES))
			keeps(together(block, levels) && moved(block, levels) >= (part ? 32 * vp8_stops[part - 1] : 0))
			keeps(moved(block, levels) <= 32 * vp8_stops[part] && (moved(block, levels) - (part ? 32 * vp8_stops[part - 1] : 0)) % 128 == 0)
			keeps(row <= RANGES_MASK && row % sizeof(Small) == 0 && PARTITION(b))
			VP8_MEANS(
				keeps(said_blocks.next == (int) (moved(block, levels) / 32) && VP8_STATE(state) && VP8_ROW_IS(row) && (uint32_t) t.value)
				keeps(VP8_AT(b, t.value, said_bools.range) && VP8_OUTSIDE(said_blocks.outside) && said_blocks.outside == entered(said_blocks.outside) && said_blocks.large == large)
				keeps(VP8_EMPTY(levels, said_blocks.next, large) && (part || VP8_KEPT_LEVELS(levels)))
				keeps(VP8_CHANGED_BLOCKS(VP8_NO_LEVEL(levels), said_blocks.found, spread) && (!part || any_block != 0 || VP8_NO_LEVEL(levels)))
				keeps(VP8_CHANGES_UP_TO(levels, steps, part > 0) && (spread != 0) == VP8_SPREADS)
			)
			lessens(32 * vp8_stops[part] - moved(block, levels))
		)
		{
			remember(block, levels[0]);
			if (!four_empty(b, &t, tables, row))
				break;
			row = t.next;
			REFILL(b, t.value, 0);
			/* They can still get something from the block of first levels. */
			if (first && spread)
				spread_firsts(block, steps[kind][0]);
			state >>= 8;
			block += 4 * 16;
		}
		if (block == stop)
			continue;
		for (;;)
		LOOP(
			writes(block, state, t, row, b->at, b->value, bytes(levels, LEVELS_SIZE) VP8_ALSO(VP8_SAID_BLOCKS, VP8_SAID_CHANGES))
			keeps(together(block, levels) && moved(block, levels) >= (part ? 32 * vp8_stops[part - 1] : 0))
			keeps(moved(block, levels) < 32 * vp8_stops[part] && moved(block, levels) % 32 == 0)
			keeps(row <= RANGES_MASK && row % sizeof(Small) == 0 && PARTITION(b))
			VP8_MEANS(
				keeps(said_blocks.next == (int) (moved(block, levels) / 32) && VP8_STATE(state) && VP8_ROW_IS(row) && (uint32_t) t.value)
				keeps(VP8_AT(b, t.value, said_bools.range) && VP8_OUTSIDE(said_blocks.outside) && said_blocks.outside == entered(said_blocks.outside) && said_blocks.large == large)
				keeps(VP8_EMPTY(levels, said_blocks.next, large) && (part || VP8_KEPT_LEVELS(levels)))
				keeps(VP8_CHANGED_BLOCKS(VP8_NO_LEVEL(levels), said_blocks.found, spread) && (!part || any_block != 0 || VP8_NO_LEVEL(levels)))
				keeps(VP8_CHANGES_UP_TO(levels, steps, part > 0) && (spread != 0) == VP8_SPREADS)
			)
			lessens(32 * vp8_stops[part] - moved(block, levels))
		)
		{
			remember(block, levels[0]);
			t.next = row + (uint32_t) (state & 3 * CONTEXT_SIZE);
			vp8_says_block((block - levels[0]) / 16);
			const int kept = read_block(&t, b, tables, first, block);
			if (kept == TOO_FEW)
				return 0;
			vp8_says_block_end((block - levels[0]) / 16, block);
			const int moves = __builtin_clzg(t.end, 32);
			t.value <<= moves;
			row = t.end << (moves & 31) >> 20 & RANGES_MASK;
			REFILL(b, t.value, 0);
			if (kept)
				state += vp8_counts[(uint32_t) (block - levels[0]) / 16] * CONTEXT_SIZE;
			state = state >> 2 | (uint64_t) (kept & 3) << 62;
			if (part && (kept || (first && *block)))
				transform_block(block, start, others);
			vp8_says_changed((block - levels[0]) / 16);
			block += 16;
			if (block == stop)
				break;
		}
	}
	b->value = t.value;
	b->range = 128 + row / sizeof(Small);
	*found = state >> (64 - 2 * BLOCKS);
	*parts = parts_of(*found, spread);
	return 1;
}
#undef REFILL

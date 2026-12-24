/* Reads the levels of the frequencies, which VP8 stores as tokens (RFC 6386, 13). */
#pragma once
#include "bools.h"

static const uint8_t vp8_bands[17] = { 0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 0 };

/* ---- One bool after the other ---- */

/* A level above 4, without its sign, when its first bool was read */
INLINE int
huge_level(Bools *b, const uint8_t p[16], How how)
PROMISE(needs(BOOLS(b) && object(p, 16) && (how == GET_MORE || how == CHECKED)) writes(READING(b)) gives(PARTITION(b) && returned >= 5 && returned <= 67 + 2047))
{
	/* For the bits of what is above 11, 19, 35 or 67 */
	static const uint8_t chances[4][11] = {
		{ 173, 148, 140 }, { 176, 155, 140, 135 }, { 180, 157, 141, 134, 130 }, { 254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129 },
	};
	if (!read_bool(b, p[6], how)) {
		if (!read_bool(b, p[7], how))
			return 5 + read_bool(b, 159, how);
		const int high = read_bool(b, 165, how);
		return 7 + 2 * high + read_bool(b, 145, how);
	}
	const int high = read_bool(b, p[8], how), kind = 2 * high + read_bool(b, p[9 + high], how), bits = kind < 3 ? 3 + kind : 11;
	int extra = 0;
	for (int i = 0; i < bits; i++)
	LOOP(writes(i, extra, READING(b)) keeps(i >= 0 && i <= bits && extra >= 0 && extra < 1 << i && PARTITION(b)) lessens(bits - i))
		extra = 2 * extra + read_bool(b, chances[kind][i], how);
	return 3 + (8 << kind) + extra;
}

/* A level above 1, without its sign */
INLINE int
large_level(Bools *b, const uint8_t p[16], How how)
{
	if (read_bool(b, p[3], how))
		return huge_level(b, p, how);
	return !read_bool(b, p[4], how) ? 2 : 3 + read_bool(b, p[5], how);
}

#define BLOCK(levels) object(levels, 16 * sizeof(int16_t))

/* Read the levels of a block from this place on. Returns the place where they end. */
STEP int
next_block(Bools *b, const Chances *chances, int place, int before, int16_t *levels)
PROMISE(
	needs(BOOLS(b) && object(chances, 8 * sizeof(Chances)) && BLOCK(levels) && place >= 0 && place <= 1 && before >= 0 && before <= 3)
	writes(READING(b), bytes(levels, 32))
	gives(PARTITION(b) && returned >= 0 && returned <= 16)
)
{
	while (place < 16)
	LOOP(writes(place, before, READING(b), bytes(levels, 32)) keeps(place >= 0 && place <= 16 && before >= 0 && before <= 3 && PARTITION(b)) lessens(16 - place))
	{
		if (!checked_bool(b, chances[vp8_bands[place]][before][0]))
			return place;
		while (!checked_bool(b, chances[vp8_bands[place]][before][1]))
		LOOP(writes(place, before, READING(b)) keeps(place >= entered(place) && place < 16 && before >= 0 && before <= 3 && PARTITION(b)) lessens(16 - place))
		{
			if (++place == 16)
				return 16;
			before = 0;
		}
		const uint8_t *const p = chances[vp8_bands[place]][before];
		const int level = checked_bool(b, p[2]) ? large_level(b, p, CHECKED) : 1;
		before = level > 1 ? 2 : 1;
		levels[place++] = checked_bool(b, 128) ? -level : level;
	}
	return 16;
}

/* ---- Several bools at once ---- */

/* With tables, see state.h. Some thresholds need more than 16 bits, if the chances are
 * strange. Then `large` or `huge` stands for all answers that are possible, and it
 * has this mark. */
enum { INEXACT = 1 << 15 };

/* Distances in bytes, and the bits of an answer that have them */
enum {
	CONTEXT_SIZE = sizeof(((Tables *) 0)->ends[0]),
	ENDS_MASK = 127 * sizeof(End),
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
#define LOOK_UP(a, b) wasm_v128_or(wasm_i8x16_swizzle(a, high), wasm_i8x16_swizzle(b, v.range))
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

/* The answers of Small, for eight ranges. Those of a first level also get an End. */
INLINE void
make_small(Answer *to, int distance, End *ends, vec range, const uint8_t *p, int context, int can_end)
PROMISE(
	needs((distance == 16 || distance == 32) && object(to, 7 * distance + 16) && object(p, 3) && context >= 0 && context <= 2)
	needs(ends == NULL || object(ends, 8 * sizeof(End)))
	writes(bytes(to, 7 * distance + 16); ends != NULL: bytes(ends, 8 * sizeof(End)))
)
{
	enum { ROW = 5, LEVEL = 14 };
	const vec none = wasm_i16x8_const_splat(0);
	Intervals v = { none, range, none, wasm_i16x8_const_splat(256) };
	if (can_end) {
		const Intervals others = split(&v, wasm_i16x8_splat(p[0]));
		if (ends) {
			const vec low = wasm_v128_or(wasm_i16x8_shl(v.moves, 12), place_of(v.range, 2));
			wasm_v128_store(ends, zip_low16(low, others.least));
			wasm_v128_store(ends + 4, zip_high16(low, others.least));
		}
		v = others;
	}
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

/* The answers of Large, for eight ranges */
INLINE void
make_large(Large *to, vec range, const uint8_t *p)
PROMISE(needs(object(to, 8 * sizeof(Large)) && object(p, 6)) writes(bytes(to, 8 * sizeof(Large))))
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

/* Fill the tables for a kind of blocks. */
STEP void
level_tables(Tables *t, const Chances chances[8], int first_band)
PROMISE(
	needs(object(t, sizeof(Tables)) && object(chances, 8 * sizeof(Chances)) && first_band >= 0 && first_band <= 1)
	writes(bytes(t, sizeof(Tables)))
)
{
	memcpy(t->chances, chances, sizeof(t->chances));
	for (int band = first_band; band < 8; band++)
	COUNTS(band, 8, bytes(t, sizeof(Tables)))
		for (int context = 0; context < 3; context++)
		COUNTS(context, 3, bytes(t, sizeof(Tables)))
		{
			const uint8_t *const p = chances[band][context];
			const vec start = wasm_i16x8_const(128, 129, 130, 131, 132, 133, 134, 135);
			Small (*const next)[2] = band == first_band ? NULL : t->next[(band - 1) / 2] + (context == 2 ? AFTER_LARGE : context ? AFTER_ONE : 0);
			for (int i = 0; i < 128; i += 8)
			LOOP(writes(i, bytes(t, sizeof(Tables))) keeps(i >= 0 && i <= 128 && i % 8 == 0) lessens(128 - i))
			{
				const vec range = wasm_i16x8_add(start, wasm_i16x8_splat(i));
				if (!next)
					make_small(&t->first[context][i].zero, sizeof(Small), t->ends[context] + i, range, p, context, 1);
				else if (!context)
					make_small(&next[i][(band - 1) % 2].zero, ROW_SIZE, NULL, range, p, context, 0);
				else if (i < 64)
					make_small(&next[i][(band - 1) % 2].zero, ROW_SIZE, NULL, wasm_i16x8_sub(wasm_i16x8_shl(range, 1), wasm_i16x8_const_splat(128)), p, context, 1);
				make_large(&t->large[band][context][i], range, p);
			}
		}
}

/* ---- Reading with tables ---- */

#define TABLES(tables) object(tables, sizeof(Tables))

/* Two answers at this place of the tables, the first one in the lower half */
INLINE uint64_t
two_answers(const char *tables, uint32_t at)
PROMISE(needs(TABLES(tables) && at <= sizeof(Tables) - 8) writes())
{
	uint64_t answers;
	memcpy(&answers, tables + at, 8);
	return answers;
}

INLINE End
end_at(const char *tables, uint32_t row)
PROMISE(needs(TABLES(tables) && row < sizeof(((Tables *) 0)->ends)) writes())
{
	End end;
	memcpy(&end, tables + offsetof(Tables, ends) + row, sizeof(end));
	return end;
}

/* The place of a level in its block, and whether this is behind its end. Blocks
 * start at multiples of 32 bytes. */
#define PLACE(p) ((uintptr_t) (p) % 32 / 2)
#define IS_FULL(p) ((uintptr_t) (p) % 32 == 0)

/* Add 32 bits if there are less than 32, or return 0 if there are too few. */
#define REFILL(b, value) \
	if (!(uint32_t) value) { \
		if (b->end - b->at < 4) \
			return 0; \
		b->value = value; \
		add_bits(b); \
		value = b->value; \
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
)
{
	Bools s = *b;
	s.value = value;
	s.range = range;
	int level = least;
	if (least > 2)
		level = huge_level(&s, chances, GET_MORE);
	else if (least == 2 || bool_of(&s, chances[2]))
		level = large_level(&s, chances, GET_MORE);
	const int negative = bool_of(&s, 128);
	*to = negative ? -level : level;
	b->at = s.at;
	b->value = s.value;
	return ((level > 1 ? AFTER_LARGE : AFTER_ONE) - 64 + s.range / 2) * ROW_SIZE;
}

/* Read a level that isn't one of the usual ones. Returns the row for the next one,
 * and puts the next bits into b->value. */
INLINE uint32_t
read_large(Bools *b, uint64_t value, const char *tables, Answer large, int16_t *to)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && object(to, sizeof(*to)) && (uintptr_t) to % 2 == 0)
	writes(b->at, b->value, *to)
	gives(PARTITION(b) && returned <= ROWS_MASK + ROW_SIZE)
)
{
	const uint32_t at = vp8_large[PLACE(to)] + (large & LARGE_MASK);
	const uint64_t low = two_answers(tables, at), high = two_answers(tables, at + 8);
	const Answer two = low, three = low >> 32, four = high, huge = high >> 32;
	const uint8_t *const chances = (const uint8_t *) tables + offsetof(Tables, chances) + sizeof(Chances) * vp8_bands[PLACE(to)] + 16 * (large >> 11 & 3);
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

/* Read a block with levels, whose first one is here. `row` is where its End is.
 * Returns where the next one is, and what was found in the highest bits, or 0 if there
 * are too few bits. The next ones are in b->value. Proof: unwind read_block.0:17 */
STEP uint64_t
read_block(Bools *b, uint64_t value, const char *tables, uint32_t row, int16_t *block, int first)
PROMISE(
	needs(BOOLS(b) && TABLES(tables) && row < 4 * CONTEXT_SIZE && BLOCK(block) && (uintptr_t) block % 32 == 0)
	needs(first >= 0 && first <= 1)
	writes(b->at, b->value, bytes(block, 32))
	gives(PARTITION(b))
)
{
	uint32_t at = offsetof(Tables, first) + sizeof(Small) / sizeof(End) * row;
	int16_t *p = block + first;
	uint64_t low, high;
	for (;;)
	LOOP(
		writes(at, p, value, low, high, b->at, b->value, bytes(block, 32))
		keeps(at <= sizeof(Tables) - 16)
		keeps(together(p, block) && moved(p, block) >= 0 && moved(p, block) < 32 && moved(p, block) % 2 == 0 && PARTITION(b))
		lessens(32 - moved(p, block))
	)
	{
		remember(p, block);
		IN_ORDER(p);
		uint32_t bits;
#define LOOK() \
		low = two_answers(tables, at); \
		bits = (uint32_t) (value >> 32) | 0xffff; \
		if (bits < (uint32_t) low) \
			goto ended; \
		high = two_answers(tables, at + 8)
		LOOK();
		while (bits < high >> 32) {
			/* The upper halves of these don't matter. */
			const uint64_t plus = low >> 32;
			uint64_t answer = bits >= plus ? plus : low;
			answer = bits >= (uint32_t) high ? high : answer;
			IN_ORDER(answer);
			value = behind(value, answer);
			*p++ = (int16_t) answer >> 14;
			at = vp8_next[PLACE(p)] + (answer & ROWS_MASK);
			uint32_t rest = value;
			IN_ORDER(rest);
			if (IS_FULL(p) || !rest)
				goto more;
			LOOK();
		}
#undef LOOK
		const uint32_t next = read_large(b, value, tables, high >> 32, p);
		value = b->value;
		p++;
		at = vp8_next[PLACE(p)] + next;
more:
		REFILL(b, value);
		if (IS_FULL(p)) {
			const uint32_t place = at / ROW_SIZE;
			b->value = value;
			return (uint64_t) MANY << 62 | (place < AFTER_ONE ? place : 2 * (place % 64)) * sizeof(End);
		}
	}
ended:;
	/* This happens if the bits are less than the first value of `zero`. So that's also
	 * the size of this interval. */
	const Answer zero = low;
	const int moves = __builtin_clzg(zero, 32);
	b->value = value << moves;
	return (uint64_t) (PLACE(p) == 1 ? ONE : MANY) << 62 | (zero << (moves & 31) >> 22 & ENDS_MASK);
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
 * prediction, there is no block for the first levels. */
STEP Found
read_slowly(const Chances (*chances)[8], Bools *b, int large, uint64_t contexts, int16_t (*levels)[16])
PROMISE(
	needs(BOOLS(b) && object(chances, KINDS * sizeof(*chances)) && object(levels, LEVELS_SIZE) && large >= 0 && large <= 1)
	writes(READING(b), bytes(levels, LEVELS_SIZE))
	gives(PARTITION(b) && returned >> 2 * BLOCKS == 0)
)
{
	Found found = 0;
	contexts >>= 2 * !large;
	for (int i = !large; i < BLOCKS; i++)
	LOOP(
		writes(i, contexts, found, READING(b), bytes(levels, LEVELS_SIZE))
		keeps(i >= 0 && i <= BLOCKS && found >> 2 * i == 0 && PARTITION(b))
		lessens(BLOCKS - i)
	)
	{
		const int kind = kind_of((i >= FIRST_BRIGHTNESS) + (i >= FIRST_COLOR), large), first = kind == WITHOUT_FIRST;
		const int end = next_block(b, chances[kind], first, contexts & 3, levels[i]);
		if (end > first) {
			contexts += vp8_counts[i];
			found |= (Found) (end > 1 ? MANY : ONE) << 2 * i;
		}
		contexts >>= 2;
	}
	return found;
}

/* The same with tables. Returns 0 if it comes near the end of the data. Then the
 * levels and bools are wrong. */
STEP int
read_quickly(const Tables *all, Bools *b, int large, uint64_t contexts, int16_t (*levels)[16], Found *found)
PROMISE(
	needs(BOOLS(b) && object(all, KINDS * sizeof(Tables)) && large >= 0 && large <= 1 && object(found, sizeof(*found)))
	needs(object(levels, LEVELS_SIZE) && (uintptr_t) levels % 32 == 0)
	writes(b->at, b->value, b->range, *found, bytes(levels, LEVELS_SIZE))
	gives(PARTITION(b) && (!returned || *found >> 2 * BLOCKS == 0))
)
{
	uint64_t value = b->value;
	uint32_t row = (b->range - 128) * sizeof(End);
	int16_t *p = levels[!large];
	/* The contexts are where they select a table of ends. What is found goes to the other end. */
	uint64_t state = (contexts >> 2 * !large) * CONTEXT_SIZE;
	for (int part = !large; part < 3; part++)
	LOOP(
		writes(part, p, state, value, row, b->at, b->value, bytes(levels, LEVELS_SIZE))
		keeps(part >= !large && part <= 3 && IS_BLOCK(p, levels, part == 0 ? 0 : part == 1 ? FIRST_BRIGHTNESS : part == 2 ? FIRST_COLOR : BLOCKS))
		keeps(row <= ENDS_MASK && row % 4 == 0 && PARTITION(b))
		lessens(3 - part)
	)
	{
		remember(p, levels[0]);
		int16_t *const stop = levels[vp8_stops[part]];
		const int kind = kind_of(part, large), first = kind == WITHOUT_FIRST;
		const char *const tables = (const char *) &all[kind];
		for (; p != stop; p += 16)
		LOOP(
			writes(p, state, value, row, b->at, b->value, bytes(levels, LEVELS_SIZE))
			keeps(together(p, levels) && moved(p, levels) >= 0 && moved(p, levels) <= 32 * vp8_stops[part] && moved(p, levels) % 32 == 0)
			keeps(row <= ENDS_MASK && row % 4 == 0 && PARTITION(b))
			lessens(32 * vp8_stops[part] - moved(p, levels))
		)
		{
			remember(p, levels[0]);
			REFILL(b, value);
			row += state & 3 * CONTEXT_SIZE;
			const End end = end_at(tables, row);
			if (value >> 56 < end >> 24) {
				value <<= end >> 12 & 7;
				row = end & ENDS_MASK;
				state >>= 2;
			}
			else {
				const uint64_t next = read_block(b, value, tables, row, p, first);
				if (!next)
					return 0;
				value = b->value;
				row = next & ENDS_MASK;
				state = (state + vp8_counts[(p - levels[0]) / 16] * CONTEXT_SIZE) >> 2 | (next & 3ull << 62);
			}
		}
	}
	REFILL(b, value);
	b->value = value;
	b->range = 128 + row / sizeof(End);
	*found = state >> (64 - 2 * BLOCKS);
	return 1;
}
#undef REFILL
#undef PLACE

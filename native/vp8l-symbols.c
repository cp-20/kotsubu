#include "vp8l-symbols.h"

/* ---- Tables ---- */

/* There are pairs of tables. The first one has a byte for each entry: how many bits
 * the codewords have together, and more from bit 5 on. Or it is SPECIAL: a length, or
 * something that a single look-up doesn't know. The second one has 32 bits: what the
 * loop has to write, or for SPECIAL the entry of build_first_table(). The first tables
 * of all pairs come before the second ones. These are the pairs:
 *
 * WHOLE_COLORS: one for each part of a color where a look-up can start. The second
 *   table has the next bytes, and from bit 5 on is where they end in the pixel, 1 to 4.
 * ONLY_GREEN, GREEN_AND_CACHE: up to three pixels, and from bit 5 on how many. These
 *   are bytes, or places in the cache, which start with 1. */
enum { SPECIAL = 16, PLACE_BITS = 11 };

/* COLORS_AND_CACHE has three tables with 32 bits for each entry instead, one after the
 * other. In all of them, the lowest bits are the number of bits that belong to it.
 *
 * Green: one place in the cache at FIRST_PLACE, and with TWO_PLACES another one at
 *   SECOND_PLACE, where the same one is otherwise. With STOP it is something else:
 *   LITERAL with the green part at GREEN_PART, COPY with the number of extra bits at
 *   EXTRA_BITS and the smallest length at LEAST_LENGTH, or a longer codeword.
 * Other parts of a color: all three where they belong, and the number of bits in the byte
 *   for the green part. This is OTHERS_LONG if a single look-up doesn't know them.
 * Distances: the number of extra bits at MORE_BITS, and the smallest distance in pixels at
 *   LEAST_DISTANCE. The extra bits are already in there if the look-up knows them. All of
 *   the lowest five bits are set if it doesn't know the codeword. */
enum { STOP = 1 << 6, LITERAL = 1 << 7, TWO_PLACES = 1 << 7, COPY = 1 << 8,
	FIRST_PLACE = 8, SECOND_PLACE = 21, GREEN_PART = 24, EXTRA_BITS = 14, LEAST_LENGTH = 19,
	OTHERS_LONG = 0xff00, MORE_BITS = 5, LEAST_DISTANCE = 10, DISTANCE_LONG = 31 };

/* 32 bits at any address */
typedef struct {
	uint32_t v;
} __attribute__((packed, may_alias)) AnyWord;

INLINE uint32_t
load32(const uint8_t *p)
{
	return any_at((const AnyWord *) p).v;
}

INLINE void
store32(uint8_t *p, uint32_t v)
{
	((AnyWord *) p)->v = v;
}

/* Numbers of lengths and distances: the extra bits, and from bit 5 on the smallest one.
 * There are 24 for lengths, and 40 for distances. The other entries are never used, but each
 * copy has at least one pixel, whatever a table says. */
#define TWO(extra) (2u << (extra) | 1) << 5 | (extra), (3u << (extra) | 1) << 5 | (extra)
#define LENGTH_NUMBERS 1 << 5, 2 << 5, 3 << 5, 4 << 5, TWO(1), TWO(2), TWO(3), TWO(4), TWO(5), TWO(6), TWO(7), TWO(8), TWO(9), TWO(10)
static const uint32_t lengths[32] = { LENGTH_NUMBERS, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5 };
static const uint32_t distances[64] = { LENGTH_NUMBERS, TWO(11), TWO(12), TWO(13), TWO(14), TWO(15), TWO(16), TWO(17), TWO(18) };
#undef LENGTH_NUMBERS
#undef TWO

/* In promises: tables with entries for so many bits, and codes from build_first_table() */
#define TABLE_BITS(bits) ((bits) == 8 || (bits) == MOST_LOOP_BITS)
#define COLOR_TABLE_BITS(bits) ((bits) == 8 || (bits) == LARGE_LOOK_UP(COLORS_AND_CACHE))

/* In promises: RFC 9649, 3.6.2.2: a number has a symbol for the smallest one with as many extra bits. */
#define EXTRA_OF(symbol) ((symbol) < 4 ? 0 : ((symbol) - 2) >> 1)
#define LEAST_OF(symbol) ((symbol) < 4 ? (symbol) + 1 : ((2 + ((symbol) & 1)) << EXTRA_OF(symbol)) + 1)
/* What the entries mean. Only the proofs with LOOKS look at that, because it makes the others very large. */
#ifdef LOOKS
/* Any place in the tables of each part. The proofs say something if each one is where the bits behind the codeword
 * of the part before lead. */
anything(any_green);
anything(any_red);
anything(any_blue);
anything(any_alpha);
#define PLACE_IN(part) ((part) == GREEN ? any_green : (part) == RED ? any_red : (part) == BLUE ? any_blue : any_alpha)
#define INSIDE(x) ((x) >= 0 && (x) < 1 << bits)
/* before() reads its place in any case. */
#define PLACE_BEFORE(x) (INSIDE(x) ? (x) : 0)
/* The codeword and its symbol for these bits */
#define SIZE_OF(x) (own[x] & 15)
#define SYMBOL_OF(x) (own[x] >> 4)
/* Whole colors: the pair of tables for a part */
#define SIZES(part, x) tables[((part) << bits) + (x)]
#define VALUES(part, x) (((const AnyWord *) (tables + (4u << bits) + (4 * (part) << bits) + 4 * (x)))->v)
#define PART_RIGHT(part, x, next) (SIZE_OF(x) == TOO_LONG || SYMBOL_OF(x) >= LITERALS ? SIZES(part, x) == SPECIAL && VALUES(part, x) == own[x] : \
	(SIZES(part, x) == (SIZE_OF(x) | ((part) + 1) << 5) && VALUES(part, x) == SYMBOL_OF(x)) || \
	((part) < ALPHA && SIZES((part) + 1, next) >> 5 == 4 && SIZE_OF(x) + (SIZES((part) + 1, next) & 15) <= bits && \
		SIZES(part, x) == (SIZE_OF(x) + (SIZES((part) + 1, next) & 15) | 4 << 5) && VALUES(part, x) == (SYMBOL_OF(x) | VALUES((part) + 1, next) << 8)))
#define PART_MERGED(part) (!INSIDE(PLACE_IN(part)) || ((part) < ALPHA && PLACE_IN((part) + 1) != PLACE_IN(part) >> SIZE_OF(PLACE_IN(part))) || \
	PART_RIGHT(part, PLACE_IN(part), PLACE_IN((part) + 1)))
/* The tables of the parts behind this one don't change. */
#define PART_KEPT(old, part, q, x) ((q) <= (part) || !INSIDE(x) || (SIZES(q, x) == old(SIZES(q, PLACE_BEFORE(x))) && VALUES(q, x) == old(VALUES(q, PLACE_BEFORE(x)))))
#define PARTS_KEPT(old, part) (PART_KEPT(old, part, RED, any_red) && PART_KEPT(old, part, BLUE, any_blue) && PART_KEPT(old, part, ALPHA, any_alpha))
/* COLORS_AND_CACHE: a word of the table, or a part of it */
#define WORD(x) (((const AnyWord *) (table + 4 * (x)))->v)
#define FIELD(word, from, count) ((word) >> (from) & ((1u << (count)) - 1))
#define IS_PLACE(x) (SIZE_OF(x) != TOO_LONG && SYMBOL_OF(x) >= LITERALS + LENGTHS)
/* No code has other symbols. */
#define KNOWN_SYMBOL(x) (SIZE_OF(x) == TOO_LONG || SYMBOL_OF(x) < MOST_SYMBOLS)
#define CACHE_PLACE(x) (SYMBOL_OF(x) - LITERALS - LENGTHS)
#define SECOND_IN(x) ((x) >> SIZE_OF(x))
#define GREEN_RIGHT(x, w) (!KNOWN_SYMBOL(x) || !KNOWN_SYMBOL(SECOND_IN(x)) || (SIZE_OF(x) == TOO_LONG ? (w) == STOP : \
	SYMBOL_OF(x) < LITERALS ? (w) == (SIZE_OF(x) | STOP | LITERAL | (uint32_t) SYMBOL_OF(x) << GREEN_PART) : \
	SYMBOL_OF(x) < LITERALS + LENGTHS ? FIELD(w, 0, 6) == SIZE_OF(x) && ((w) & (STOP | LITERAL | COPY)) == (STOP | COPY) && \
		FIELD(w, EXTRA_BITS, 5) == EXTRA_OF(SYMBOL_OF(x) - LITERALS) && (w) >> LEAST_LENGTH == LEAST_OF(SYMBOL_OF(x) - LITERALS) : \
	((w) & STOP) == 0 && FIELD(w, FIRST_PLACE, 11) == CACHE_PLACE(x) && (!((w) & TWO_PLACES) ? FIELD(w, 0, 6) == SIZE_OF(x) && (w) >> SECOND_PLACE == CACHE_PLACE(x) : \
		IS_PLACE(SECOND_IN(x)) && SIZE_OF(x) + SIZE_OF(SECOND_IN(x)) <= bits && FIELD(w, 0, 6) == SIZE_OF(x) + SIZE_OF(SECOND_IN(x)) && \
		(w) >> SECOND_PLACE == CACHE_PLACE(SECOND_IN(x)))))
/* A part of a color in front of the others: `rest` is what was there for the bits behind it. */
#define PART_AT(shift) ((shift) == 24 ? ALPHA : (shift) == 0 ? BLUE : RED)
#define NEXT_PART(shift) ((shift) == 16 ? any_blue : any_alpha)
#define OTHER_RIGHT(x, w, rest) (SIZE_OF(x) == TOO_LONG || SIZE_OF(x) + FIELD(rest, 8, 8) > bits ? (w) == OTHERS_LONG : \
	(w) == (((rest) & ~OTHERS_LONG) | (uint32_t) SYMBOL_OF(x) << shift | (SIZE_OF(x) + FIELD(rest, 8, 8)) << 8))
#define OTHER_JOINED(old) (!INSIDE(PLACE_IN(PART_AT(shift))) || (!last && NEXT_PART(shift) != SECOND_IN(PLACE_IN(PART_AT(shift)))) || \
	OTHER_RIGHT(PLACE_IN(PART_AT(shift)), WORD(PLACE_IN(PART_AT(shift))), (last ? 0 : old(WORD(PLACE_BEFORE(NEXT_PART(shift)))))))
#define OTHER_KEPT(i) (last || !INSIDE(NEXT_PART(shift)) || (uint32_t) NEXT_PART(shift) >= (i) || WORD(NEXT_PART(shift)) == entered(WORD(PLACE_BEFORE(NEXT_PART(shift)))))
/* Distances: the look-up knows the extra bits, or how many they are, or nothing. There are 22 bits for a distance.
 * Near pixels are less than eight rows away, and no row has more than 16,384 pixels. */
#define NUMBER_IN(x) (LEAST_OF(SYMBOL_OF(x)) + FIELD((x) >> SIZE_OF(x), 0, EXTRA_OF(SYMBOL_OF(x))))
#define DISTANCE_RIGHT(x, w) (FIELD(w, 0, 5) == DISTANCE_LONG || SYMBOL_OF(x) >= DISTANCES || (SIZE_OF(x) != TOO_LONG && \
	(FIELD(w, 0, 5) == SIZE_OF(x) + EXTRA_OF(SYMBOL_OF(x)) && FIELD(w, 0, 5) <= DISTANCE_BITS && FIELD(w, MORE_BITS, 5) == 0 ? \
		(w) >> LEAST_DISTANCE == (NUMBER_IN(x) <= 120 ? (near[NUMBER_IN(x)] / 4 & (1 << 22) - 1) : NUMBER_IN(x) - 120) : \
	FIELD(w, 0, 5) == SIZE_OF(x) && FIELD(w, MORE_BITS, 5) == EXTRA_OF(SYMBOL_OF(x)) && LEAST_OF(SYMBOL_OF(x)) > 120 && \
		(w) >> LEAST_DISTANCE == LEAST_OF(SYMBOL_OF(x)) - 120)))
#define DISTANCES_BELOW(i) (any_green < 0 || (uint32_t) any_green >= (i) || DISTANCE_RIGHT(any_green, WORD(any_green)))
#define RIGHT_BELOW(i, x, right) (!INSIDE(x) || (uint32_t) (x) >= (i) || (right))
#define RIGHT_FROM(i, x, right) (!INSIDE(x) || (uint32_t) (x) < (i) || (right))
#define LOOK_BITS(large) (bits == (LOOKS ? (large) : 8))
/* All tables together: `its` has what the tables of build_first_table() say at these places. */
extern uint32_t its[4];
#define ITS , whole(its) BUILT
/* `own` is the table of this code. */
#define IS_FROM(part) __CPROVER_assert(BUILT_FROM(&codes[part]), "the table belongs to this code")
#define ITS_SIZE(part) (its[part] & 15)
#define ITS_SYMBOL(part) (its[part] >> 4)
#define IS_BYTE(part) (ITS_SIZE(part) != TOO_LONG && ITS_SYMBOL(part) < LITERALS)
#define LINKED(part) (INSIDE(PLACE_IN(part)) && ((part) == ALPHA || PLACE_IN((part) + 1) == PLACE_IN(part) >> ITS_SIZE(part)))
#define FROM(part, F) ((GREEN < (part) || F(GREEN)) && (RED < (part) || F(RED)) && (BLUE < (part) || F(BLUE)) && F(ALPHA))
#define ADD_FROM(part, F) ((GREEN < (part) ? 0 : F(part, GREEN)) + (RED < (part) ? 0 : F(part, RED)) + (BLUE < (part) ? 0 : F(part, BLUE)) + F(part, ALPHA))
#define ONE_SIZE(part, q) ITS_SIZE(q)
#define ONE_BYTE_OF(part, q) (ITS_SYMBOL(q) << 8 * ((q) - (part) & 3))
#define WHOLE_RIGHT(part) (!FROM(part, LINKED) || (!IS_BYTE(part) ? SIZES(part, PLACE_IN(part)) == SPECIAL && VALUES(part, PLACE_IN(part)) == its[part] : \
	(SIZES(part, PLACE_IN(part)) == (ITS_SIZE(part) | ((part) + 1) << 5) && VALUES(part, PLACE_IN(part)) == ITS_SYMBOL(part)) || \
	(FROM(part, IS_BYTE) && ADD_FROM(part, ONE_SIZE) <= (uint32_t) bits && SIZES(part, PLACE_IN(part)) == (ADD_FROM(part, ONE_SIZE) | 4 << 5) && \
		VALUES(part, PLACE_IN(part)) == ADD_FROM(part, ONE_BYTE_OF))))
#define OTHERS_RIGHT(w) (!FROM(RED, LINKED) || (w) == OTHERS_LONG || (ITS_SIZE(RED) != TOO_LONG && ITS_SIZE(BLUE) != TOO_LONG && ITS_SIZE(ALPHA) != TOO_LONG && \
	ADD_FROM(RED, ONE_SIZE) <= (uint32_t) bits && (!FROM(RED, IS_BYTE) || \
	(w) == (ITS_SYMBOL(ALPHA) << 24 | ITS_SYMBOL(RED) << 16 | ITS_SYMBOL(BLUE) | ADD_FROM(RED, ONE_SIZE) << 8))))
#define NOTE(part) IS_FROM(part); its[part] = INSIDE(PLACE_IN(part)) ? own[PLACE_IN(part)] : 0
#else
#define DISTANCES_BELOW(i) 1
#define NOTE(part) (void) 0
#define IS_FROM(part) (void) 0
#define ITS
#define LOOK_BITS(large) 1
#define WHOLE_RIGHT(part) 1
#define OTHERS_RIGHT(w) 1
#define PART_MERGED(part) 1
#define PARTS_KEPT(old, part) 1
#define OTHER_JOINED(old) 1
#define OTHER_KEPT(i) 1
#define RIGHT_BELOW(i, x, right) 1
#define RIGHT_FROM(i, x, right) 1
#endif

/* The tables for a part of a color. The codes for it are in `own`. The next part comes
 * from the tables behind these, if all of the rest of the pixel fits. */
/* Proof: z3; cases LOOKS */
static void
merge_parts(uint8_t *tables, const uint16_t *own, int part, uint32_t bits)
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(TABLE_BITS(bits) && part >= GREEN && part <= ALPHA && object(tables, 20 << bits) && object(own, 2 << bits))
	writes(bytes(tables, 20 << bits))
	gives(PART_MERGED(part))
	gives(PARTS_KEPT(before, part))
)
{
	const uint32_t count = 1u << bits;
	uint8_t *const sizes = tables + part * count, *const values = tables + 4 * count + 4 * part * count;
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(tables, 20 << bits))
		keeps(i <= count)
		keeps(RIGHT_BELOW(i, PLACE_IN(part), PART_MERGED(part)))
		keeps(PARTS_KEPT(entered, part))
		lessens(count - i)
	)
	{
		const uint32_t entry = own[i], size = entry & 15, symbol = entry >> 4;
		const int special = size == TOO_LONG || symbol >= LITERALS;
		uint32_t all = size | (part + 1) << 5, value = symbol;
		if (part < ALPHA) {
			const uint32_t rest = i >> size, more = sizes[count + rest], both = size + (more & 15);
			if (more >> 5 == 4 && both <= bits) {
				all = both | 4 << 5;
				value |= load32(values + 4 * (count + rest)) << 8;
			}
		}
		sizes[i] = special ? SPECIAL : all;
		store32(values + 4 * i, special ? entry : value);
	}
}

/* In proofs: 1 more for a large table, and 2 more for places in the cache. Only the proof of merge_pixels() itself
 * has this number, and what the table contains. No caller needs that, and it would make their proofs very large. */
#ifdef PIXEL_TABLE
/* Any bits for a look-up, those behind their first codeword, and those behind the second one. The last two
 * have names, because look-ups inside of look-ups would make the proof slow. */
anything(any_look);
anything(any_second);
anything(any_third);
#define SIZE_OF(x) (own[x] & 15)
/* This codeword is a pixel with this number. */
#define NUMBER_OF(x) ((own[x] >> 4) - first + least)
#define IS_PIXEL(x) (SIZE_OF(x) != TOO_LONG && own[x] >> 4 >= first && NUMBER_OF(x) >> width == 0)
/* What the pair of tables has there: the bits of so many pixels, and their numbers */
#define VALUE_AT(x) (((const AnyWord *) (tables + (1u << bits) + 4 * (x)))->v)
#define HAS(x, n, size, value) (((n) == 1 || (size) <= bits) && tables[x] == ((size) | (n) << 5) && VALUE_AT(x) == (value))
#define HAS_ONE(x) HAS(x, 1, SIZE_OF(x), NUMBER_OF(x))
#define HAS_TWO(x, y) (IS_PIXEL(y) && HAS(x, 2, SIZE_OF(x) + SIZE_OF(y), NUMBER_OF(x) | NUMBER_OF(y) << width))
/* The third number has less than `width` bits if these are 11, so it has to be small enough. */
#define HAS_THREE(x, y, z) (IS_PIXEL(y) && IS_PIXEL(z) && NUMBER_OF(z) >> (32 - 2 * width) == 0 && HAS(x, 3, SIZE_OF(x) + SIZE_OF(y) + SIZE_OF(z), \
	NUMBER_OF(x) | NUMBER_OF(y) << width | NUMBER_OF(z) << width << width))
#define NOT_SPECIAL(x, right) (IS_PIXEL(x) ? tables[x] >> 5 >= 1 && tables[x] >> 5 <= 3 && (right) : tables[x] == SPECIAL && VALUE_AT(x) == own[x])
/* The same as with one look-up after the other */
#define NO_LOOK (any_look < 0 || any_look >= 1 << bits || any_second != any_look >> SIZE_OF(any_look) || any_third != any_second >> SIZE_OF(any_second))
#define LOOK_RIGHT (NO_LOOK || \
	NOT_SPECIAL(any_look, HAS_ONE(any_look) || HAS_TWO(any_look, any_second) || HAS_THREE(any_look, any_second, any_third)))
/* That needs only these from the other places. */
#define REST_RIGHT (NO_LOOK || \
	(NOT_SPECIAL(any_second, tables[any_second] >> 5 == 3 || HAS_ONE(any_second) || HAS_TWO(any_second, any_third)) && \
	NOT_SPECIAL(any_third, tables[any_third] >> 5 > 1 || HAS_ONE(any_third))))
#define DONE_BEFORE(i, x, right) (NO_LOOK || (uint32_t) (x) >= (i) || (right))
#else
#define PIXEL_TABLE ((bits == MOST_LOOP_BITS) + 2 * (width == PLACE_BITS))
#define LOOK_RIGHT 1
#define REST_RIGHT 1
#define DONE_BEFORE(i, x, right) 1
#endif
/* Pixels with a single symbol, which are those from `first` on. This one becomes the
 * number `least`, and all of them have `width` bits. */
/* Proof: z3; cases PIXEL_TABLE:4 */
static void
merge_pixels(uint8_t *tables, const uint16_t *own, uint32_t bits, uint32_t first, uint32_t least, uint32_t width)
PROMISE(
	needs(bits == (PIXEL_TABLE & 1 ? MOST_LOOP_BITS : 8) && width == (PIXEL_TABLE >> 1 ? PLACE_BITS : 8))
	needs(first == (PIXEL_TABLE >> 1 ? LITERALS + LENGTHS : 0) && least == PIXEL_TABLE >> 1 && object(tables, 5 << bits) && object(own, 2 << bits))
	writes(bytes(tables, 5 << bits))
	gives(LOOK_RIGHT)
)
{
	const uint32_t count = 1u << bits;
	uint8_t *const sizes = tables, *const values = tables + count;
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(tables, 5 << bits))
		keeps(i <= count)
		keeps(DONE_BEFORE(i, any_look, NOT_SPECIAL(any_look, HAS_ONE(any_look))))
		keeps(DONE_BEFORE(i, any_second, NOT_SPECIAL(any_second, HAS_ONE(any_second))))
		keeps(DONE_BEFORE(i, any_third, NOT_SPECIAL(any_third, HAS_ONE(any_third))))
		lessens(count - i)
	)
	{
		const uint32_t entry = own[i], size = entry & 15, symbol = entry >> 4, number = symbol - first + least;
		const int special = size == TOO_LONG || symbol < first || number >> width;
		sizes[i] = special ? SPECIAL : size | 1 << 5;
		store32(values + 4 * i, special ? entry : number);
	}
	/* Put another one in front of those which have n already. These are in front of
	 * the entry, so they are still the old ones. */
	for (uint32_t n = 1; n < 3; n++)
	LOOP(
		writes(n, bytes(tables, 5 << bits))
		keeps(n >= 1 && n <= 3)
		keeps(LOOK_RIGHT)
		keeps(REST_RIGHT)
		lessens(3 - n)
	)
		for (uint32_t i = count; i--;)
		LOOP(
			writes(i, bytes(tables, 5 << bits))
			keeps(i <= count)
			keeps(LOOK_RIGHT)
			keeps(REST_RIGHT)
			lessens(i)
		)
		{
			const uint32_t entry = own[i], size = entry & 15, rest = i >> size, more = sizes[rest];
			const uint32_t value = load32(values + 4 * rest), both = size + (more & 15);
			if (sizes[i] != SPECIAL && more >> 5 == n && both <= bits && !(value >> (32 - width))) {
				sizes[i] = both | (n + 1) << 5;
				store32(values + 4 * i, ((entry >> 4) - first + least) | value << width);
			}
		}
}

/* The first table for COLORS_AND_CACHE */
/* Proof: z3; cases LOOKS */
static void
join_places(uint8_t *table, const uint16_t *own, uint32_t bits)
PROMISE(
	needs(LOOK_BITS(LARGE_LOOK_UP(COLORS_AND_CACHE)))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << bits))
	writes(bytes(table, 4 << bits))
	gives(RIGHT_FROM(0, any_green, GREEN_RIGHT(any_green, WORD(any_green))))
)
{
	for (uint32_t i = 0; i < 1u << bits; i++)
	LOOP(
		writes(i, bytes(table, 4 << bits))
		keeps(i <= 1u << bits)
		keeps(RIGHT_BELOW(i, any_green, GREEN_RIGHT(any_green, WORD(any_green))))
		lessens((1u << bits) - i)
	)
	{
		const uint32_t entry = own[i], size = entry & 15, symbol = entry >> 4, place = symbol - LITERALS - LENGTHS;
		uint32_t all;
		if (size == TOO_LONG)
			all = STOP;
		else if (symbol < LITERALS)
			all = size | STOP | LITERAL | symbol << GREEN_PART;
		else if (symbol < LITERALS + LENGTHS)
			all = size | STOP | COPY | (lengths[symbol - LITERALS] & 31) << EXTRA_BITS | lengths[symbol - LITERALS] >> 5 << LEAST_LENGTH;
		else {
			/* The bits behind the first place can be enough for another one. */
			const uint32_t next = own[i >> size], both = size + (next & 15), second = (next >> 4) - LITERALS - LENGTHS;
			all = size | (place & 2047) << FIRST_PLACE | place << SECOND_PLACE;
			if ((next & 15) != TOO_LONG && next >> 4 >= LITERALS + LENGTHS && both <= bits)
				all = both | TWO_PLACES | (place & 2047) << FIRST_PLACE | second << SECOND_PLACE;
		}
		store32(table + 4 * i, all);
	}
}

/* Put a part of a color in front of those in the second table for COLORS_AND_CACHE, if
 * all of them fit. Nothing is there before the last one. */
/* Proof: z3; cases LOOKS */
static void
join_others(uint8_t *table, const uint16_t *own, uint32_t bits, int shift, int last)
PROMISE(
	needs(LOOK_BITS(LARGE_LOOK_UP(COLORS_AND_CACHE)))
	needs(COLOR_TABLE_BITS(bits) && (last ? shift == 24 : shift == 0 || shift == 16) && object(table, 4 << bits) && object(own, 2 << bits))
	writes(bytes(table, 4 << bits))
	gives(OTHER_JOINED(before))
)
{
	/* The rest is in front of the entry, so it is still the old one. */
	for (uint32_t i = 1u << bits; i--;)
	LOOP(
		writes(i, bytes(table, 4 << bits))
		keeps(i <= 1u << bits)
		keeps(OTHER_KEPT(i))
		keeps(RIGHT_FROM(i, PLACE_IN(PART_AT(shift)), OTHER_JOINED(entered)))
		lessens(i)
	)
	{
		const uint32_t entry = own[i], size = entry & 15, rest = last ? 0 : load32(table + 4 * (i >> size));
		const uint32_t all = size + (rest >> 8 & 255);
		const int fits = size != TOO_LONG && all <= bits;
		store32(table + 4 * i, fits ? (rest & ~OTHERS_LONG) | entry >> 4 << shift | all << 8 : OTHERS_LONG);
	}
}

/* The third table for COLORS_AND_CACHE */
/* Proof: z3; cases LOOKS:1 */
static void
join_distances(uint8_t *table, const uint16_t *own, const uint32_t *near)
PROMISE(
	needs(object(table, 4 << DISTANCE_BITS) && object(own, 2 << DISTANCE_BITS) && object(near, 512))
	writes(bytes(table, 4 << DISTANCE_BITS))
	gives(DISTANCES_BELOW(1u << DISTANCE_BITS))
)
{
	for (uint32_t i = 0; i < 1 << DISTANCE_BITS; i++)
	LOOP(
		writes(i, bytes(table, 4 << DISTANCE_BITS))
		keeps(i <= 1 << DISTANCE_BITS)
		keeps(DISTANCES_BELOW(i))
		lessens((1 << DISTANCE_BITS) - i)
	)
	{
		const uint32_t entry = own[i], size = entry & 15, base = distances[entry >> 4 & 63], more = base & 31;
		uint32_t all = DISTANCE_LONG;
		if (size != TOO_LONG && size + more <= DISTANCE_BITS) {
			const uint32_t number = (base >> 5) + (i >> size & ((1u << more) - 1));
			all = (size + more) | (number <= 120 ? near[number] / 4 : number - 120) << LEAST_DISTANCE;
		}
		else if (size != TOO_LONG && base >> 5 > 120)
			all = size | more << MORE_BITS | ((base >> 5) - 120) << LEAST_DISTANCE;
		store32(table + 4 * i, all);
	}
}

/* All tables for WHOLE_COLORS. The entries say the same as one look-up after the other. */
/* Proof: z3; cases LOOKS; unwind build_colors.0:5 */
static void
build_colors(uint8_t *tables, int bits, const PrefixCode codes[CODES])
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(TABLE_BITS(bits) && object(tables, 20 << bits) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	writes(bytes(tables, 20 << bits) ITS)
	gives(WHOLE_RIGHT(GREEN))
	gives(WHOLE_RIGHT(RED))
	gives(WHOLE_RIGHT(BLUE))
	gives(WHOLE_RIGHT(ALPHA))
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	for (int part = ALPHA; part >= GREEN; part--) {
		build_first_table(own, bits, &codes[part]);
		NOTE(part);
		merge_parts(tables, own, part, bits);
	}
}

/* The first table for COLORS_AND_CACHE. `own` has room for the table of a code. */
/* Proof: z3; cases LOOKS */
static void
build_greens(uint8_t *table, uint16_t *own, int bits, const PrefixCode codes[CODES])
PROMISE(
	needs(LOOK_BITS(LARGE_LOOK_UP(COLORS_AND_CACHE)))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << MOST_LOOP_BITS))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	writes(bytes(table, 4 << bits), whole(own) ITS)
	gives(RIGHT_FROM(0, any_green, GREEN_RIGHT(any_green, WORD(any_green))))
)
{
	build_first_table(own, bits, &codes[GREEN]);
	IS_FROM(GREEN);
	join_places(table, own, bits);
}

/* The second one */
/* Proof: z3; cases LOOKS */
static void
build_others(uint8_t *table, uint16_t *own, int bits, const PrefixCode codes[CODES])
PROMISE(
	needs(LOOK_BITS(LARGE_LOOK_UP(COLORS_AND_CACHE)))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << MOST_LOOP_BITS))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	writes(bytes(table, 4 << bits), whole(own) ITS)
	gives(OTHERS_RIGHT(((const AnyWord *) (table + 4 * any_red))->v))
)
{
	build_first_table(own, bits, &codes[ALPHA]);
	NOTE(ALPHA);
	join_others(table, own, bits, 24, 1);
	build_first_table(own, bits, &codes[BLUE]);
	NOTE(BLUE);
	join_others(table, own, bits, 0, 0);
	build_first_table(own, bits, &codes[RED]);
	NOTE(RED);
	join_others(table, own, bits, 16, 0);
}

/* The third one */
/* Proof: z3; cases LOOKS:1 */
static void
build_distances(uint8_t *table, uint16_t *own, const PrefixCode codes[CODES], const uint32_t *near)
PROMISE(
	needs(object(table, 4 << DISTANCE_BITS) && object(own, 2 << MOST_LOOP_BITS) && object(near, 512))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	writes(bytes(table, 4 << DISTANCE_BITS), whole(own) ITS)
	gives(DISTANCES_BELOW(1u << DISTANCE_BITS))
)
{
	build_first_table(own, DISTANCE_BITS, &codes[DISTANCE]);
	IS_FROM(DISTANCE);
	join_distances(table, own, near);
}

/* All tables for COLORS_AND_CACHE */
/* Proof: z3 */
static void
build_places(uint8_t *tables, int bits, const PrefixCode codes[CODES], const uint32_t *near)
PROMISE(
	needs(COLOR_TABLE_BITS(bits) && object(tables, (8 << bits) + (4 << DISTANCE_BITS)))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && object(near, 512))
	writes(bytes(tables, (8 << bits) + (4 << DISTANCE_BITS)))
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	build_greens(tables, own, bits, codes);
	build_others(tables + (4u << bits), own, bits, codes);
	build_distances(tables + (8u << bits), own, codes, near);
}

/* All tables if only the green part has a code for more than one symbol */
/* Proof: z3; cases LOOKS */
static void
build_pixels(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES])
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(TABLE_BITS(bits) && object(tables, 5 << bits) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	writes(bytes(tables, 5 << bits) ITS)
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	build_first_table(own, bits, &codes[GREEN]);
	IS_FROM(GREEN);
	if (style == ONLY_GREEN)
		merge_pixels(tables, own, bits, 0, 0, 8);
	else
		merge_pixels(tables, own, bits, LITERALS + LENGTHS, 1, PLACE_BITS);
}

void
build_loop_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES], const uint32_t *near)
{
	if (style == WHOLE_COLORS)
		build_colors(tables, bits, codes);
	else if (style == COLORS_AND_CACHE)
		build_places(tables, bits, codes, near);
	else
		build_pixels(tables, style, bits, codes);
}

/* ---- Copies ---- */

/* A vector that repeats its first d bytes, and how many bytes later it's the same */
#define ROW(d) { 0, 1 % d, 2 % d, 3 % d, 4 % d, 5 % d, 6 % d, 7 % d, 8 % d, 9 % d, 10 % d, 11 % d, 12 % d, 13 % d, 14 % d, 15 % d }
static const uint8_t repeats[16][16] __attribute__((aligned(16))) = { { 0 }, ROW(1), ROW(2), ROW(3), ROW(4), ROW(5),
	ROW(6), ROW(7), ROW(8), ROW(9), ROW(10), ROW(11), ROW(12), ROW(13), ROW(14), ROW(15) };
#undef ROW
static const uint8_t periods[16] = { 16, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };

/* In promises: what is in front of a copy stays. */
#define STAYS_BEFORE(old, pixels, i, end) (any_##i < 0 || (uint32_t) any_##i >= (end) || (pixels)[any_##i] == old((pixels)[any_##i]))
/* The same for a short distance. The source is what the copy repeats, so only its first bytes can come from behind the lap. */
#define REPEATED(old, pixels, out, from, size, distance) ((from) < (out) || any_pixel < 0 || (uint32_t) any_pixel < (out) + (distance) ? \
	COPIED(old, pixels, out, from, (from) < (out) || (size) < (distance) ? (size) : (distance)) : \
	(uint32_t) any_pixel - (out) >= (size) || any_source != any_pixel - (int) (distance) || (pixels)[any_pixel] == (pixels)[any_source])

#define PLACE_OF(p, pixels) ((uint32_t) moved(p, pixels))
#define HAS_VECTOR(start, i, more, room) ((start) >= 0 && (uint32_t) (start) <= (room) && (i) <= (room) - (uint32_t) (start) && (more) <= 16 && \
	(room) - (uint32_t) (start) - (i) >= 16 + (more))
/* 16 bytes of the pixels, i + more behind `from`. The pixels have so much room. */
/* Proof: bytewise */
INLINE vec
load_vector(const uint8_t *pixels, const uint8_t *from, uint32_t i, uint32_t more, uint32_t room)
PROMISE(
	needs(room <= 1 << 29 && object(pixels, room) && within(pixels, from, pixels + room) && HAS_VECTOR(moved(from, pixels), i, more, room))
	writes()
	gives(any_source < 0 || (uint32_t) any_source < PLACE_OF(from, pixels) + i + more || (uint32_t) any_source - (PLACE_OF(from, pixels) + i + more) >= 16 || \
		returned.b[any_source - (PLACE_OF(from, pixels) + i + more)] == pixels[any_source])
)
{
	(void) pixels;
	(void) room;
	remember(from, pixels);
	return wasm_v128_load(from + i + more);
}

/* In promises: this byte is one of the vector now, or the same as before. */
#define IS_STORED(pixels, i, at, v, room) (any_##i < 0 || (uint32_t) any_##i >= (room) || \
	(pixels)[any_##i] == ((uint32_t) any_##i >= (at) && (uint32_t) any_##i - (at) < 16 ? (v).b[any_##i - (at)] : before((pixels)[any_##i])))
/* Proof: bytewise */
INLINE void
store_vector(uint8_t *pixels, uint8_t *to, uint32_t i, uint32_t more, vec v, uint32_t room PLACES)
PROMISE(
	needs(room <= 1 << 29 && object(pixels, room) && within(pixels, to, pixels + room) && HAS_VECTOR(moved(to, pixels), i, more, room))
	writes(whole(pixels))
	gives(IS_STORED(pixels, pixel, PLACE_OF(to, pixels) + i + more, v, room))
	gives(IS_STORED(pixels, source, PLACE_OF(to, pixels) + i + more, v, room))
	gives(BOTH_STAY(before, pixels, PLACE_OF(to, pixels) + i + more, PLACE_OF(to, pixels) + i + more + 16, room))
)
{
	(void) pixels;
	(void) room;
	remember(to, pixels);
	wasm_v128_store(to + i + more, v);
}

/* Copy 32 bytes at once, for all distances that are at least a vector. Up to 31 bytes more are
 * read and can change. */
INLINE void
copy_part(uint8_t *pixels, uint32_t out, uint32_t from, uint32_t count, uint32_t room PLACES)
PROMISE(
	needs(out <= 1 << 28 && from <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY)
	needs(room <= 1 << 29 && (out > from ? out : from) + count + 31 <= room && object(pixels, room))
	writes(whole(pixels))
	gives(STAYS_BEFORE(before, pixels, pixel, out) && STAYS_BEFORE(before, pixels, source, out))
	gives((from <= out && out - from < 16) || COPIED(before, pixels, out, from, count))
	gives(BOTH_STAY(before, pixels, out, out + count + 31, room))
)
{
	uint8_t *const to = pixels + out;
	const uint8_t *const source = pixels + from;
	uint32_t i = 0;
	do
	LOOP(
		writes(i, whole(pixels))
		keeps(i < count && i % 32 == 0)
		keeps(STAYS_BEFORE(entered, pixels, pixel, out) && STAYS_BEFORE(entered, pixels, source, out))
		keeps(any_source < 0 || (uint32_t) any_source < out + i || (uint32_t) any_source >= (out > from ? out : from) + count + 31 || pixels[any_source] == entered(pixels[any_source]))
		keeps((from <= out && out - from < 16) || COPIED(entered, pixels, out, from, i))
		keeps(BOTH_STAY(entered, pixels, out, out + count + 31, room))
		lessens(count + 32 - i)
	)
	{
		store_vector(pixels, to, i, 0, load_vector(pixels, source, i, 0, room), room THESE_PLACES);
		store_vector(pixels, to, i, 16, load_vector(pixels, source, i, 16, room), room THESE_PLACES);
		i += 32;
	} while (i < count);
}

#ifdef FOR_DISTANCE
#define THIS_DISTANCE(distance) ((distance) == FOR_DISTANCE)
#else
#define THIS_DISTANCE(distance) ((distance) < 16)
#endif
/* The bytes of the copy are those of the vector, again and again. */
#define REPEATS(v, period, pixels, i, out, end) (any_##i < 0 || (uint32_t) any_##i < (out) || (uint32_t) any_##i - (out) >= (end) || \
	(pixels)[any_##i] == (v).b[((uint32_t) any_##i - (out)) % (period)])
/* The same for shorter distances. Up to 15 bytes more can change. */
/* Proof: values; cases FOR_DISTANCE:16 */
INLINE void
repeat_part(uint8_t *pixels, uint32_t out, uint32_t from, uint32_t count, uint32_t distance, uint32_t room PLACES)
PROMISE(
	needs(out <= 1 << 28 && from <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && THIS_DISTANCE(distance))
	needs(room <= 1 << 29 && (out > from ? out : from) + count + 31 <= room && object(pixels, room))
	writes(whole(pixels))
	gives(STAYS_BEFORE(before, pixels, pixel, out) && STAYS_BEFORE(before, pixels, source, out))
	gives(!distance || (from <= out && out - from != distance) || REPEATED(before, pixels, out, from, count, distance))
	gives(BOTH_STAY(before, pixels, out, out + count + 31, room))
)
{
	uint8_t *const to = pixels + out;
	const uint32_t period = periods[distance];
	const vec v = pick(load_vector(pixels, pixels + from, 0, 0, room), wasm_v128_load(repeats[distance]));
	for (uint32_t i = 0; i < count; i += period)
	LOOP(
		writes(i, whole(pixels))
		keeps(i < count + 16 && i % period == 0)
		keeps(STAYS_BEFORE(entered, pixels, pixel, out) && STAYS_BEFORE(entered, pixels, source, out))
		keeps(REPEATS(v, period, pixels, pixel, out, i) && REPEATS(v, period, pixels, source, out, i))
		keeps(BOTH_STAY(entered, pixels, out, out + count + 31, room))
		lessens(count + 16 - i)
	)
		store_vector(pixels, to, i, 0, v, room THESE_PLACES);
}

/* ---- The cache ---- */

/* Each color has its own place, but others share it. The first one is 1. Returns 1 if
 * this replaces another color. */
INLINE int
remember_color(uint32_t *cache, uint32_t color, int shift)
{
	uint32_t *const place = &cache[(color * 0x1e35a7bdu >> shift) + 1];
	const uint32_t old = any_at(place);
	*place = color;
	return old != color && old != UNWRITTEN;
}

/* ---- Pixels ---- */

/* Which of 16 green pixels differ from the one on their left? */
INLINE uint32_t
changes(const uint8_t *p)
{
	return wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(p), wasm_v128_load(p - 1))) ^ 0xffff;
}

/* Which of 16 pixels with four bytes differ from the one on their left? */
INLINE uint32_t
color_changes(const uint8_t *p)
{
	const uint8_t *const left = p - 4;
	const vec a = wasm_i32x4_eq(wasm_v128_load(p), wasm_v128_load(left)), b = wasm_i32x4_eq(wasm_v128_load(p + 16), wasm_v128_load(left + 16));
	const vec c = wasm_i32x4_eq(wasm_v128_load(p + 32), wasm_v128_load(left + 32)), d = wasm_i32x4_eq(wasm_v128_load(p + 48), wasm_v128_load(left + 48));
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d))) ^ 0xffff;
}

/* Put those pixels behind i into the cache whose bit is set, as far as they come before
 * `stop`. Returns where the last one was that replaced another color, or `fresh`. */
INLINE uint32_t
remember_some(uint32_t *cache, const uint8_t *pixels, uint32_t i, uint32_t mask, uint32_t stop, uint32_t fresh, uint32_t constant, int shift, int green)
PROMISE(
	needs(object(cache, 4 * CACHE_ENTRIES) && shift >= 32 - MOST_CACHE_BITS && shift < 32)
	needs(i < stop && stop <= 1 << 29 && mask <= 0xffff && object(pixels, stop + 3))
	writes(whole(cache))
)
{
	for (; mask; mask &= mask - 1)
	LOOP(writes(mask, fresh, whole(cache)) keeps(mask <= 0xffff) lessens(mask))
	{
		const uint32_t at = i + __builtin_ctz(mask) * (green ? 1 : 4);
		if (at >= stop)
			break;
		const uint32_t color = green ? constant | (uint32_t) any_at(&pixels[at]) << 8 : load32(pixels + at);
		fresh = remember_color(cache, color, shift) ? at : fresh;
	}
	return fresh;
}

/* The colors of a copy belong to the cache, too. Only its first pixels come from places
 * whose colors could be missing there. But if one of these replaces another color, that
 * one can be among the other pixels. The pixel in front of the copy is in the cache, and
 * so is each pixel that equals the one on its left. Returns the new l->fresh. */
/* Proof: any-loads */
INLINE uint32_t
remember_copy(const Symbols *s, uint32_t *cache, const uint8_t *pixels, uint32_t out, uint32_t count, uint32_t distance, uint32_t before_, int green)
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->cache_shift >= 32 - MOST_CACHE_BITS && s->cache_shift < 32)
	needs(out >= (green ? 1 : 4) && out <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && distance > out - before_)
	needs(object(cache, 4 * CACHE_ENTRIES) && object(pixels, out + count + 63))
	writes(whole(cache))
)
{
	const uint32_t end = out + count, most = distance - (out - before_), constant = s->constant;
	const uint32_t step = green ? 16 : 64;
	const int shift = s->cache_shift;
	uint32_t fresh = before_;
	for (uint32_t i = out, stop = count < most ? end : out + most, last = 0; last != end; i = last, stop = end)
	LOOP(
		writes(i, stop, last, fresh, whole(cache))
		keeps(last == end || (i >= out && i < stop && stop <= end))
		lessens(end - i)
	)
	{
		last = stop;
		for (; i < last; i += step)
		LOOP(
			writes(i, fresh, whole(cache))
			keeps(i >= out && i < last + step)
			lessens(last + step - i)
		)
		{
			const uint32_t mask = green ? changes(pixels + i) : color_changes(pixels + i);
			fresh = remember_some(cache, pixels, i, mask, last, fresh, constant, shift, green);
		}
		/* All others are there then. */
		if (fresh == before_)
			last = end;
	}
	return fresh;
}

/* ---- Loops ---- */

/* The entry of the second table for one of the first */
INLINE uint32_t
value_for(const uint8_t *tables, const uint8_t *place, uint32_t entries)
{
#if __has_feature(address_sanitizer)
	return load32(tables + entries + 4 * (size_t) (place - tables));
#else
	/* The same with fewer additions */
	return load32((const uint8_t *) (4 * (uintptr_t) place + (entries - 3 * (uintptr_t) tables)));
#endif
}

/* The start of the pixel where a byte is */
INLINE uint8_t *
start_of(uint8_t *p, uint8_t *pixels)
{
#if __has_feature(address_sanitizer)
	return pixels + ((size_t) (p - pixels) & ~(size_t) 3);
#else
	(void) pixels;
	return (uint8_t *) ((uintptr_t) p & ~(uintptr_t) 3);
#endif
}

/* Where a loop is */
typedef struct {
	uint32_t at;                 /* the next bit */
	/* Where the next byte belongs, where the segment ends, and where the loop does */
	uint32_t out, stop, until;
	uint32_t tables;             /* where those of the segment begin */
	uint32_t part;               /* of a color, if it has parts */
	/* The last look-up: where it was in the tables, and what was there */
	uint32_t place, entry;
	/* COLORS_AND_CACHE: the bits from `at` on, at least as many as a look-up needs. So the
	 * next one doesn't have to wait for a load of new bits. */
	uint64_t bits;
	uint32_t fresh;              /* the new s->fresh */
	/* Each look-up and each segment gives something. So this never becomes 0, whatever
	 * the tables are. */
	uint32_t steps;
#ifdef CBMC
	uint32_t noted;              /* The proofs know the pixels in front of this byte, see its_color. */
	uint32_t row, y;             /* like those of Symbols */
	/* The proofs note the numbers of the last copy: how many pixels, which distance, how many bits both have, and the
	 * entry of the codeword for the distance. */
	struct {
		uint32_t count, distance, size, entry;
	} copy;
#endif
} Place;

/* A loop looks at the limit after four look-ups. Then there are so many more bits at the
 * latest, and so many when it does so again. */
enum { FOUR_LOOK_UPS = 120, MOST_BITS = 240 };
#define PARTS(style) ((style) == WHOLE_COLORS ? 4u : 1u)

/* In promises: everything that the parts of a loop need, and what stays true */
#define PLACE_NEEDS(s, b, l, style, bits) \
	needs(object(l, sizeof(Place))) \
	READS(needs, s, b, (l)->until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	needs(PLACE_RIGHT(l, s, style)) \
	needs(STAYS_KNOWN(s, (b)->pixels, style, (l)->noted, (l)->out))
/* No old pixel has changed. A look-up can also give some behind the segment, but these don't count. */
#define OLD_KEPT(l, s, b, style) STAYS_KNOWN(s, (b)->pixels, style, (l)->noted, (l)->out < (l)->stop ? (l)->out : (l)->stop)
#define PLACE_RIGHT(l, s, style) ((l)->noted >= BYTES_KEPT(style, (s)->out) && BYTES_KEPT(style, (l)->noted) <= (l)->out && (l)->at <= (s)->limit + MOST_BITS && (l)->part < PARTS(style) && (l)->stop <= (l)->until && \
	(l)->tables <= (s)->last_group && (l)->steps >= 1 && (l)->out >= BYTES_KEPT(style, (s)->out) && (l)->out <= (s)->end + 28 && \
	((style) != COLORS_AND_CACHE || (l)->out % 4 == 0))

/* The proofs of some functions look at one style after the other, see "cases" in prove.mjs. */
#ifdef FOR_STYLE
#define THIS_STYLE(style) ((style) == (Style) (WHOLE_COLORS + FOR_STYLE))
#else
#define THIS_STYLE(style) 1
#endif
/* The same without COLORS_AND_CACHE */
#ifdef FOR_PAIRS
#define THESE_PAIRS(style) ((style) == (Style) (FOR_PAIRS < 2 ? WHOLE_COLORS + FOR_PAIRS : GREEN_AND_CACHE))
#else
#define THESE_PAIRS(style) 1
#endif

/* The tables of all codes of the segment, at `places` */
INLINE const uint16_t *
codes_of(const Buffers *b, const Place *l, Style style, int wide)
{
	return (const uint16_t *) (b->tables + l->tables + LOOP_TABLES_SIZE(style, wide));
}

/* Where the tables of the segment begin */
INLINE uint32_t
group_at(const Symbols *s, const Segment *segments)
{
	const uint32_t group = any_at(&segments[s->next]).group;
	return group <= s->last_group ? group : 0;
}

/* In promises: where the tables of the segment are. The other case never happens. */
#define GROUP_AT(s, segments) ((segments)[(s)->next].group <= (s)->last_group ? (segments)[(s)->next].group : 0)
/* Find the segment of the next byte. Returns 0 if there are enough. */
/* Proof: closed-tables; separate */
INLINE int
enter_segment(Symbols *s, const Segment *segments, Place *l only_proof(, Style style))
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->count >= 1 && s->count <= 1 << 12 && s->next >= 0 && s->next < s->count)
	needs(object(segments, sizeof(Segment) * s->count) && object(l, sizeof(Place)) && l->stop <= l->until && l->steps >= 1 && l->tables <= s->last_group)
	needs(l->tables == GROUP_AT(s, segments) && style >= WHOLE_COLORS && style <= GREEN_AND_CACHE)
	needs(SEGMENTS_KNOWN(s, segments, style) && ROW_KNOWN(s, l, l->until, style) && LINE_KNOWN(s, l->out, l->until, style) && l->until <= 1 << 28)
	writes(s->next, l->stop, l->tables, l->steps, l->row, l->y)
	gives(l->tables == GROUP_AT(s, segments) && ROW_KNOWN(s, l, l->until, style))
	gives(s->next >= 0 && s->next < s->count && l->stop <= l->until && l->tables <= s->last_group && l->steps <= before(l->steps))
	gives(!returned || (l->out < l->stop && l->steps >= 1))
	gives(returned || l->out >= l->until || !l->steps)
)
{
	while (l->out >= l->stop)
	LOOP(
		writes(s->next, l->stop, l->tables, l->steps, l->row, l->y)
		keeps(l->tables == GROUP_AT(s, segments) && ROW_KNOWN(s, l, l->until, style))
		keeps(s->next >= 0 && s->next < s->count && l->steps >= 1 && l->steps <= entered(l->steps) && l->stop <= l->until && l->tables <= s->last_group)
		lessens(l->steps)
	)
	{
		if (l->out >= l->until || !--l->steps)
			return 0;
#ifdef CBMC
		segment_known(segments, s->next);
#endif
		if (++s->next == s->count) {
			s->next = 0;
#ifdef CBMC
			if (s->count > 1) {
				l->row += tiled.each * tiled.w;
				(void) product(1, s->w);
				adds_up(l->y, 1, l->y + 1, s->w);
				lines_apart(s->high, l->y + 1, s->w);
				l->y++;
			}
#endif
		}
#ifdef CBMC
		segment_known(segments, s->next);
#endif
		const uint32_t length = any_at(&segments[s->next]).length;
		l->stop = length < l->until - l->stop ? l->stop + length : l->until;
		l->tables = group_at(s, segments);
	}
	return 1;
}

#define LOOK_UP_CHANGES(l) (l)->at, (l)->out, (l)->part, (l)->place, (l)->entry, (l)->steps
/* Read what look-ups know, until the segment ends or something else comes. */
/* Proof: any-loads; cases FOR_PAIRS:3 */
INLINE int
look_up_symbols(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && l->out < l->stop)
	writes(LOOK_UP_CHANGES(l), whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED || (returned == OUT_OF_BITS && l->at > s->limit))
	gives(returned != FINISHED || (PLACE_RIGHT(l, s, style) && l->steps < before(l->steps) && l->place < PARTS(style) << wide))
	gives(returned == FINISHED || (l->out >= BYTES_KEPT(style, s->out) && l->out < l->until))
	gives(returned != FINISHED || l->at <= s->limit + FOUR_LOOK_UPS)
	gives(OLD_KEPT(l, s, b, style) && l->out >= BYTES_KEPT(style, l->noted))
	gives(returned != FINISHED || l->out <= l->stop || style == WHOLE_COLORS || \
		(l->entry >> 5 <= l->out - l->noted && l->out - l->stop < 28 && l->entry <= 255 && l->at >= (l->entry & 15)))
	gives(returned != FINISHED || l->out <= l->stop + (style == WHOLE_COLORS ? 7 : 28))
)
{
	const int cached = CACHED(style);
	const uint32_t entries = PAIRS_OF(style) << wide, limit = s->limit;
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables, *const stop = b->pixels + l->stop;
	uint8_t *const pixels = b->pixels, *to = pixels + l->out;
	const uint32_t *const cache = b->cache;
	uint32_t at = l->at, steps = l->steps, entry = 0;
	const uint8_t *place;
	int status = FINISHED;
	uint64_t bits = bits_at(data, at);
	/* The offset is ready before the bits are, so it comes first. */
#define LOOK(offset, next) { \
		const uint8_t *table_ = tables + (offset); \
		IN_ORDER(table_); \
		place = table_ + ((uint32_t) (next) & ((1u << wide) - 1)); \
	}
#define PUT() { \
		entry = any_at(place); \
		if (entry & SPECIAL) \
			break; \
		const uint32_t value_ = value_for(tables, place, entries), size_ = entry & 15; \
		if (cached) { \
			/* There are always three colors, but those from the place 0 don't count. */ \
			const uint32_t a_ = any_at(&cache[value_ & 2047]), b_ = any_at(&cache[value_ >> 11 & 2047]), c_ = any_at(&cache[value_ >> 22]); \
			if (a_ == UNWRITTEN || b_ == UNWRITTEN || c_ == UNWRITTEN) \
				break; \
			to[0] = a_ >> 8; \
			to[1] = b_ >> 8; \
			to[2] = c_ >> 8; \
		} \
		else \
			store32(to, value_); \
		if (style == WHOLE_COLORS) { \
			to = start_of(to, pixels) + (entry >> 5); \
			LOOK((entry >> 5 & 3) << wide, bits >> size_) \
		} \
		else { \
			to += entry >> 5; \
			LOOK(0, bits >> size_) \
		} \
		bits >>= size_; \
		at += size_; \
		if (to >= stop) \
			break; \
	}
	LOOK(l->part << wide, bits)
	for (;;)
	LOOP(
		writes(at, to, bits, place, entry, steps, status, whole(pixels))
		keeps(at <= limit + MOST_BITS && steps >= 1 && steps <= entered(steps) && status == FINISHED)
		keeps(together(to, pixels) && moved(to, pixels) >= BYTES_KEPT(style, l->noted) && moved(to, pixels) < l->stop)
		keeps(STAYS_KNOWN(s, pixels, style, l->noted, moved(to, pixels)))
		keeps(together(place, tables) && moved(place, tables) < PARTS(style) << wide)
		lessens(steps)
	)
	{
		remember(to, pixels);
		remember(place, tables);
		if (at > limit || !--steps) {
			status = at > limit ? OUT_OF_BITS : DAMAGED;
			break;
		}
		bits = bits_at(data, at);
		PUT() PUT() PUT() PUT()
	}
#undef PUT
#undef LOOK
	l->at = at;
	l->out = to - pixels;
	l->part = 0;
	l->place = place - tables;
	l->entry = entry;
	l->steps = steps;
	return status;
}

/* The last look-up also gave pixels of the next segment. Read those which belong to this
 * one again, one after the other. */
/* Proof: any-loads */
INLINE void
finish_segment(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(OLD_KEPT(l, s, b, style) && ONE_BYTE(style) && l->out > l->stop && l->entry <= 255 && l->at <= s->limit + FOUR_LOOK_UPS && l->at >= (l->entry & 15))
	needs(l->entry >> 5 <= l->out - l->noted)
	writes(l->at, l->out, whole(b->pixels))
	gives(OLD_KEPT(l, s, b, style) && l->out >= l->noted)
	gives(l->at <= s->limit + MOST_BITS && l->out >= s->out && l->out >= l->stop && l->out <= s->end + 28)
)
{
	const uint32_t stop = l->stop, first = l->out - (l->entry >> 5);
	const uint8_t *const data = b->data;
	const uint16_t *const greens = codes_of(b, l, style, wide) + places[GREEN];
	uint32_t at = l->at - (l->entry & 15), out = first;
	for (; out < stop; out++)
	LOOP(
		writes(out, at, whole(b->pixels))
		keeps(out >= first && out <= first + 7 && (out == first || out <= stop) && at <= s->limit + FOUR_LOOK_UPS + 15 * (out - first))
		keeps(STAYS_KNOWN(s, b->pixels, style, l->noted, stop))
		lessens(stop - out)
	)
	{
		const uint32_t entry = find_entry(greens, s->green_room, bits_at(data, at)), symbol = entry >> 4;
		b->pixels[out] = CACHED(style) ? any_at(&b->cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]) >> 8 : symbol;
		at += entry & 15;
	}
	l->at = at;
	l->out = out;
}

/* In promises: a copy as each valid file has it. Its source begins at the first pixel or later. If that one isn't in the
 * memory in front of the copy, there was a lap. Then more pixels than the longest copy were kept, so it ends in front of them. */
#define COPY_KNOWN(out, count, distance, lap) ((distance) >= 1 && ((distance) <= (out) || ((count) <= (out) && (distance) < (lap))))
/* Each byte is the one that is `distance` in front of it. Behind a lap, that one is still at its old place. */
#define PUT_RIGHT(old, pixels, out, count, distance, lap) (any_pixel < 0 || any_source < 0 || (uint32_t) any_pixel < (out) || (uint32_t) any_pixel - (out) >= (count) || \
	((distance) <= (out) ? (uint32_t) any_source != (uint32_t) any_pixel - (distance) || (pixels)[any_pixel] == (pixels)[any_source] : \
		(uint32_t) any_source != (uint32_t) any_pixel + ((lap) - (distance)) || (pixels)[any_pixel] == old((pixels)[any_source])))
/* Put a copy at l->out, if there is one with these numbers of bytes. */
/* Proof: any-loads; separate; cases FOR_STYLE:4 */
INLINE int
put_copy(const Symbols *s, const Buffers *b, Place *l, uint32_t count, uint32_t distance, Style style)
PROMISE(
	needs(object(s, sizeof(Symbols)) && SYMBOLS_RIGHT(s, style) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)))
	needs(object(b->pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && l->stop <= l->until && l->until <= s->end)
	needs(CACHED(style) ? object(b->cache, 4 * CACHE_ENTRIES) : missing(b->cache))
	needs(!CACHED(style) || (s->cache_shift >= 32 - MOST_CACHE_BITS && s->cache_shift < 32))
	needs(l->out < l->stop && l->out >= BYTES_KEPT(style, l->noted) && l->noted >= BYTES_KEPT(style, s->out))
	needs(STAYS_KNOWN(s, b->pixels, style, l->noted, l->out))
	needs(THIS_STYLE(style) && style > SIMPLE && style <= GREEN_AND_CACHE && (style != COLORS_AND_CACHE || (l->out % 4 == 0 && count % 4 == 0)))
	writes(l->out, l->fresh; CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || (l->out == before(l->out) + count && count <= 4 * LONGEST_COPY))
	gives(STAYS_BEFORE(before, b->pixels, pixel, before(l->out)) && STAYS_BEFORE(before, b->pixels, source, before(l->out)))
	gives(returned == DAMAGED || !COPY_KNOWN(before(l->out), count, distance, s->lap) || PUT_RIGHT(before, b->pixels, before(l->out), count, distance, s->lap))
	gives(returned == DAMAGED || (l->out > before(l->out) && l->out <= s->end && (style != COLORS_AND_CACHE || l->out % 4 == 0)))
	/* No distance is too large, so the pixels that a copy needs are always there. */
	gives(returned == DAMAGED || (STAYS_KNOWN(s, b->pixels, style, l->noted, l->out) && \
		COPIES_OLD(style, b->pixels, s->gone, s->lap, l->noted, before(l->out), count, distance)))
)
{
	const uint32_t out = l->out;
	if (count - 1 >= 4 * LONGEST_COPY || count > s->end - out || distance > out + s->lap)
		return DAMAGED;
	const uint32_t from = distance > out ? out + s->lap - distance : out - distance, room = PIXELS_ROOM(s) + BYTES_BEHIND;
#ifdef CBMC
	const uint32_t here = OLD_PLACE(style, s->gone), behind = here + s->lap;
#endif
	if (distance >= 16)
		copy_part(b->pixels, out, from, count, room THESE_PLACES);
	else
		repeat_part(b->pixels, out, from, count, distance, room THESE_PLACES);
	if (CACHED(style) && distance > out - l->fresh)
		l->fresh = remember_copy(s, b->cache, b->pixels, out, count, distance, l->fresh, ONE_BYTE(style));
	l->out = out + count;
	return FINISHED;
}

/* In promises: the number for a symbol, if these bits follow */
#define NUMBER_FOR(symbol, bits) (LEAST_OF(symbol) + ((uint32_t) (bits) & ((1u << EXTRA_OF(symbol)) - 1)))
/* The second number of a copy begins with a codeword behind the first one. */
#define FAR_BITS(prefix, bits) ((bits) >> EXTRA_OF(prefix))
#define COPY_NOTE(l) , (l)->copy.count, (l)->copy.distance, (l)->copy.size, (l)->copy.entry
/* What the file says about the numbers of the last copy. The entry is the one of the codeword for the distance. */
#define NOTED_COPY(l, prefix, bits) ((prefix) >= LENGTHS || (l)->copy.entry >> 4 >= DISTANCES || ((l)->copy.count == NUMBER_FOR(prefix, bits) && \
	(l)->copy.distance == NUMBER_FOR((l)->copy.entry >> 4, FAR_BITS(prefix, bits) >> ((l)->copy.entry & 15)) && \
	(l)->copy.size == EXTRA_OF(prefix) + ((l)->copy.entry & 15) + EXTRA_OF((l)->copy.entry >> 4)))
#define NOTED_ENTRY(l, table, prefix, bits) ((prefix) >= LENGTHS || (l)->copy.entry == find_entry(table, DISTANCE_ROOM, FAR_BITS(prefix, bits)))
/* In bytes, and a number up to 128 is one in `near`. */
#define NOTED_DISTANCE(l, s, each) ((l)->copy.distance <= 128 ? (s)->near[(l)->copy.distance & 127] : ((l)->copy.distance - 120) * (each))
/* Copy pixels. `symbol` is the one for their number, and l->at is behind it. */
/* Proof: cases FOR_PAIRS:3 */
INLINE int
read_copy(const Symbols *s, const Buffers *b, Place *l, uint32_t symbol, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS + 15)
	writes(l->at, l->out, l->fresh COPY_NOTE(l); CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || (l->at <= s->limit + MOST_BITS && l->out > before(l->out) && l->out <= s->end))
	gives(NOTED_COPY(l, symbol - LITERALS, bits_at(b->data, before(l->at))))
	gives(NOTED_ENTRY(l, codes_of(b, l, style, wide) + places[DISTANCE], symbol - LITERALS, bits_at(b->data, before(l->at))))
	gives(returned == DAMAGED || (l->at == before(l->at) + l->copy.size && l->out == before(l->out) + l->copy.count * PIXEL_SIZE(style)))
	gives(STAYS_BEFORE(before, b->pixels, pixel, before(l->out)) && STAYS_BEFORE(before, b->pixels, source, before(l->out)))
	gives(returned == DAMAGED || (STAYS_KNOWN(s, b->pixels, style, l->noted, l->out) && \
		COPIES_OLD(style, b->pixels, s->gone, s->lap, l->noted, before(l->out), l->copy.count * PIXEL_SIZE(style), NOTED_DISTANCE(l, s, PIXEL_SIZE(style)))))
	gives(returned == DAMAGED || !COPY_KNOWN(before(l->out), l->copy.count * PIXEL_SIZE(style), NOTED_DISTANCE(l, s, PIXEL_SIZE(style)), s->lap) || \
		PUT_RIGHT(before, b->pixels, before(l->out), l->copy.count * PIXEL_SIZE(style), NOTED_DISTANCE(l, s, PIXEL_SIZE(style)), s->lap))
)
{
	const uint32_t each = ONE_BYTE(style) ? 1 : 4, length = lengths[(symbol - LITERALS) & 31], more = length & 31;
	/* All of the extra bits and the code together have less than 57. */
	uint64_t bits = bits_at(b->data, l->at);
	const uint32_t count = (length >> 5) + ((uint32_t) bits & ((1u << more) - 1));
	bits >>= more;
	const uint32_t far = find_entry(codes_of(b, l, style, wide) + places[DISTANCE], DISTANCE_ROOM, bits), base = distances[far >> 4 & 63];
	bits >>= far & 15;
	const uint32_t number = (base >> 5) + ((uint32_t) bits & ((1u << (base & 31)) - 1));
#ifdef CBMC
	l->copy.count = count;
	l->copy.distance = number;
	l->copy.size = more + (far & 15) + (base & 31);
	l->copy.entry = far;
#endif
	l->at += more + (far & 15) + (base & 31);
	return put_copy(s, b, l, count * each, number <= 128 ? any_at(&s->near[number & 127]) : (number - 120) * each, style);
}

/* Read a symbol that look-ups don't know: a length, a long code, or a color for the cache. */
/* Proof: any-loads */
INLINE int
read_rare_symbol(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(style != COLORS_AND_CACHE && l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS && l->place < PARTS(style) << wide)
	writes(l->at, l->out, l->part, l->fresh COPY_NOTE(l); CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED || (returned == UNUSUAL && CACHED(style)))
	gives(returned == DAMAGED || (PLACE_RIGHT(l, s, style) && STAYS_KNOWN(s, b->pixels, style, l->noted, l->out)))
	gives(returned != UNUSUAL || l->out == before(l->out))
)
{
	const int cached = CACHED(style);
	const uint32_t entries = PAIRS_OF(style) << wide, start = l->at, part = l->place >> wide;
	const uint8_t *const tables = b->tables + l->tables;
	uint8_t *const to = b->pixels + l->out;
	uint32_t *const cache = b->cache;
	/* Unwritten places can be behind the segment, so look at a single symbol then. */
	uint32_t entry = !cached || l->entry & SPECIAL ? value_for(tables, tables + l->place, entries) : TOO_LONG;
	if ((entry & 15) == TOO_LONG)
		entry = find_entry(codes_of(b, l, style, wide) + places[part], part ? COLOR_ROOM : s->green_room, bits_at(b->data, start));
	const uint32_t symbol = entry >> 4;
	l->part = 0;
	if (symbol >= LITERALS && (!cached || symbol < LITERALS + LENGTHS)) {
		l->at = start + (entry & 15);
		return read_copy(s, b, l, symbol, style, wide);
	}
	if (cached) {
		const uint32_t color = symbol < LITERALS ? symbol << 8 | s->constant : any_at(&cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]);
		if (color == UNWRITTEN)
			return UNUSUAL;
		if (symbol < LITERALS && remember_color(cache, color, s->cache_shift))
			l->fresh = l->out;
		*to = color >> 8;
	}
	else {
		*to = symbol;
		l->part = (part + 1) & (PARTS(style) - 1);
	}
	l->at = start + (entry & 15);
	l->out++;
	return FINISHED;
}

/* ---- Pixels with four bytes, and a cache ---- */

/* Read up to three times one or two places in the cache, until the segment ends or something
 * else comes. Then l->entry has STOP, and l->bits is enough for three more look-ups. */
/* Proof: any-loads */
INLINE void
look_up_places(const Symbols *s, const Buffers *b, Place *l, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit)
	writes(l->at, l->out, l->entry, l->bits, whole(b->pixels))
	gives(l->at <= s->limit + FOUR_LOOK_UPS && l->out % 4 == 0 && l->out >= before(l->out) && l->out < l->stop + 8)
	gives(l->entry & STOP ? l->out < l->stop : l->out > before(l->out))
	gives(STAYS_KNOWN(s, b->pixels, COLORS_AND_CACHE, l->noted, l->out))
)
{
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables, *const stop = b->pixels + l->stop;
	const uint32_t *const colors = b->cache + 1;
	uint8_t *const pixels = b->pixels, *to = pixels + l->out;
	uint32_t at = l->at, next = l->bits, entry, used = 0;
	uint64_t bits = bits_at(data, at);
	/* Look-ups go on with colors that nobody has written, and this tells it later. */
	vec unknown = SPLAT32(0);
	/* There are always two colors. Without TWO_PLACES the second one is the first one again,
	 * and doesn't count. Any other place could be unwritten. All look-ups together use less
	 * than 64 bits, so their number is in the lowest bits of `used`. */
#define LOOK_UP() { \
		entry = load32(tables + 4 * (next & ((1u << wide) - 1))); \
		if (entry & STOP) \
			break; \
		const vec first_ = wasm_v128_load32_zero(&colors[entry >> FIRST_PLACE & 2047]); \
		const vec both_ = wasm_v128_load32_lane(&colors[entry >> SECOND_PLACE], first_, 1); \
		wasm_v128_store64_lane(to, both_, 0); \
		unknown = wasm_v128_or(unknown, wasm_i32x4_eq(both_, SPLAT32(UNWRITTEN))); \
		to += 4 + (entry >> 5 & 4); \
		used += entry; \
		bits >>= entry & 63; \
		next = bits; \
		if (to >= stop) \
			break; \
	}
	do {
		LOOK_UP() LOOK_UP() LOOK_UP()
	} while (0);
#undef LOOK_UP
	if (wasm_v128_any_true(unknown)) {
		/* This can also be a place behind the segment. So read a single symbol, as if its
		 * codeword was too long. */
		l->entry = STOP;
		l->bits = bits_at(data, at);
		return;
	}
	if (to > stop) {
		/* The second one of two pixels belongs to the next segment. */
		at += (used - entry) & 63;
		at += find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[GREEN], s->green_room, bits_at(data, at)) & 15;
		bits = bits_at(data, at);
		to -= entry >> 5 & 4;
	}
	else
		at += used & 63;
	l->at = at;
	l->out = to - pixels;
	l->entry = entry;
	l->bits = bits;
}

/* In promises: the same for copy_colors(), where l->copy.distance counts pixels. The table has a word for the bits at the distance. It has the
 * smallest distance, and how many bits are to skip and to add. Or it is DISTANCE_LONG, and the codeword says the distance. */
#define FAR_WORD(tables, wide, bits) (((const AnyWord *) ((tables) + (8u << (wide)) + 4 * ((uint32_t) (bits) & ((1 << DISTANCE_BITS) - 1))))->v)
#define FAR_MORE(word) ((word) >> MORE_BITS & 31)
#define NUMBER_AT(l, bits) NUMBER_FOR((l)->copy.entry >> 4, (bits) >> ((l)->copy.entry & 15))
#define PIXELS_AWAY(s, number) ((number) <= 128 ? (s)->near[(number) & 127] / 4 : (number) - 120)
#define NOTED_FAR(l, s, word, bits) (((word) & 31) != DISTANCE_LONG ? (l)->copy.size == ((word) & 31) + FAR_MORE(word) && \
	(l)->copy.distance == ((word) >> LEAST_DISTANCE) + ((uint32_t) ((bits) >> ((word) & 31)) & ((1u << FAR_MORE(word)) - 1)) : \
	(l)->copy.entry >> 4 >= DISTANCES || ((l)->copy.size == ((l)->copy.entry & 15) + EXTRA_OF((l)->copy.entry >> 4) && (l)->copy.distance == PIXELS_AWAY(s, NUMBER_AT(l, bits))))
/* Copy pixels. l->at is behind the codeword for their number, and the bits as well. */
INLINE int
copy_colors(const Symbols *s, const Buffers *b, Place *l, uint32_t least, uint32_t extra, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS + 15 && extra <= 31)
	writes(l->at, l->out, l->bits, l->fresh, whole(b->cache), whole(b->pixels) COPY_NOTE(l))
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || (l->at <= s->limit + MOST_BITS && l->out > before(l->out) && l->out <= s->end && l->out % 4 == 0))
	gives(l->copy.count == least + ((uint32_t) bits_at(b->data, before(l->at)) & ((1u << extra) - 1)))
	gives(NOTED_FAR(l, s, FAR_WORD(b->tables + l->tables, wide, bits_at(b->data, before(l->at)) >> extra), bits_at(b->data, before(l->at)) >> extra))
	gives((FAR_WORD(b->tables + l->tables, wide, bits_at(b->data, before(l->at)) >> extra) & 31) != DISTANCE_LONG || \
		l->copy.entry == find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[DISTANCE], DISTANCE_ROOM, bits_at(b->data, before(l->at)) >> extra))
	gives(returned == DAMAGED || (l->at == before(l->at) + extra + l->copy.size && l->out == before(l->out) + 4 * l->copy.count))
	gives(STAYS_BEFORE(before, b->pixels, pixel, before(l->out)) && STAYS_BEFORE(before, b->pixels, source, before(l->out)))
	gives(returned == DAMAGED || (STAYS_KNOWN(s, b->pixels, COLORS_AND_CACHE, l->noted, l->out) && \
		COPIES_OLD(COLORS_AND_CACHE, b->pixels, s->gone, s->lap, l->noted, before(l->out), 4 * l->copy.count, 4 * l->copy.distance)))
	gives(returned == DAMAGED || !COPY_KNOWN(before(l->out), 4 * l->copy.count, 4 * l->copy.distance, s->lap) || \
		PUT_RIGHT(before, b->pixels, before(l->out), 4 * l->copy.count, 4 * l->copy.distance, s->lap))
)
{
	const uint8_t *const tables = b->tables + l->tables;
	uint64_t bits = bits_at(b->data, l->at);
	const uint32_t count = least + ((uint32_t) bits & ((1u << extra) - 1));
	bits >>= extra;
	const uint32_t entry = load32(tables + (8u << wide) + 4 * ((uint32_t) bits & ((1 << DISTANCE_BITS) - 1)));
	uint32_t distance = entry >> LEAST_DISTANCE, size = entry & 31, more = entry >> MORE_BITS & 31;
	if (size != DISTANCE_LONG)
		distance += (uint32_t) (bits >> size) & ((1u << more) - 1);
	else {
		const uint32_t far = find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[DISTANCE], DISTANCE_ROOM, bits), base = distances[far >> 4 & 63];
#ifdef CBMC
		l->copy.entry = far;
#endif
		size = far & 15;
		more = base & 31;
		const uint32_t number = (base >> 5) + ((uint32_t) (bits >> size) & ((1u << more) - 1));
		distance = number <= 128 ? any_at(&s->near[number & 127]) / 4 : number - 120;
	}
#ifdef CBMC
	l->copy.count = count;
	l->copy.distance = distance;
	l->copy.size = size + more;
#endif
	l->at += extra + size + more;
	l->bits = bits >> size >> more;
	return put_copy(s, b, l, 4 * count, 4 * distance, COLORS_AND_CACHE);
}

/* Read a symbol that isn't a place in the cache, or that has a long codeword. */
/* Proof: any-loads; unwind read_color.0:4 */
INLINE int
read_color(const Symbols *s, const Buffers *b, Place *l, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS)
	writes(l->at, l->out, l->bits, l->fresh, whole(b->cache), whole(b->pixels) COPY_NOTE(l))
	gives(returned == FINISHED || returned == DAMAGED || returned == UNUSUAL)
	gives(returned == DAMAGED || (PLACE_RIGHT(l, s, COLORS_AND_CACHE) && STAYS_KNOWN(s, b->pixels, COLORS_AND_CACHE, l->noted, l->out)))
	gives(returned == DAMAGED || l->out > before(l->out) || (returned == UNUSUAL && l->out == before(l->out)))
)
{
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables;
	const uint16_t *const codes = codes_of(b, l, COLORS_AND_CACHE, wide);
	uint32_t *const cache = b->cache;
	const uint32_t entry = l->entry;
	uint32_t at = l->at + (entry & 15), symbol = entry >> GREEN_PART, color, others = OTHERS_LONG;
	if (entry & LITERAL)
		others = load32(tables + (4u << wide) + 4 * ((uint32_t) (l->bits >> (entry & 15)) & ((1u << wide) - 1)));
	else {
		uint32_t least = entry >> LEAST_LENGTH, extra = entry >> EXTRA_BITS & 31;
		int copy = entry & COPY;
		if (!copy) {
			const uint32_t next = find_entry(codes + places[GREEN], s->green_room, l->bits);
			at = l->at + (next & 15);
			symbol = next >> 4;
			copy = symbol >= LITERALS && symbol < LITERALS + LENGTHS;
			least = lengths[(symbol - LITERALS) & 31] >> 5;
			extra = lengths[(symbol - LITERALS) & 31] & 31;
		}
		if (copy) {
			l->at = at;
			return copy_colors(s, b, l, least, extra, wide);
		}
	}
	const uint32_t more = others >> 8 & 255;
	uint8_t *const to = b->pixels + l->out;
	color = (others & ~OTHERS_LONG) | symbol << 8;
	if (more <= 15) {
		at += more;
		l->bits = l->bits >> (entry & 15) >> more;
	}
	else {
		if (symbol >= LITERALS + LENGTHS) {
			color = any_at(&cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]);
			if (color == UNWRITTEN)
				return UNUSUAL;
			store32(to, color);
			l->at = at;
			l->bits = bits_at(data, at);
			l->out += 4;
			return FINISHED;
		}
		color = symbol << 8;
		for (int i = RED; i <= ALPHA; i++) {
			const uint32_t next = find_entry(codes + places[i], COLOR_ROOM, bits_at(data, at));
			at += next & 15;
			color |= next >> 4 << (i == RED ? 16 : i == BLUE ? 0 : 24);
		}
		l->bits = bits_at(data, at);
	}
	if (color == UNWRITTEN)
		return UNUSUAL;
	l->fresh = remember_color(cache, color, s->cache_shift) ? l->out : l->fresh;
	store32(to, color);
	l->at = at;
	l->out += 4;
	return FINISHED;
}

/* ---- All of a loop ---- */

#ifdef CBMC
/* All pixels in front of the next one are complete. If the old one is new among them, note its color. */
static void
note_pixels(const Symbols *s, const Buffers *b, Place *l, Style style)
{
	const uint32_t place = (uint32_t) any_old - s->gone;
	if (any_old >= 0 && (uint32_t) any_old >= s->gone && place >= l->noted / PIXEL_SIZE(style) && place < l->out / PIXEL_SIZE(style))
		its_color = ONE_BYTE(style) ? b->pixels[place] : ((const AnyWord *) (b->pixels + 4 * place))->v;
	l->noted = l->out;
}

/* The segment with column x leads to the tables of the tile there. */
/* Proof: choose */
static void
column_known(const Symbols *s, const Segment *segments, uint32_t x, Style style)
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->count >= 1 && s->count <= 1 << 12 && s->next >= 0 && s->next < s->count && object(segments, sizeof(Segment) * s->count))
	needs(x < 1 << 14 && x < s->w && SEGMENTS_KNOWN(s, segments, style) && HAS_COLUMN(s->next, x))
	needs(choose(any_segment, s->next) && choose(any_column, x))
	writes()
	gives(GROUP_AT(s, segments) == tile_tables[x >> s->shift])
)
{
	(void) s, (void) segments, (void) x, (void) style;
}

/* The next codeword is read with the tables of the tile that has the next pixel. */
static void
check_tables(const Symbols *s, const Buffers *b, const Place *l, Style style)
{
	const uint32_t pixel = s->gone + l->out / PIXEL_SIZE(style), y = line_of(pixel, s->w, s->low, s->high), x = pixel - PRODUCT(y, s->w);
	segment_known(b->segments, s->next);
	if (s->count > 1) {
		lines_apart(y, l->y, s->w);
		lines_apart(l->y, y, s->w);
	}
	column_known(s, b->segments, x, style);
	__CPROVER_assert(y >= s->low && y < s->high && l->tables == tile_tables[x >> s->shift], "the tables belong to the tile of the pixel");
}
#else
#define note_pixels(s, b, l, style) ((void) 0)
#define check_tables(s, b, l, style) ((void) 0)
#endif

INLINE int
read_symbols(Symbols *restrict s, const Buffers *buffers, uint32_t until, Style style, int wide)
{
	const Buffers own = *buffers, *const b = &own;
	Place place = { .at = s->at, .out = s->out, .stop = s->stop < until ? s->stop : until, .until = until, .part = s->out & (PARTS(style) - 1),
		.fresh = s->fresh, .tables = group_at(s, b->segments), .bits = style == COLORS_AND_CACHE ? bits_at(b->data, s->at) : 0,
		.steps = 2 * until + 2 }, *const l = &place;
	int status = FINISHED;
#ifdef CBMC
	place.noted = s->out;
	place.row = s->row;
	place.y = s->y;
#endif
	while (status == FINISHED)
	LOOP(
		writes(place, status, s->next COLOR_NOTE; CACHED(style): whole(own.cache); 1: whole(own.pixels))
		keeps(status >= FINISHED && status <= UNUSUAL && (status != UNUSUAL || CACHED(style)) && (status != OUT_OF_BITS || place.at > s->limit))
		keeps(status == DAMAGED || (place.out >= BYTES_KEPT(style, s->out) && place.out <= s->end + 28 && (style != COLORS_AND_CACHE || place.out % 4 == 0)))
		keeps(status != FINISHED || (PLACE_RIGHT(&place, s, style) && place.until == until))
		keeps(s->next >= 0 && s->next < s->count)
		keeps(status == DAMAGED || (place.tables == GROUP_AT(s, own.segments) && ROW_KNOWN(s, &place, until, style)))
		keeps(status == DAMAGED || (place.noted >= BYTES_KEPT(style, s->out) && BYTES_KEPT(style, place.noted) <= place.out && STAYS_KNOWN(s, own.pixels, style, place.noted, place.out)))
		keeps(!(any_old >= 0 && (uint32_t) any_old < s->gone + s->out / PIXEL_SIZE(style)) || its_color == entered(its_color))
		lessens(status != FINISHED ? 0 : style == COLORS_AND_CACHE ? s->end + 29 - place.out : place.steps)
	)
	{
		note_pixels(s, b, l, style);
		if (!enter_segment(s, b->segments, l only_proof(, style))) {
			status = l->steps ? FINISHED : DAMAGED;
			break;
		}
		check_tables(s, b, l, style);
		if (style == COLORS_AND_CACHE) {
			if (l->at > s->limit) {
				status = OUT_OF_BITS;
				break;
			}
			look_up_places(s, b, l, wide);
			note_pixels(s, b, l, style);
			if (l->entry & STOP)
				status = read_color(s, b, l, wide);
			continue;
		}
		if ((status = look_up_symbols(s, b, l, style, wide)) != FINISHED)
			continue;
		if (ONE_BYTE(style) && l->out > l->stop)
			finish_segment(s, b, l, style, wide);
		note_pixels(s, b, l, style);
		if (l->out < l->stop)
			status = read_rare_symbol(s, b, l, style, wide);
	}
	if (status != DAMAGED)
		note_pixels(s, b, l, style);
	s->at = l->at;
	s->out = l->out;
	s->stop = l->stop;
	s->fresh = l->fresh;
#ifdef CBMC
	s->row = l->row;
	s->y = l->y;
#endif
	return s->out > s->end ? DAMAGED : status;
}

#define LOOPS(name, style) \
	STEP int \
	name##_8(Symbols *s, const Buffers *b, uint32_t until) \
	LOOP_PROMISE(s, b, until, style, 8) \
	{ \
		return read_symbols(s, b, until, style, 8); \
	} \
	STEP int \
	name##_large(Symbols *s, const Buffers *b, uint32_t until) \
	LOOP_PROMISE(s, b, until, style, LARGE_LOOK_UP(style)) \
	{ \
		return read_symbols(s, b, until, style, LARGE_LOOK_UP(style)); \
	}
/* All of them. Proof: closed-tables; separate */
LOOPS(whole_colors, WHOLE_COLORS)
LOOPS(only_green, ONLY_GREEN)
LOOPS(colors_and_cache, COLORS_AND_CACHE)
LOOPS(green_and_cache, GREEN_AND_CACHE)
#undef LOOPS

/* Proof: closed-tables; separate */
int
read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
{
#define EITHER(name) (bits == 8 ? name##_8(s, b, until) : name##_large(s, b, until))
	return style == WHOLE_COLORS ? EITHER(whole_colors) : style == ONLY_GREEN ? EITHER(only_green) :
		style == COLORS_AND_CACHE ? EITHER(colors_and_cache) : EITHER(green_and_cache);
#undef EITHER
}

#define KNOWS_STEPS
#include "vp8l-symbols.h"

/* ---- Tables ---- */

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
#define COLOR_TABLE_BITS(bits) ((bits) == 8 || (bits) == MOST_LOOP_BITS)

/* What the entries mean. Only the proofs with LOOKS look at that, because it makes the others very large. */
#ifdef LOOKS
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
/* COLORS_AND_CACHE: a word of the table */
#define WORD(x) (((const AnyWord *) (table + 4 * (x)))->v)
#define SECOND_IN(x) ((x) >> SIZE_OF(x))
/* A part of a color in front of the others: `rest` is what was there for the bits behind it. */
#define PART_AT(shift) ((shift) == 24 ? ALPHA : (shift) == 0 ? BLUE : RED)
#define NEXT_PART(shift) ((shift) == 16 ? any_blue : any_alpha)
#define OTHER_RIGHT(x, w, rest) (SIZE_OF(x) == TOO_LONG || SIZE_OF(x) + FIELD(rest, 8, 8) > bits ? (w) == OTHERS_LONG : \
	(w) == (((rest) & ~OTHERS_LONG) | (uint32_t) SYMBOL_OF(x) << shift | (SIZE_OF(x) + FIELD(rest, 8, 8)) << 8))
#define OTHER_JOINED(old) (!INSIDE(PLACE_IN(PART_AT(shift))) || (!last && NEXT_PART(shift) != SECOND_IN(PLACE_IN(PART_AT(shift)))) || \
	OTHER_RIGHT(PLACE_IN(PART_AT(shift)), WORD(PLACE_IN(PART_AT(shift))), (last ? 0 : old(WORD(PLACE_BEFORE(NEXT_PART(shift)))))))
#define OTHER_KEPT(i) (last || !INSIDE(NEXT_PART(shift)) || (uint32_t) NEXT_PART(shift) >= (i) || WORD(NEXT_PART(shift)) == entered(WORD(PLACE_BEFORE(NEXT_PART(shift)))))
#define DISTANCES_BELOW(i) (any_green < 0 || (uint32_t) any_green >= (i) || DISTANCE_RIGHT(any_green, own[any_green], WORD(any_green), near))
#define RIGHT_BELOW(i, x, right) (!INSIDE(x) || (uint32_t) (x) >= (i) || (right))
#define RIGHT_FROM(i, x, right) (!INSIDE(x) || (uint32_t) (x) < (i) || (right))
#define LOOK_BITS(large) (bits == (LOOKS ? (large) : 8))
#define ITS BUILT
#define LOOK_AT(...) (__VA_ARGS__)
/* `own` is the table of this code. */
#define IS_FROM(part) __CPROVER_assert(BUILT_FROM(&codes[part]), "the table belongs to this code")
#else
#define DISTANCES_BELOW(i) 1
#define IS_FROM(part) (void) 0
#define ITS
#define LOOK_BITS(large) 1
#define LOOK_AT(...) CLOSED(loop_says, __VA_ARGS__)
#define PART_MERGED(part) 1
#define PARTS_KEPT(old, part) 1
#define OTHER_JOINED(old) 1
#define OTHER_KEPT(i) 1
#define RIGHT_BELOW(i, x, right) 1
#define RIGHT_FROM(i, x, right) 1
#endif

/* And it has what the code says about the bits at the place of this part. */
#ifdef CBMC
#define NOTE(part) { IS_FROM(part); if (PLACE_IN(part) >= 0 && PLACE_IN(part) < 1 << bits) first_known(own, bits, CODE_OF(group, part), PLACE_IN(part)); }
#else
#define NOTE(part) (void) 0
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

/* In proofs: 1 more for a large table, and 2 more for places in the cache. Only the proofs of merge_pixels() and build_pixels()
 * have this number, and see what the table contains. It would make the others very large. */
#ifdef PIXEL_TABLE
#define PIXEL_KIND(style, bits) ((bits) == (PIXEL_TABLE & 1 ? MOST_LOOP_BITS : 8) && (style) == (PIXEL_TABLE >> 1 ? GREEN_AND_CACHE : ONLY_GREEN))
#define PIXEL_FACT(...) (__VA_ARGS__)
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
#define LOOK_RIGHT LOOK_SAYS(tables, bits, first, least, width, own[any_look], own[any_second], own[any_third])
/* That needs only these from the other places. */
#define REST_RIGHT (NO_LOOK || \
	(NOT_SPECIAL(any_second, tables[any_second] >> 5 == 3 || HAS_ONE(any_second) || HAS_TWO(any_second, any_third)) && \
	NOT_SPECIAL(any_third, tables[any_third] >> 5 > 1 || HAS_ONE(any_third))))
#define DONE_BEFORE(i, x, right) (NO_LOOK || (uint32_t) (x) >= (i) || (right))
#else
#define PIXEL_KIND(style, bits) 1
#define PIXEL_FACT(...) CLOSED(loop_says, __VA_ARGS__)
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
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << bits))
	writes(bytes(table, 4 << bits))
	gives(RIGHT_FROM(0, any_green, GREEN_RIGHT(own[any_green], own[SECOND_IN(any_green)], WORD(any_green), bits)))
)
{
	for (uint32_t i = 0; i < 1u << bits; i++)
	LOOP(
		writes(i, bytes(table, 4 << bits))
		keeps(i <= 1u << bits)
		keeps(RIGHT_BELOW(i, any_green, GREEN_RIGHT(own[any_green], own[SECOND_IN(any_green)], WORD(any_green), bits)))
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
	needs(LOOK_BITS(MOST_LOOP_BITS))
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
/* Proof: z3; separate; cases LOOKS; unwind build_colors.0:5 */
static void
build_colors(uint8_t *tables, int bits, const PrefixCode codes[CODES] only_proof(, uint32_t group))
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(TABLE_BITS(bits) && object(tables, 20 << bits) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	writes(bytes(tables, 20 << bits) ITS ALSO(loop_says))
	gives(LOOK_AT(LOOP_SAYS(tables, WHOLE_COLORS, bits, group, 1)))
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	for (int part = ALPHA; part >= GREEN; part--) {
		build_first_table(own, bits, &codes[part] only_proof(, CODE_OF(group, part), MOST_SYMBOLS));
		NOTE(part);
		merge_parts(tables, own, part, bits);
	}
}

/* The first table for COLORS_AND_CACHE. `own` has room for the table of a code. */
/* Proof: z3; cases LOOKS */
static void
build_greens(uint8_t *table, uint16_t *own, int bits, const PrefixCode codes[CODES] only_proof(, uint32_t group))
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << MOST_LOOP_BITS))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	writes(bytes(table, 4 << bits), whole(own) ITS)
	gives(LOOK_AT(GREENS_SAY(table, bits, group)))
)
{
	build_first_table(own, bits, &codes[GREEN] only_proof(, CODE_OF(group, GREEN), MOST_SYMBOLS));
	IS_FROM(GREEN);
	join_places(table, own, bits);
#ifdef CBMC
	if (any_green >= 0 && any_green < 1 << bits) {
		first_known(own, bits, CODE_OF(group, GREEN), any_green);
		first_known(own, bits, CODE_OF(group, GREEN), any_green >> (own[any_green] & 15));
	}
#endif
}

/* The second one */
/* Proof: z3; cases LOOKS */
static void
build_others(uint8_t *table, uint16_t *own, int bits, const PrefixCode codes[CODES] only_proof(, uint32_t group))
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(COLOR_TABLE_BITS(bits) && object(table, 4 << bits) && object(own, 2 << MOST_LOOP_BITS))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	writes(bytes(table, 4 << bits), whole(own) ITS)
	gives(LOOK_AT(OTHERS_SAY(table, bits, group)))
)
{
	build_first_table(own, bits, &codes[ALPHA] only_proof(, CODE_OF(group, ALPHA), MOST_SYMBOLS));
	NOTE(ALPHA);
	join_others(table, own, bits, 24, 1);
	build_first_table(own, bits, &codes[BLUE] only_proof(, CODE_OF(group, BLUE), MOST_SYMBOLS));
	NOTE(BLUE);
	join_others(table, own, bits, 0, 0);
	build_first_table(own, bits, &codes[RED] only_proof(, CODE_OF(group, RED), MOST_SYMBOLS));
	NOTE(RED);
	join_others(table, own, bits, 16, 0);
}

#ifdef CBMC
/* The entry for this number has the right distance. */
/* Proof: z3; choose */
static inline void
near_known(const uint32_t *near, int w, uint32_t number)
PROMISE(
	needs(object(near, 512) && w >= 1 && w <= 1 << 14 && number >= 1 && number <= 120)
	needs(NEAR_SAYS(near, 4u, w) && choose(any_near, number))
	writes()
	gives((near[number] / 4 & (1 << 22) - 1) == (uint32_t) DISTANCE_OF(number, w))
)
{
	(void) near, (void) w, (void) number;
}
#endif

/* The third one */
/* Proof: z3; cases LOOKS:1 */
static void
build_distances(uint8_t *table, uint16_t *own, const PrefixCode codes[CODES], const uint32_t *near only_proof(, uint32_t group, int w))
PROMISE(
	needs(object(table, 4 << DISTANCE_BITS) && object(own, 2 << MOST_LOOP_BITS) && object(near, 512) && w >= 1 && w <= 1 << 14 && NEAR_SAYS(near, 4u, w))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	writes(bytes(table, 4 << DISTANCE_BITS), whole(own) ITS)
	gives(LOOK_AT(DISTANCES_SAY(table, w, group)))
)
{
	build_first_table(own, DISTANCE_BITS, &codes[DISTANCE] only_proof(, CODE_OF(group, DISTANCE), MOST_SYMBOLS));
	IS_FROM(DISTANCE);
	join_distances(table, own, near);
#ifdef CBMC
	if (any_green >= 0 && any_green < 1 << DISTANCE_BITS) {
		const uint32_t entry = own[any_green];
		first_known(own, DISTANCE_BITS, CODE_OF(group, DISTANCE), any_green);
		if (entry >> 4 < DISTANCES && NUMBER_IN(any_green, entry) <= 120)
			near_known(near, w, NUMBER_IN(any_green, entry));
	}
#endif
}

/* All tables for COLORS_AND_CACHE */
/* Proof: separate; cases LOOKS */
static void
build_places(uint8_t *tables, int bits, const PrefixCode codes[CODES], const uint32_t *near only_proof(, uint32_t group, int w))
PROMISE(
	needs(LOOK_BITS(MOST_LOOP_BITS))
	needs(COLOR_TABLE_BITS(bits) && object(tables, (8 << bits) + (4 << DISTANCE_BITS)))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group) && object(near, 512) && w >= 1 && w <= 1 << 14 && NEAR_SAYS(near, 4u, w))
	writes(bytes(tables, (8 << bits) + (4 << DISTANCE_BITS)) ITS ALSO(loop_says))
	gives(LOOK_AT(LOOP_SAYS(tables, COLORS_AND_CACHE, bits, group, w)))
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	build_greens(tables, own, bits, codes only_proof(, group));
	build_others(tables + (4u << bits), own, bits, codes only_proof(, group));
	build_distances(tables + (8u << bits), own, codes, near only_proof(, group, w));
}

/* All tables if only the green part has a code for more than one symbol */
/* Proof: z3; cases PIXEL_TABLE:4 */
static void
build_pixels(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES] only_proof(, uint32_t group))
PROMISE(
	needs(PIXEL_KIND(style, bits))
	needs(TABLE_BITS(bits) && object(tables, 5 << bits) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	writes(bytes(tables, 5 << bits) ITS ALSO(loop_says))
	gives(PIXEL_FACT(LOOP_SAYS(tables, style, bits, group, 1)))
)
{
	uint16_t own[1 << MOST_LOOP_BITS];
	build_first_table(own, bits, &codes[GREEN] only_proof(, CODE_OF(group, GREEN), MOST_SYMBOLS));
	if (style == ONLY_GREEN)
		merge_pixels(tables, own, bits, 0, 0, 8);
	else
		merge_pixels(tables, own, bits, LITERALS + LENGTHS, 1, PLACE_BITS);
#ifdef CBMC
	if (any_look >= 0 && any_look < 1 << bits) {
		const uint32_t second = any_look >> (own[any_look] & 15);
		first_known(own, bits, CODE_OF(group, GREEN), any_look);
		first_known(own, bits, CODE_OF(group, GREEN), second);
		first_known(own, bits, CODE_OF(group, GREEN), second >> (own[second] & 15));
	}
#endif
}

void
build_loop_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES], const uint32_t *near only_proof(, uint32_t group, int w))
{
	if (style == WHOLE_COLORS)
		build_colors(tables, bits, codes only_proof(, group));
	else if (style == COLORS_AND_CACHE)
		build_places(tables, bits, codes, near only_proof(, group, w));
	else
		build_pixels(tables, style, bits, codes only_proof(, group));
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
#define HAS_VECTOR(start, i, more, room) ((start) >= 0 && (uint32_t) (start) <= (room) && (i) <= (room) - (uint32_t) (start) && (more) <= 48 && \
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
	needs(out <= 1 << 29 && from <= 1 << 29 && count >= 1 && count <= 4 * LONGEST_COPY)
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

#ifdef CBMC
#include "proofs/memory/vp8l-copies.h"
#endif

/* ---- The cache ---- */

#ifdef CBMC
void
real_places(uint32_t color, int bits)
PROMISE(
	needs(bits >= 1 && bits <= MOST_CACHE_BITS)
	writes()
	gives(REAL_PLACE(color, 32 - bits) == FILE_PLACE(color, bits) && REAL_PLACE(color, 32 - bits) < 1u << bits)
	gives(color != 0 || REAL_PLACE(color, 32 - bits) == 0)
)
{
	(void) color, (void) bits;
}
#endif

/* Each color has its own place, but others share it. The first one is 1. Returns 1 if
 * this replaces another color. In proofs, this is the color of the pixel at the byte `at`, and the program has already put it into its cache. The last
 * one that replaced another color was at `fresh` so far. */
/* Proof: separate */
INLINE int
remember_color(uint32_t *cache, uint32_t full, int shift only_proof(, const Symbols *s, Style style, uint32_t fresh, uint32_t at))
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && shift == s->cache_shift && CACHED(style) && s->gone <= 1 << 30 && at <= 1 << 28)
	needs(!FOLLOWS || (at % PIXEL_SIZE(style) == 0 && steps.cache_bits == HASH_BITS(s) && s->gone + at / PIXEL_SIZE(style) < 1 << 28 && full != UNWRITTEN && picture[s->gone + at / PIXEL_SIZE(style)] == full && PLACES_AHEAD(cache, full) && RECENT_HAVE(s, style, cache, fresh, at) && RECENT_RIGHT(s, style, fresh, at)))
	needs(!FOLLOWS || style != GREEN_AND_CACHE || (GREEN_ALL(s, cache) && full == GREEN_FULL(s, full)))
	writes(whole(cache) CACHE_CHANGES ALSO(green_says) ALSO(recent_says))
	gives(returned == 0 || returned == 1)
	gives(!FOLLOWS || GREEN_CACHE(s, style, cache))
	gives(!FOLLOWS || (PLACES_HAVE(cache) && RECENT_HAVE(s, style, cache, returned ? at : fresh, at + PIXEL_SIZE(style)) && RECENT_RIGHT(s, style, returned ? at : fresh, at + PIXEL_SIZE(style))))
)
{
	uint32_t *const place = &cache[HASH_PLACE(full, shift) + 1];
	const uint32_t old = any_at(place);
	*place = full;
	return old != full && old != UNWRITTEN;
}

/* ---- Pixels ---- */

/* In promises: `p` is the pixel at the byte i. */
#define CHANGES_PROMISE(style) PROMISE( \
	needs(object(s, sizeof(Symbols)) && room <= 1 << 29 && object(pixels, room) && within(pixels, p, pixels + room) && PLACE_OF(p, pixels) == i) \
	needs(i <= 1 << 28 && i >= PIXEL_SIZE(style) && i + 64 <= room) \
	writes() \
	gives(returned <= 0xffff && (i % PIXEL_SIZE(style) || LANES_SAY(s, style, pixels, i, returned))) \
)
#define LANES_OF only_proof(, const uint8_t *pixels, uint32_t i, const Symbols *s, uint32_t room)
/* Which of 16 green pixels differ from the one on their left? */
/* Proof: values */
INLINE uint32_t
changes(const uint8_t *p LANES_OF)
CHANGES_PROMISE(GREEN_AND_CACHE)
{
	only_proof(remember(p, pixels);)
	return wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(p), wasm_v128_load(p - 1))) ^ 0xffff;
}

/* Which of 16 pixels with four bytes differ from the one on their left? */
/* Proof: values */
INLINE uint32_t
color_changes(const uint8_t *p LANES_OF)
CHANGES_PROMISE(COLORS_AND_CACHE)
{
	only_proof(remember(p, pixels);)
	const uint8_t *const left = p - 4;
	const vec a = wasm_i32x4_eq(wasm_v128_load(p), wasm_v128_load(left)), b = wasm_i32x4_eq(wasm_v128_load(p + 16), wasm_v128_load(left + 16));
	const vec c = wasm_i32x4_eq(wasm_v128_load(p + 32), wasm_v128_load(left + 32)), d = wasm_i32x4_eq(wasm_v128_load(p + 48), wasm_v128_load(left + 48));
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d))) ^ 0xffff;
}

#define FIRST ((i - out) / PIXEL_SIZE(style))
#define LAST ((CHUNK_END(style, i, stop) - out) / PIXEL_SIZE(style))
/* Put those pixels behind i into the cache whose bit is set, as far as they come before
 * `stop`. Returns where the last one was that replaced another color, or `fresh`. In proofs, the program takes these pixels at the same time. It
 * has those of the copy up to the one with the number `from` already, and `there` are in memory.
 * Only the first 16 pixels up to stop need to be there for this call. */
/* Proof: closed-tables; separate */
INLINE uint32_t
remember_some(uint32_t *cache, const uint8_t *pixels, uint32_t i, uint32_t mask, uint32_t stop, uint32_t fresh, uint32_t constant, int shift, int green
	only_proof(, const Symbols *s, Style style, uint32_t out, uint32_t from, uint32_t there, uint32_t count, uint32_t distance, uint32_t room))
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && shift == s->cache_shift && (!green || constant == s->constant) && CACHED(style) && !!green == ONE_BYTE(style) && s->gone <= 1 << 30)
	needs(i < stop && stop <= 1 << 28 && mask <= 0xffff && room <= 1 << 29 && room == PIXELS_ROOM(s) + BYTES_BEHIND && object(pixels, room) && stop + 64 <= room)
	needs(!FOLLOWS || (i % PIXEL_SIZE(style) == 0 && stop % PIXEL_SIZE(style) == 0 && out >= PIXEL_SIZE(style) && COPY_SAYS(s, pixels, style, out, there, distance) && there <= count && count <= LONGEST_COPY && i >= out && CHUNK_END(style, i, stop) <= out + PIXEL_SIZE(style) * there && i - fresh >= PIXEL_SIZE(style)))
	needs(!FOLLOWS || (from >= FIRST && from <= LAST && (mask & ((1u << (from - FIRST)) - 1)) == 0 && (!LANES_AMONG(from - FIRST, LAST - FIRST) || LANES_SAY(s, style, pixels, i, mask))))
	needs(!FOLLOWS || from || (mask & 1) || STAYS_KNOWN(s, pixels, style, out, out + PIXEL_SIZE(style) * there))
	needs(!FOLLOWS || (COPY_AT(s, style, out, from, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, from)))
	writes(whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
	gives(STEPS_KEPT && steps.at == before(steps.at) && (returned == fresh || (returned >= i && returned < stop && returned < i + 16 * PIXEL_SIZE(style) && (!FOLLOWS || returned % PIXEL_SIZE(style) == 0))))
	gives(!FOLLOWS || (COPY_AT(s, style, out, LAST, count, distance) && COPY_CACHED(s, cache, pixels, style, returned, out, LAST)))
)
{
#ifdef CBMC
	const uint32_t first = FIRST, last = LAST, all = mask, none = fresh;
	uint32_t taken = from;
#endif
	for (; mask; mask &= mask - 1)
	LOOP(
		writes(mask, fresh, taken, whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
		keeps(mask <= 0xffff && STEPS_ENTERED && (!FOLLOWS || (taken >= from && taken <= last && mask == (all >> (taken - first)) << (taken - first) && (taken || (mask & 1) || STAYS_KNOWN(s, pixels, style, out, out + PIXEL_SIZE(style) * there)))))
		keeps(fresh == none || (fresh >= i && fresh < stop && fresh < i + 16 * PIXEL_SIZE(style) && (!FOLLOWS || (fresh % PIXEL_SIZE(style) == 0 && fresh < i + PIXEL_SIZE(style) * (taken - first)))))
		keeps(!FOLLOWS || (COPY_AT(s, style, out, taken, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, taken)))
		lessens(mask)
	)
	{
		const uint32_t at = i + __builtin_ctz(mask) * (green ? 1 : 4);
#ifdef CBMC
		const uint32_t next = at < stop ? first + __builtin_ctz(mask) : last;
		loop_same_run(s, cache, pixels, style, fresh, out, there, count, distance, first, all, taken, next);
		taken = next;
#endif
		if (at >= stop)
			break;
		const uint32_t color = green ? constant | (uint32_t) any_at(&pixels[at]) << 8 : load32(pixels + at);
#ifdef CBMC
		if (FOLLOWS)
			loop_new_known(s, cache, pixels, style, fresh, out, there, count, distance, taken, color);
		taken++;
#endif
		fresh = remember_color(cache, color, shift only_proof(, s, style, fresh, at)) ? at : fresh;
	}
	only_proof(loop_same_run(s, cache, pixels, style, fresh, out, there, count, distance, first, all, taken, last);)
#undef FIRST
#undef LAST
	return fresh;
}

/* The colors of a copy belong to the cache, too. Only its first pixels come from places
 * whose colors could be missing there. But if one of these replaces another color, that
 * one can be among the other pixels. The pixel in front of the copy is in the cache, and
 * so is each pixel that equals the one on its left. Returns the new l->fresh. In proofs, the program takes the pixels at the same time. */
/* Proof: closed-tables; separate */
INLINE uint32_t
remember_copy(const Symbols *s, uint32_t *cache, const uint8_t *pixels, uint32_t out, uint32_t count, uint32_t distance, uint32_t before_, int green only_proof(, Style style, uint32_t room))
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && CACHED(style) && !!green == ONE_BYTE(style) && s->gone <= 1 << 30)
	needs(out >= PIXEL_SIZE(style) && out <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && out + count <= 1 << 28 && distance > out - before_ && out % PIXEL_SIZE(style) == 0 && count % PIXEL_SIZE(style) == 0)
	needs(room <= 1 << 29 && room == PIXELS_ROOM(s) + BYTES_BEHIND && object(pixels, room) && out + count + 64 <= room)
	needs(!FOLLOWS || (distance % PIXEL_SIZE(style) == 0 && (out - before_) % PIXEL_SIZE(style) == 0 && COPY_SAYS(s, pixels, style, out, count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style)) && STAYS_KNOWN(s, pixels, style, out, out + count) && out - before_ >= PIXEL_SIZE(style)))
	needs(!FOLLOWS || (COPY_AT(s, style, out, 0, count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style)) && COPY_CACHED(s, cache, pixels, style, before_, out, 0)))
	writes(whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
	gives(STEPS_KEPT && steps.at == before(steps.at) && (returned == before_ || (returned >= out && returned < out + count && (!FOLLOWS || returned % PIXEL_SIZE(style) == 0))))
	gives(!FOLLOWS || (COPY_AT(s, style, out, count / PIXEL_SIZE(style), count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style)) && COPY_CACHED(s, cache, pixels, style, returned, out, count / PIXEL_SIZE(style))))
)
{
	const uint32_t end = out + count, most = distance - (out - before_), constant = s->constant;
	const uint32_t step = green ? 16 : 64;
	const int shift = s->cache_shift;
	uint32_t fresh = before_;
#define TAKEN(byte) (!FOLLOWS || (COPY_AT(s, style, out, ((byte) - out) / PIXEL_SIZE(style), count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style)) && \
	COPY_CACHED(s, cache, pixels, style, fresh, out, ((byte) - out) / PIXEL_SIZE(style))))
	for (uint32_t i = out, stop = count < most ? end : out + most, last = 0; last != end; i = last, stop = end)
	LOOP(
		writes(i, stop, last, fresh, whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
		keeps(last == end || (i >= out && i < stop && stop <= end && (i == out ? stop == end || stop - out == most : stop == end)))
		keeps(last == end || !FOLLOWS || i % PIXEL_SIZE(style) == 0)
		keeps(STEPS_ENTERED && (fresh == before_ || (fresh >= out && fresh < (last == end ? end : i) && (!FOLLOWS || fresh % PIXEL_SIZE(style) == 0))) && TAKEN(last == end ? end : i))
		lessens(end - i)
	)
	{
		last = stop;
		for (; i < last; i += step)
		LOOP(
			writes(i, fresh, whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
			keeps(i >= out && i < last + step && (!FOLLOWS || i % PIXEL_SIZE(style) == 0))
			keeps(STEPS_ENTERED && (fresh == before_ || (fresh >= out && fresh < i && fresh < last && (!FOLLOWS || fresh % PIXEL_SIZE(style) == 0))) && TAKEN(i < last ? i : last))
			lessens(last + step - i)
		)
		{
			const uint32_t mask = green ? changes(pixels + i only_proof(, pixels, i, s, room)) : color_changes(pixels + i only_proof(, pixels, i, s, room));
			fresh = remember_some(cache, pixels, i, mask, last, fresh, constant, shift, green only_proof(, s, style, out, (i - out) / PIXEL_SIZE(style), count / PIXEL_SIZE(style), count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style), room));
		}
		/* All others are there then. */
		if (fresh == before_) {
			only_proof(loop_recent_run(s, cache, pixels, style, fresh, out, count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style), (last - out) / PIXEL_SIZE(style));)
			last = end;
		}
	}
#undef TAKEN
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
	uint32_t group;              /* the number of the group whose tables these are */
	Style kind;                  /* what the tables are for, and for how many bits */
	int wide;
	uint32_t looked;             /* the bits of the last look-up of look_up_symbols() */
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

#ifdef CBMC
/* Proofs with "closed-tables" don't see which tables that is about. So this says for which style and how many bits they are. */
#define PLACE_SINGLES(s, b, l, style, bits) ((l)->kind == (style) && (l)->wide == (bits) && CLOSED(place_singles, tables_lost || SINGLES_SAY((b)->tables + (l)->tables, s, style, bits, (l)->group)))
#define PLACE_SAYS(s, b, l, style, bits) (CLOSED(place_says, tables_lost || LOOP_SAYS((b)->tables + (l)->tables, style, bits, (l)->group, (s)->w)) && PLACE_SINGLES(s, b, l, style, bits))
#endif
#ifdef CBMC
/* The same as bits_at(), for conditions of loops */
#define FILE_BITS(data, at) (((const AnyLong *) ((data) + ((at) >> 3)))->v >> ((at) & 7))
/* The lowest n bits of both are the same. */
#define LOW_BITS(a, b, n) ((((uint64_t) (a) ^ (uint64_t) (b)) & (((uint64_t) 1 << (n)) - 1)) == 0)
/* A load has at least so many bits of the file from its place on, */
enum { LOADED_BITS = 57 };
/* and these are those behind the first n of them. The bits in `bits` don't have to come from a single load. */
static void
bits_follow(const uint8_t *data, uint32_t size, uint32_t at, uint64_t bits, int known, uint32_t n)
PROMISE(
	needs(size <= 1 << 30 && object(data, size) && at <= (1u << 31) + 512 && (at >> 3) + 32 <= size && known >= 0 && known <= LOADED_BITS && n <= (uint32_t) known)
	needs(LOW_BITS(bits, bits_at(data, at), known))
	writes()
	gives(LOW_BITS(bits >> n, bits_at(data, at + n), known - (int) n))
)
{
	(void) bits_at(data, at), (void) bits_at(data, at + n), (void) bits, (void) known;
}
/* Two shifts, one after the other */
static void
shift_on(uint64_t loaded, uint32_t used, uint64_t bits, uint32_t n)
PROMISE(
	needs(used <= 45 && n <= 10 && bits == loaded >> used)
	writes()
	gives(bits >> n == loaded >> (used + n))
)
{
	(void) loaded, (void) used, (void) bits, (void) n;
}
#define DATA_SIZE(s) (((s)->limit >> 3) + SPARE_BYTES)
/* The next look-up was chosen with the bits behind the first `used` of a load. It is the one for the bits of the file there. */
static void
place_follows(const uint8_t *data, uint32_t size, uint32_t start, uint64_t loaded, uint32_t used, uint32_t at, uint32_t place, int wide)
PROMISE(
	needs(size <= 1 << 30 && object(data, size) && start <= (1u << 31) + 512 && (start >> 3) + 32 <= size && used <= 4 * MOST_LOOP_BITS && at == start + used)
	needs(loaded == bits_at(data, start) && (wide == 8 || wide == MOST_LOOP_BITS) && LOW_BITS(place, loaded >> used, wide))
	writes()
	gives(LOW_BITS(place, bits_at(data, at), wide))
)
{
	(void) bits_at(data, at), (void) place, (void) wide;
	bits_follow(data, size, start, loaded, LOADED_BITS, used);
}
/* The next bits for COLORS_AND_CACHE: at least so many of l->bits are those of the file. */
#define BITS_KNOWN(b, l, n) (tables_lost || LOW_BITS((l)->bits, FILE_BITS((b)->data, (l)->at), n))
/* So many are there when a look-up starts, and behind two or three of them. If the third one stops, only two have used bits. */
enum { BITS_FOR_ONE = MOST_LOOP_BITS, BITS_BEHIND_TWO = LOADED_BITS - 2 * MOST_LOOP_BITS, BITS_BEHIND_THREE = LOADED_BITS - 3 * MOST_LOOP_BITS };
#endif
/* In promises: everything that the parts of a loop need, and what stays true */
#define PLACE_NEEDS(s, b, l, style, bits) \
	needs(object(l, sizeof(Place))) \
	READS(needs, s, b, (l)->until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	needs(PLACE_RIGHT(l, s, style)) \
	needs(STAYS_KNOWN(s, (b)->pixels, style, (l)->noted, (l)->out)) \
	needs((s)->w >= 1 && (s)->w <= 1 << 14 && PLACE_SAYS(s, b, l, style, bits))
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
	needs(style != WHOLE_COLORS || s->count != 1 || l->stop == l->until)
	needs(SEGMENTS_KNOWN(s, segments, style) && ROW_KNOWN(s, l, l->until, style) && LINE_KNOWN(s, l->out, l->until, style) && l->until <= 1 << 28)
	writes(s->next, l->stop, l->tables, l->steps, l->row, l->y ALSO(place_says) ALSO(place_singles))
	gives(l->tables == GROUP_AT(s, segments) && ROW_KNOWN(s, l, l->until, style))
	gives(s->next >= 0 && s->next < s->count && l->stop <= l->until && l->tables <= s->last_group && l->steps <= before(l->steps))
	gives(!returned || (l->out < l->stop && l->steps >= 1))
	gives(style != WHOLE_COLORS || s->count != 1 || l->stop == l->until)
	gives(returned || l->out >= l->until || !l->steps)
)
{
	while (l->out >= l->stop)
	LOOP(
		writes(s->next, l->stop, l->tables, l->steps, l->row, l->y)
		keeps(l->tables == GROUP_AT(s, segments) && ROW_KNOWN(s, l, l->until, style))
		keeps(style != WHOLE_COLORS || s->count != 1 || l->stop == l->until)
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

#ifdef CBMC
/* The table of one of the codes is right, and the code itself, too. */
/* Proof: z3; choose */
static void
code_known(const Symbols *s, const Buffers *b, const Place *l, int part, Style style, int wide)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(part >= GREEN && part <= DISTANCE && choose(any_part, part) && !tables_lost && PLACE_SINGLES(s, b, l, style, wide))
	writes()
	gives(CODEWORDS_RIGHT(CODE_OF(l->group, part), ALPHABET(part, s->green_room - GREEN_ROOM)))
	gives(!FIFTEEN(any_next) || (ONE_BYTE(style) && IS_COLOR(part) ? CODEWORD(CODE_OF(l->group, part), any_next) == CONSTANT_ENTRY(s->constant, part) && (s->constant & 0xff00) == 0 : \
		TABLE_SAYS(codes_of(b, l, style, wide) + places[part], part == GREEN ? s->green_room : rooms[part], CODE_OF(l->group, part), any_next)))
)
{
	(void) s, (void) part, (void) codes_of(b, l, style, wide);
}

/* This entry is the codeword that these bits begin with, in the code of this part of the group of the tile. The entry comes from find_entry(). */
/* Proof: closed-tables */
static void
check_entry(const Symbols *s, const Buffers *b, const Place *l, int part, Style style, int wide, uint32_t next, uint32_t entry)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(part >= GREEN && part <= DISTANCE && !(ONE_BYTE(style) && IS_COLOR(part)) && PLACE_SINGLES(s, b, l, style, wide))
	needs(entry == find_entry(codes_of(b, l, style, wide) + places[part], part == GREEN ? s->green_room : rooms[part], next))
	writes()
	gives(tables_lost || (entry == CODEWORD(CODE_OF(l->group, part), next) && entry >> 4 < (uint32_t) ALPHABET(part, s->green_room - GREEN_ROOM)))
)
{
	(void) entry, (void) find_entry(codes_of(b, l, style, wide) + places[part], part == GREEN ? s->green_room : rooms[part], next);
	if (tables_lost)
		return;
	const uint32_t code = CODE_OF(l->group, part);
	const int alphabet = ALPHABET(part, s->green_room - GREEN_ROOM);
	code_known(s, b, l, part, style, wide);
	same_codeword(code, alphabet, next, next);
	entry_known(codes_of(b, l, style, wide) + places[part], part == GREEN ? s->green_room : rooms[part], code, next);
}
/* Bits which agree with others as far as the look-up reaches begin with the same codeword of this part, or with one that is too long. */
/* Proof: closed-tables */
static void
same_part(const Symbols *s, const Buffers *b, const Place *l, int part, Style style, int wide, uint32_t next, uint32_t other)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(!tables_lost && PLACE_SINGLES(s, b, l, style, wide) && part >= GREEN && part <= DISTANCE && !(ONE_BYTE(style) && IS_COLOR(part)))
	writes()
	gives(!SAME_BITS(next, other, CODEWORD(CODE_OF(l->group, part), next) & 15) || CODEWORD(CODE_OF(l->group, part), other) == CODEWORD(CODE_OF(l->group, part), next))
	gives(!SAME_BITS(next, other, CODEWORD(CODE_OF(l->group, part), other) & 15) || CODEWORD(CODE_OF(l->group, part), other) == CODEWORD(CODE_OF(l->group, part), next))
	gives((CODEWORD(CODE_OF(l->group, part), next) >> 4) < (uint32_t) ALPHABET(part, s->green_room - GREEN_ROOM))
)
{
	const uint32_t code = CODE_OF(l->group, part);
	const int alphabet = ALPHABET(part, s->green_room - GREEN_ROOM);
	(void) codes_of(b, l, style, wide);
	code_known(s, b, l, part, style, wide);
	same_codeword(code, alphabet, next, other);
	same_codeword(code, alphabet, other, next);
}

/* So many of the next bits decide where a look-up goes. This is what they say about the codewords there, one after the other. */
#define GREEN_AFTER(g, next, bits) ENTRY_AT(g, GREEN, next, bits)
#define NEXT_AFTER(g, next, bits) ((uint32_t) (next) >> (GREEN_AFTER(g, next, bits) & 15))
#define LOOKED_GREEN(entry, value, style, bits, g, next) LOOKED(entry, value, bits, FIRST_PIXEL(style), LEAST_NUMBER(style), NUMBER_WIDTH(style), GREEN_AFTER(g, next, bits), \
	GREEN_AFTER(g, NEXT_AFTER(g, next, bits), bits), GREEN_AFTER(g, NEXT_AFTER(g, NEXT_AFTER(g, next, bits), bits), bits))
/* The entries for these bits are the codewords that they begin with, up to three. */
/* Proof: z3; choose */
static void
pixels_known(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && ONE_BYTE(style) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(!tables_lost && PLACE_SAYS(s, b, l, style, wide) && choose(any_look, next & ((1u << wide) - 1)))
	needs(choose(any_second, NEXT_AFTER(l->group, next & ((1u << wide) - 1), wide)) && choose(any_third, NEXT_AFTER(l->group, NEXT_AFTER(l->group, next & ((1u << wide) - 1), wide), wide)))
	writes()
	gives(LOOKED_GREEN((b->tables + l->tables)[next & ((1u << wide) - 1)], VALUE_THERE(b->tables + l->tables, wide, 1u, 0, next & ((1u << wide) - 1)), style, wide, l->group, next))
)
{
	const uint32_t look = next & ((1u << wide) - 1), second = NEXT_AFTER(l->group, look, wide), next_second = NEXT_AFTER(l->group, next, wide);
	/* Each of these bits begins with the same codeword as those of the look-up, unless that is too long. */
	same_part(s, b, l, GREEN, style, wide, look, next);
	same_part(s, b, l, GREEN, style, wide, second, next_second);
	same_part(s, b, l, GREEN, style, wide, NEXT_AFTER(l->group, second, wide), NEXT_AFTER(l->group, next_second, wide));
}

/* WHOLE_COLORS: a look-up starts at a part of the color, and these are the bits where each part from there on begins. */
#define PART_AFTER(g, part, next, bits) ((uint32_t) (next) >> (ENTRY_AT(g, part, next, bits) & 15))
#define RED_BITS(g, part, next, bits) ((part) == GREEN ? PART_AFTER(g, GREEN, next, bits) : (part) == RED ? (uint32_t) (next) : 0)
#define BLUE_BITS(g, part, next, bits) ((part) <= RED ? PART_AFTER(g, RED, RED_BITS(g, part, next, bits), bits) : (part) == BLUE ? (uint32_t) (next) : 0)
#define ALPHA_BITS(g, part, next, bits) ((part) <= BLUE ? PART_AFTER(g, BLUE, BLUE_BITS(g, part, next, bits), bits) : (uint32_t) (next))
#define GREEN_CODE(g, part, next, bits) ENTRY_AT(g, GREEN, (part) == GREEN ? (uint32_t) (next) : 0, bits)
#define RED_CODE(g, part, next, bits) ENTRY_AT(g, RED, RED_BITS(g, part, next, bits), bits)
#define BLUE_CODE(g, part, next, bits) ENTRY_AT(g, BLUE, BLUE_BITS(g, part, next, bits), bits)
#define ALPHA_CODE(g, part, next, bits) ENTRY_AT(g, ALPHA, ALPHA_BITS(g, part, next, bits), bits)
/* What such a look-up finds if these are the codewords of all parts: the one of this part, or it and all behind it. */
#define BYTE_CODE(e) (((e) & 15) != TOO_LONG && (e) >> 4 < LITERALS)
#define THIS_CODE(part, G, R, B, A) ((part) == GREEN ? (G) : (part) == RED ? (R) : (part) == BLUE ? (B) : (A))
#define IF_FROM(part, q, x) ((q) < (part) ? 0 : (x))
#define ALL_SIZES(part, G, R, B, A) (IF_FROM(part, GREEN, (G) & 15) + IF_FROM(part, RED, (R) & 15) + IF_FROM(part, BLUE, (B) & 15) + ((A) & 15))
#define CODE_BYTE(part, q, e) IF_FROM(part, q, (uint32_t) (e) >> 4 << 8 * ((q) - (part) & 3))
#define LOOKED_COLOR(size_, value_, bits, part, G, R, B, A) (!BYTE_CODE(THIS_CODE(part, G, R, B, A)) ? (size_) == SPECIAL && (value_) == THIS_CODE(part, G, R, B, A) : \
	((size_) == ((THIS_CODE(part, G, R, B, A) & 15) | ((part) + 1) << 5) && (value_) == THIS_CODE(part, G, R, B, A) >> 4) || \
	(((part) > GREEN || BYTE_CODE(G)) && ((part) > RED || BYTE_CODE(R)) && ((part) > BLUE || BYTE_CODE(B)) && BYTE_CODE(A) && ALL_SIZES(part, G, R, B, A) <= (uint32_t) (bits) && \
		(size_) == (ALL_SIZES(part, G, R, B, A) | 4 << 5) && (value_) == CODE_BYTE(part, GREEN, G) + CODE_BYTE(part, RED, R) + CODE_BYTE(part, BLUE, B) + CODE_BYTE(part, ALPHA, A)))
#define LOOKED_PARTS(size_, value_, bits, g, part, next) LOOKED_COLOR(size_, value_, bits, part, \
	GREEN_CODE(g, part, next, bits), RED_CODE(g, part, next, bits), BLUE_CODE(g, part, next, bits), ALPHA_CODE(g, part, next, bits))

/* The entries for these bits are the codewords that they begin with. */
/* Proof: z3; choose */
static void
colors_known(const Symbols *s, const Buffers *b, const Place *l, int wide, int part, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(WHOLE_COLORS, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(WHOLE_COLORS, wide, s->green_room)))
	needs(!tables_lost && PLACE_SAYS(s, b, l, WHOLE_COLORS, wide) && part >= GREEN && part <= ALPHA)
	needs(choose(any_green, part == GREEN ? next & ((1u << wide) - 1) : 0) && choose(any_red, RED_BITS(l->group, part, next & ((1u << wide) - 1), wide)))
	needs(choose(any_blue, BLUE_BITS(l->group, part, next & ((1u << wide) - 1), wide)) && choose(any_alpha, ALPHA_BITS(l->group, part, next & ((1u << wide) - 1), wide)))
	writes()
	gives(LOOKED_PARTS(SIZE_THERE(b->tables + l->tables, wide, part, next & ((1u << wide) - 1)), VALUE_THERE(b->tables + l->tables, wide, 4u, part, next & ((1u << wide) - 1)), wide, l->group, part, next))
)
{
	const uint32_t look = next & ((1u << wide) - 1), g = l->group;
	if (part == GREEN)
		same_part(s, b, l, GREEN, WHOLE_COLORS, wide, look, next);
	if (part <= RED)
		same_part(s, b, l, RED, WHOLE_COLORS, wide, RED_BITS(g, part, look, wide), RED_BITS(g, part, next, wide));
	if (part <= BLUE)
		same_part(s, b, l, BLUE, WHOLE_COLORS, wide, BLUE_BITS(g, part, look, wide), BLUE_BITS(g, part, next, wide));
	same_part(s, b, l, ALPHA, WHOLE_COLORS, wide, ALPHA_BITS(g, part, look, wide), ALPHA_BITS(g, part, next, wide));
}

/* COLORS_AND_CACHE: the word for these bits says which codeword they begin with, and maybe the next one. */
#define GREEN_WORD(b, l, wide, next) WORD_AT((b)->tables + (l)->tables, (uint32_t) (next) & ((1u << (wide)) - 1))
/* Proof: z3; choose */
static void
places_known(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(COLORS_AND_CACHE, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(COLORS_AND_CACHE, wide, s->green_room)))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(choose(any_green, next & ((1u << wide) - 1)))
	writes()
	gives(GREEN_RIGHT(GREEN_AFTER(l->group, next, wide), GREEN_AFTER(l->group, NEXT_AFTER(l->group, next, wide), wide), WORD_AT(b->tables + l->tables, next & ((1u << wide) - 1)), wide))
)
{
	const uint32_t look = next & ((1u << wide) - 1);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, look, next);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, NEXT_AFTER(l->group, look, wide), NEXT_AFTER(l->group, next, wide));
}

/* And the one for red, blue and alpha */
#define OTHERS_LOOKED(w, bits, R, B, A) ((w) == OTHERS_LONG || (((R) & 15) != TOO_LONG && ((B) & 15) != TOO_LONG && ((A) & 15) != TOO_LONG && ALL_SIZES(RED, 0, R, B, A) <= (uint32_t) (bits) && \
	(!(BYTE_CODE(R) && BYTE_CODE(B) && BYTE_CODE(A)) || (w) == ((A) >> 4 << 24 | (R) >> 4 << 16 | (B) >> 4 | ALL_SIZES(RED, 0, R, B, A) << 8))))
/* Proof: z3; choose */
static void
others_known(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(COLORS_AND_CACHE, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(COLORS_AND_CACHE, wide, s->green_room)))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(choose(any_red, next & ((1u << wide) - 1)) && choose(any_blue, BLUE_BITS(l->group, RED, next & ((1u << wide) - 1), wide)))
	needs(choose(any_alpha, ALPHA_BITS(l->group, RED, next & ((1u << wide) - 1), wide)))
	writes()
	gives(OTHERS_LOOKED(WORD_AT(b->tables + l->tables + (4u << wide), next & ((1u << wide) - 1)), wide, \
		RED_CODE(l->group, RED, next, wide), BLUE_CODE(l->group, RED, next, wide), ALPHA_CODE(l->group, RED, next, wide)))
	gives(WORD_AT(b->tables + l->tables + (4u << wide), next & ((1u << wide) - 1)) == OTHERS_LONG || \
		(WORD_AT(b->tables + l->tables + (4u << wide), next & ((1u << wide) - 1)) >> 8 & 255) <= (uint32_t) wide)
)
{
	const uint32_t look = next & ((1u << wide) - 1), g = l->group;
	same_part(s, b, l, RED, COLORS_AND_CACHE, wide, look, next);
	same_part(s, b, l, BLUE, COLORS_AND_CACHE, wide, BLUE_BITS(g, RED, look, wide), BLUE_BITS(g, RED, next, wide));
	same_part(s, b, l, ALPHA, COLORS_AND_CACHE, wide, ALPHA_BITS(g, RED, look, wide), ALPHA_BITS(g, RED, next, wide));
}

/* And the one for a distance, with its extra bits */
#define FAR_CODE(g, next) ENTRY_AT(g, DISTANCE, next, DISTANCE_BITS)
/* Proof: z3; choose */
static void
distance_known(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(COLORS_AND_CACHE, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(COLORS_AND_CACHE, wide, s->green_room)))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(choose(any_green, next & ((1u << DISTANCE_BITS) - 1)))
	writes()
	gives(DISTANCE_IS(next, FAR_CODE(l->group, next), WORD_AT(b->tables + l->tables + (8u << wide), next & ((1u << DISTANCE_BITS) - 1)), \
		(uint32_t) DISTANCE_OF(NUMBER_IN(next, FAR_CODE(l->group, next)), s->w)))
	/* It uses so many bits at most, together with the extra bits. */
	gives(FIELD(WORD_AT(b->tables + l->tables + (8u << wide), next & ((1u << DISTANCE_BITS) - 1)), 0, 5) == DISTANCE_LONG || \
		FIELD(WORD_AT(b->tables + l->tables + (8u << wide), next & ((1u << DISTANCE_BITS) - 1)), 0, 5) + \
		FIELD(WORD_AT(b->tables + l->tables + (8u << wide), next & ((1u << DISTANCE_BITS) - 1)), MORE_BITS, 5) <= DISTANCE_BITS + 18)
)
{
	same_part(s, b, l, DISTANCE, COLORS_AND_CACHE, wide, next & ((1u << DISTANCE_BITS) - 1), next);
}

#include "proofs/memory/vp8l-loops.h"
#include "proofs/memory/vp8l-caches.h"
#include "proofs/memory/vp8l-green.h"
#include "proofs/memory/vp8l-whole.h"

#define LOOKED_VALUE(tables, style, wide, place) VALUE_THERE(tables, wide, PARTS(style), 0, place)
/* A look-up at this place finds the codewords that the next bits begin with. So it takes no more bits than it looked at. */
/* Proof: z3; closed-tables; cases FOR_PAIRS:3 */
static void
check_look(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t place, uint64_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && place < PARTS(style) << wide && (tables_lost || LOW_BITS(place, next, wide)) && PLACE_SAYS(s, b, l, style, wide))
	writes()
	gives(tables_lost || (b->tables + l->tables)[place] == SPECIAL || ((b->tables + l->tables)[place] & (SPECIAL | 15)) <= (uint32_t) wide)
)
{
	if (tables_lost)
		return;
	if (ONE_BYTE(style))
		pixels_known(s, b, l, style, wide, next);
	else
		colors_known(s, b, l, wide, place >> wide, next);
}

/* A special entry has the one that find_entry() gives for these bits, or says that the codeword is longer. */
/* Proof: z3; closed-tables; cases FOR_PAIRS:3 */
static void
special_known(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t place, uint64_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && place < PARTS(style) << wide && (tables_lost || LOW_BITS(place, next, wide)) && PLACE_SAYS(s, b, l, style, wide))
	writes()
	gives(tables_lost || !((b->tables + l->tables)[place] & SPECIAL) || (LOOKED_VALUE(b->tables + l->tables, style, wide, place) & 15) == TOO_LONG || \
		LOOKED_VALUE(b->tables + l->tables, style, wide, place) == CODEWORD(CODE_OF(l->group, place >> wide), next))
)
{
	if (tables_lost)
		return;
	if (ONE_BYTE(style))
		pixels_known(s, b, l, style, wide, next);
	else
		colors_known(s, b, l, wide, place >> wide, next);
}

/* The place of the value for an entry */
static void
check_value(const uint8_t *tables, uint32_t place, uint32_t entries, Style style, int wide)
PROMISE(
	needs(LOOP_RIGHT(style, wide) && style != COLORS_AND_CACHE && entries == PAIRS_OF(style) << wide && object(tables, LOOP_TABLES_SIZE(style, wide)) && place < PARTS(style) << wide)
	writes()
)
{
	__CPROVER_assert(value_for(tables, tables + place, entries) == LOOKED_VALUE(tables, style, wide, place), "the value belongs to the entry");
}

/* The same for places in the cache */
/* Proof: z3; closed-tables */
static void
check_places(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(COLORS_AND_CACHE, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(COLORS_AND_CACHE, wide, s->green_room)))
	needs(s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	writes()
	gives(tables_lost || (GREEN_WORD(b, l, wide, next) & 63) <= (uint32_t) wide || GREEN_WORD(b, l, wide, next) == STOP)
	gives(tables_lost || (GREEN_WORD(b, l, wide, next) & (STOP | COPY)) != (STOP | COPY) || (GREEN_WORD(b, l, wide, next) >> EXTRA_BITS & 31) <= 10)
)
{
	if (tables_lost)
		return;
	places_known(s, b, l, wide, next);
	const uint32_t first = GREEN_AFTER(l->group, next, wide), g = l->group;
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, next, next);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, NEXT_AFTER(g, next, wide), NEXT_AFTER(g, next, wide));
	__CPROVER_assert(KNOWN_SYMBOL(first) && KNOWN_SYMBOL(GREEN_AFTER(g, NEXT_AFTER(g, next, wide), wide)), "no code has other symbols");
}
#else
#define check_entry(s, b, l, part, style, wide, next, entry) ((void) 0)
#define check_places(s, b, l, wide, next) ((void) 0)
#endif

#define LOOK_UP_CHANGES(l) (l)->at, (l)->out, (l)->part, (l)->place, (l)->entry, (l)->steps, (l)->looked
/* Read what look-ups know, until the segment ends or something else comes. */
/* Proof: closed-tables; separate; cases FOR_PAIRS:3; parts 3; batch 12 */
INLINE int
look_up_symbols(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && l->out < l->stop)
	needs(!FOLLOWS || style != WHOLE_COLORS || (l->stop % 4 == 0 && l->part == (l->out & 3)))
	needs(LOOP_FOLLOWED(s, b, l, style, l->at, l->out))
	writes(LOOK_UP_CHANGES(l), whole(b->pixels), STEPS_CHANGE)
	gives(returned == FINISHED || returned == DAMAGED || (returned == OUT_OF_BITS && l->at > s->limit))
	gives(returned != FINISHED || (PLACE_RIGHT(l, s, style) && l->steps < before(l->steps) && l->place < PARTS(style) << wide))
	gives(returned == FINISHED || (l->out >= BYTES_KEPT(style, s->out) && l->out < l->until))
	gives(returned != FINISHED || l->at <= s->limit + FOUR_LOOK_UPS)
	gives(returned != FINISHED ? returned == DAMAGED || LOOP_FOLLOWED(s, b, l, style, l->at, l->out) : l->at >= (LOOKED_TOO_FAR(l, style) ? l->entry & 15 : 0) && LOOKS_FOLLOWED(s, b, l, style, wide))
	/* The next look-up is for the bits there. If the segment isn't complete, it's the last one, and found something else or an unwritten place. */
	gives(returned != FINISHED || tables_lost || LOW_BITS(l->place, bits_at(b->data, l->at), wide))
	gives(returned != FINISHED || l->out >= l->stop || (l->entry == (b->tables + l->tables)[l->place] && (CACHED(style) || l->entry & SPECIAL)))
	gives(OLD_KEPT(l, s, b, style) && l->out >= BYTES_KEPT(style, l->noted))
	gives(returned != FINISHED || l->out <= l->stop || style == WHOLE_COLORS || \
		(l->entry >> 5 <= l->out - l->noted && l->out - l->stop < 28 && l->entry <= 255 && l->at >= (l->entry & 15)))
	gives(returned != FINISHED || l->out <= l->stop + (style == WHOLE_COLORS ? 7 : 28))
	gives(returned != FINISHED || !FOLLOWS || style != WHOLE_COLORS || (l->out <= l->stop &&
		(l->place >> wide) == (l->out & 3) && (l->out < l->stop || l->part == GREEN)))
)
{
	const int cached = CACHED(style);
	const uint32_t entries = PAIRS_OF(style) << wide, limit = s->limit;
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables, *const stop = b->pixels + l->stop;
	uint8_t *const pixels = b->pixels, *to = pixels + l->out;
	const uint32_t *const cache = b->cache;
	uint32_t at = l->at, left = l->steps, entry = 0;
	const uint8_t *place;
	int status = FINISHED;
	uint64_t bits = bits_at(data, at);
	/* Each look-up finds the codewords that the next bits begin with. The proof knows them as those behind the first `used` of `loaded`. */
#ifdef CBMC
	uint64_t loaded = bits;
	uint32_t used = 0, start = at, first_look = l->out;
	Looks looks = { .count = 0 };
#define CHECK_LOOK() check_look(s, b, l, style, wide, moved(place, tables), bits); \
	check_value(tables, moved(place, tables), entries, style, wide);
#define SKIP_BITS(n) if (!tables_lost) { \
		shift_on(loaded, used, bits, n); \
		used += n; \
	}
#define FOLLOW_BITS() if (!tables_lost) \
		place_follows(data, DATA_SIZE(s), start, loaded, used, at, moved(place, tables), wide);
/* The program takes the pixels of the look-ups, unless some belong to the next segment. A proof about a single style leaves this out for the others. */
#if defined FOR_PAIRS && FOR_PAIRS == 0
#define LOOK_TELLS 0
#else
#define LOOK_TELLS (style != WHOLE_COLORS)
#endif
/* Whole colors can start partway through a pixel. Follow the codewords
 * of the lookup at the same time as its unaligned store. */
#define store32(to_, value_) do { \
		if (FOLLOWS && style == WHOLE_COLORS) \
			whole_put(s, b, l, wide, data, start, loaded, used, entry, value_, moved(to_, pixels)); \
		else \
			store32(to_, value_); \
	} while (0)
#define FOLLOW_LOOKS(n) if (LOOK_TELLS && FOLLOWS) { \
		if (cached) \
			green_sequence(s, b, l, wide, data, start, loaded, &looks, n, first_look); \
		else \
			loop_looks(s, b, l, style, wide, data, start, loaded, &looks, n); \
	}
#define NOTE_LOOK(value_) if (LOOK_TELLS) { \
		uint32_t *const its_entry = &looks.entry[looks.count], *const its_value = &looks.value[looks.count]; \
		*its_entry = entry; \
		*its_value = value_; \
		looks.count++; \
	}
#else
#define NOTE_LOOK(value_)
#define CHECK_LOOK()
#define SKIP_BITS(n)
#define FOLLOW_BITS()
#endif
	/* The offset is ready before the bits are, so it comes first. */
#define LOOK(offset, next) { \
		const uint8_t *table_ = tables + (offset); \
		IN_ORDER(table_); \
		place = table_ + ((uint32_t) (next) & ((1u << wide) - 1)); \
	}
#define PUT() { \
		CHECK_LOOK() \
		entry = any_at(place); \
		if (entry & SPECIAL) \
			break; \
		const uint32_t value_ = value_for(tables, place, entries), size_ = entry & 15; \
		if (cached) { \
			/* There are always three colors, but those from the place 0 don't count. */ \
			const uint32_t a_ = any_at(&cache[value_ & 2047]), b_ = any_at(&cache[value_ >> 11 & 2047]), c_ = any_at(&cache[value_ >> 22]); \
			if (a_ == UNWRITTEN || b_ == UNWRITTEN || c_ == UNWRITTEN) \
				break; \
			*to = a_ >> 8; \
			*(to + 1) = b_ >> 8; \
			*(to + 2) = c_ >> 8; \
		} \
		else \
			store32(to, value_); \
		NOTE_LOOK(value_) \
		if (style == WHOLE_COLORS) { \
			to = start_of(to, pixels); \
			to += entry >> 5; \
			LOOK((entry >> 5 & 3) << wide, bits >> size_) \
		} \
		else { \
			to += entry >> 5; \
			LOOK(0, bits >> size_) \
		} \
		SKIP_BITS(size_) \
		bits >>= size_; \
		at += size_; \
		if (to >= stop) \
			break; \
	}
	LOOK(l->part << wide, bits)
	for (;;)
	LOOP(
		writes(at, to, bits, place, entry, left, status, loaded, used, start, first_look, looks, whole(pixels), STEPS_CHANGE)
		/* fresh can precede this lap. The distance wraps at the width of l->out. */
		keeps(LOOP_FOLLOWED(s, b, l, style, at, (uint32_t) moved(to, pixels)))
		keeps(at <= limit + MOST_BITS && left >= 1 && left <= entered(left) && status == FINISHED)
		keeps(together(to, pixels) && moved(to, pixels) >= BYTES_KEPT(style, l->noted) && moved(to, pixels) < l->stop)
		keeps(STAYS_KNOWN(s, pixels, style, l->noted, moved(to, pixels)))
		keeps(together(place, tables) && moved(place, tables) < PARTS(style) << wide)
		keeps(!FOLLOWS || style != WHOLE_COLORS || (moved(place, tables) >> wide) == (moved(to, pixels) & 3))
		keeps(tables_lost || LOW_BITS(moved(place, tables), FILE_BITS(data, at), wide))
		lessens(left)
	)
	{
		remember(to, pixels);
		remember(place, tables);
		only_proof(looks.count = 0;)
		if (at > limit || !--left) {
			status = at > limit ? OUT_OF_BITS : DAMAGED;
			break;
		}
		bits = bits_at(data, at);
#ifdef CBMC
		loaded = bits;
		used = 0;
		start = at;
		first_look = moved(to, pixels);
#endif
		PUT() PUT() PUT() PUT()
		FOLLOW_BITS()
		only_proof(FOLLOW_LOOKS(4))
	}
#ifdef CBMC
	if (status == FINISHED) {
		FOLLOW_BITS()
		FOLLOW_LOOKS(looks.count - (moved(to, pixels) > l->stop))
	}
	if (FOLLOWS && moved(to, pixels) > l->stop) {
		const uint32_t before_ = used - (entry & 15);
		bits_follow(data, DATA_SIZE(s), start, loaded, LOADED_BITS, before_);
		l->looked = loaded >> before_;
	}
#endif
#undef PUT
#undef CHECK_LOOK
#undef SKIP_BITS
#undef FOLLOW_BITS
#undef FOLLOW_LOOKS
#undef NOTE_LOOK
#undef LOOK_TELLS
#undef store32
#undef LOOK
	l->at = at;
	l->out = to - pixels;
	l->part = 0;
	l->place = place - tables;
	l->entry = entry;
	l->steps = left;
	return status;
}

/* The last look-up also gave pixels of the next segment. Read those which belong to this
 * one again, one after the other. */
/* Proof: closed-tables; separate; batch 48 */
INLINE void
finish_segment(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(OLD_KEPT(l, s, b, style) && ONE_BYTE(style) && l->out > l->stop && l->entry <= 255 && l->at <= s->limit + FOUR_LOOK_UPS && l->at >= (l->entry & 15))
	needs(l->entry >> 5 <= l->out - l->noted && LOOKS_FOLLOWED(s, b, l, style, wide))
	writes(l->at, l->out, whole(b->pixels), STEPS_CHANGE)
	gives(LOOP_FOLLOWED(s, b, l, style, l->at, l->out))
	gives(OLD_KEPT(l, s, b, style) && l->out >= l->noted)
	gives(l->at <= s->limit + MOST_BITS && l->out >= s->out && l->out >= l->stop && l->out <= s->end + 28)
)
{
	const uint32_t stop = l->stop, first = l->out - (l->entry >> 5);
	const uint8_t *const data = b->data;
	const uint16_t *const greens = codes_of(b, l, style, wide) + places[GREEN];
	uint32_t at = l->at - (l->entry & 15), out = first;
#ifdef CBMC
	const uint32_t from = at;
	LookEnds ends;
	if (FOLLOWS) {
		const uint32_t value = VALUE_THERE(b->tables + l->tables, wide, 1u, 0, l->looked & ((1u << wide) - 1));
		if (CACHED(style))
			green_hits(s, b, l, wide, from, l->looked, l->entry, value, &ends);
		else
			greens_there(s, b, l, style, wide, from, l->looked, l->entry, value, &ends);
	}
	const uint32_t behind = ends.first;
#endif
	for (; out < stop; out++)
	LOOP(
		writes(out, at, whole(b->pixels), STEPS_CHANGE)
		keeps(LOOP_FOLLOWED(s, b, l, style, at, out) && (!FOLLOWS || out > first + 1 || at == (out == first ? from : behind)) && (!entered(steps.wrong) || steps.wrong))
		keeps(out >= first && out <= first + 7 && (out == first || out <= stop) && at <= s->limit + FOUR_LOOK_UPS + 15 * (out - first))
		keeps(STAYS_KNOWN(s, b->pixels, style, l->noted, stop))
		lessens(stop - out)
	)
	{
		const uint32_t entry = find_entry(greens, s->green_room, bits_at(data, at)), symbol = entry >> 4;
		check_entry(s, b, l, GREEN, style, wide, bits_at(data, at), entry);
		uint8_t *const to = b->pixels + out;
		*to = CACHED(style) ? any_at(&b->cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]) >> 8 : symbol;
#ifdef CBMC
		if (FOLLOWS) {
			if (CACHED(style))
				green_take(s, b, l, l->fresh, out, at, symbol - LITERALS - LENGTHS + 1, at + (entry & 15));
			else
				loop_pixel(s, b, l, style, wide, at, symbol, at + (entry & 15));
		}
#endif
		at += entry & 15;
	}
	l->at = at;
	l->out = out;
}

/* In promises: a copy as each valid file has it. Its source begins at the first pixel or later. If that one isn't in the
 * memory in front of the copy, there was a lap. Then more pixels than the longest copy were kept, so it ends in front of them. */
#define COPY_KNOWN(out, count, distance, lap) ((distance) >= 1 && ((distance) <= (out) || ((count) <= (out) && (distance) < (lap))))
/* Each byte is the one that is `distance` in front of it. Behind a lap, that one is still at its old place. */
/* Four colors of the cache, whose places in bytes have 16 bits each */
INLINE vec
four_places(const uint32_t *colors, uint64_t at)
{
	const uint8_t *const first = (const uint8_t *) colors;
	const uint32_t low = at, high = at >> 32;
	const vec a = wasm_v128_load32_zero(first + (low & 0xffff)), b = wasm_v128_load32_lane(first + (low >> 16), a, 1);
	return wasm_v128_load32_lane(first + (high >> 16), wasm_v128_load32_lane(first + (high & 0xffff), b, 2), 3);
}

#ifdef FOR_LANE
#define THIS_LANE (any_lane == FOR_LANE)
#else
#define THIS_LANE (any_lane >= 0 && any_lane < 16)
#endif
/* Which of 16 colors aren't in the cache? */
/* Proof: values; cases FOR_LANE:16 */
INLINE uint32_t
missing_colors(const uint32_t *cache, vec a, vec b, vec c, vec d, int shift)
PROMISE(
	needs(object(cache, 4 * CACHE_ENTRIES) && shift >= 32 - MOST_CACHE_BITS && shift < 32)
	writes()
	gives(returned <= 0xffff)
	gives(!THIS_LANE || COLORS_HIT(cache, a, b, c, d, shift, returned))
)
{
	const vec factor = SPLAT32(0x1e35a7bd), most = SPLAT32(4 * 2047);
#define PLACE_FOR(v) wasm_v128_and(wasm_u32x4_shr(wasm_i32x4_mul(v, factor), shift - 2), most)
	const vec ab = wasm_u16x8_narrow_i32x4(PLACE_FOR(a), PLACE_FOR(b)), cd = wasm_u16x8_narrow_i32x4(PLACE_FOR(c), PLACE_FOR(d));
#undef PLACE_FOR
	const vec e = wasm_i32x4_eq(a, four_places(cache + 1, wasm_i64x2_extract_lane(ab, 0))), f = wasm_i32x4_eq(b, four_places(cache + 1, wasm_i64x2_extract_lane(ab, 1)));
	const vec g = wasm_i32x4_eq(c, four_places(cache + 1, wasm_i64x2_extract_lane(cd, 0))), h = wasm_i32x4_eq(d, four_places(cache + 1, wasm_i64x2_extract_lane(cd, 1)));
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(e, f), wasm_i16x8_narrow_i32x4(g, h))) ^ 0xffff;
}

/* copy_part() and remember_copy() in one loop, for pixels with four bytes that come from at least 64 bytes before. Most of
 * them are the same as the one on their left, and almost all others are still in the cache. The loops are faster if this isn't a
 * part of them. In proofs, the program takes the pixels at the same time, and `here` is any byte of any pixel. */
/* Proof: closed-tables; values; separate; parts 3 */
STEP uint32_t
copy_and_remember(uint32_t *cache, uint8_t *pixels, uint32_t out, uint32_t from, uint32_t count, uint32_t distance, uint32_t before_, int shift, uint32_t room PLACES only_proof(, const Symbols *s))
PROMISE(
	needs(out >= 4 && out <= 1 << 28 && from <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && distance > out - before_)
	needs(room <= 1 << 29 && (out > from ? out : from) + count + 64 <= room && object(pixels, room))
	needs(object(cache, 4 * CACHE_ENTRIES) && shift >= 32 - MOST_CACHE_BITS && shift < 32)
	needs(object(s, sizeof(Symbols)) && shift == s->cache_shift && s->gone <= 1 << 30 && room == PIXELS_ROOM(s) + BYTES_BEHIND && out % 4 == 0 && count % 4 == 0 && distance >= 64 && out + count <= 1 << 28)
	needs(from == (distance > out ? out + s->lap - distance : out - distance) && here == OLD_PLACE(COLORS_AND_CACHE, s->gone))
	needs(!FOLLOWS || (distance % 4 == 0 && before_ % 4 == 0 && COPY_NUMBERS(s, COLORS_AND_CACHE, out, count / 4, distance / 4) && STAYS_KNOWN(s, pixels, COLORS_AND_CACHE, out, out) && NOTED_SAME(s, COLORS_AND_CACHE, out)))
	needs(!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, 0, count / 4, distance / 4) && steps.cache_bits == HASH_BITS(s) && steps.all <= 1 << 28 && CACHE_FITS(s, COLORS_AND_CACHE, cache, before_, out)))
	writes(whole(pixels), whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
	gives(STEPS_KEPT && steps.at == before(steps.at) && (returned == before_ || (returned >= out && returned < out + count && (!FOLLOWS || returned % 4 == 0))))
	gives(!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, count / 4, count / 4, distance / 4) && COPY_CACHED(s, cache, pixels, COLORS_AND_CACHE, returned, out, count / 4)))
	gives(STAYS_BEFORE(before, pixels, pixel, out) && STAYS_BEFORE(before, pixels, source, out))
	gives((from <= out && out - from < 64) || COPIED(before, pixels, out, from, count))
	gives(BOTH_STAY(before, pixels, out, out + count + 63, room))
)
{
	const uint32_t most = distance - (out - before_), end = count < most ? count : most;
#define TAKEN(byte) (!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, (byte) / 4, count / 4, distance / 4) && steps.cache_bits == HASH_BITS(s) && steps.all <= 1 << 28 && \
	NEW_BYTES(s, pixels, out, out + (byte)) && CACHE_FITS(s, COLORS_AND_CACHE, cache, fresh, out + (byte))))
	const uint8_t *const source = pixels + from;
	uint8_t *const to = pixels + out;
	uint32_t fresh = before_, i = 0;
	/* Nothing is known about the first one. */
	vec left = wasm_v128_not(wasm_v128_load32_splat(source));
	do
	LOOP(
		writes(i, left, fresh, whole(pixels), whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
		keeps(i < end && i % 64 == 0 && STEPS_ENTERED && TAKEN(i))
		keeps(i ? LEFT_THERE(pixels, out + i, left) : BYTE_OF(left, 12) == (uint8_t) ~pixels[from])
		keeps(fresh == before_ || (fresh >= out && fresh < out + i && (!FOLLOWS || fresh % 4 == 0)))
		keeps(STAYS_BEFORE(entered, pixels, pixel, out) && STAYS_BEFORE(entered, pixels, source, out))
		keeps(any_source < 0 || (uint32_t) any_source < out + i || (uint32_t) any_source >= (out > from ? out : from) + count + 63 || pixels[any_source] == entered(pixels[any_source]))
		keeps((from <= out && out - from < 64) || COPIED(entered, pixels, out, from, i))
		keeps(BOTH_STAY(entered, pixels, out, out + count + 63, room))
		lessens(count + 64 - i)
	)
	{
		const vec va = load_vector(pixels, source, i, 0, room), vb = load_vector(pixels, source, i, 16, room);
		const vec vc = load_vector(pixels, source, i, 32, room), vd = load_vector(pixels, source, i, 48, room);
#ifdef CBMC
		const uint32_t next = end - i < 64 ? end : i + 64;
		if (!i)
			first_differs(pixels, room, from, left, va);
#endif
		store_vector(pixels, to, i, 0, va, room THESE_PLACES);
		store_vector(pixels, to, i, 16, vb, room THESE_PLACES);
		store_vector(pixels, to, i, 32, vc, room THESE_PLACES);
		store_vector(pixels, to, i, 48, vd, room THESE_PLACES);
#define AS_LEFT(left, v) wasm_i32x4_eq(v, wasm_i32x4_shuffle(left, v, 3, 4, 5, 6))
		const vec same = wasm_v128_and(wasm_v128_and(AS_LEFT(left, va), AS_LEFT(va, vb)), wasm_v128_and(AS_LEFT(vb, vc), AS_LEFT(vc, vd)));
#undef AS_LEFT
#ifdef CBMC
		if (FOLLOWS) {
			new_known(s, pixels, out, out + i);
			if (wasm_i8x16_all_true(same)) {
				lanes_same(s, pixels, room, out + i, left, va, vb, vc, vd);
				loop_same_run(s, cache, pixels, COLORS_AND_CACHE, fresh, out, next / 4, count / 4, distance / 4, i / 4, 0, i / 4, next / 4);
			}
		}
#endif
		left = vd;
		if (!wasm_i8x16_all_true(same)) {
			const uint32_t more = (end - i) / 4, inside = more < 16 ? (1u << more) - 1 : 0xffff;
			const uint32_t bad = missing_colors(cache, va, vb, vc, vd, shift) & inside;
			only_proof(const uint32_t good = bad ? i / 4 + __builtin_ctz(bad) : next / 4;)
			only_proof(loop_hit_run(s, cache, pixels, fresh, out, next / 4, count / 4, distance / 4, i / 4, bad, good, va, vb, vc, vd);)
			/* A color that replaces another one can make a later one of these 16 missing, too. */
			if (bad)
				fresh = remember_some(cache, pixels, out + i, inside & -(bad & -bad), out + end, fresh, 0, shift, 0 only_proof(, s, COLORS_AND_CACHE, out, good, next / 4, count / 4, distance / 4, room));
		}
		i += 64;
	} while (i < end);
	if (i < count)
		copy_part(pixels, out + i, from + i, count - i, room THESE_PLACES);
#ifdef CBMC
	if (FOLLOWS) {
		new_known(s, pixels, out, out + end);
		if (fresh == before_)
			loop_recent_run(s, cache, pixels, COLORS_AND_CACHE, fresh, out, count / 4, distance / 4, end / 4);
	}
#endif
	if (fresh != before_)
		for (i = end; i < count; i += 64)
		LOOP(
			writes(i, fresh, whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
			keeps(i >= end && i < count + 64 && (!FOLLOWS || i % 4 == 0) && STEPS_ENTERED && fresh >= out && fresh < out + (i < count ? i : count) && (!FOLLOWS || fresh % 4 == 0))
			keeps(!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, (i < count ? i : count) / 4, count / 4, distance / 4) && COPY_CACHED(s, cache, pixels, COLORS_AND_CACHE, fresh, out, (i < count ? i : count) / 4)))
			lessens(count + 64 - i)
		)
		{
			fresh = remember_some(cache, pixels, out + i, color_changes(to + i only_proof(, pixels, out + i, s, room)), out + count, fresh, 0, shift, 0 only_proof(, s, COLORS_AND_CACHE, out, i / 4, count / 4, count / 4, distance / 4, room));
		}
#undef TAKEN
	return fresh;
}

/* Copy so many bytes, and put their colors into the cache. Returns the new l->fresh. */
INLINE uint32_t
copy_bytes(const Symbols *s, uint8_t *pixels, uint32_t *cache, uint32_t out, uint32_t from, uint32_t count, uint32_t distance, uint32_t fresh, Style style PLACES)
{
	const uint32_t room = PIXELS_ROOM(s) + BYTES_BEHIND;
	const int unsure = CACHED(style) && distance > out - fresh;
	if (style == COLORS_AND_CACHE && unsure && distance >= 64)
		return copy_and_remember(cache, pixels, out, from, count, distance, fresh, s->cache_shift, room THESE_PLACES only_proof(, s));
	if (distance >= 16)
		copy_part(pixels, out, from, count, room THESE_PLACES);
	else
		repeat_part(pixels, out, from, count, distance, room THESE_PLACES);
	only_proof(if (CACHED(style) && !unsure) loop_recent_run(s, cache, pixels, style, fresh, out, count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style), 0);)
	return unsure ? remember_copy(s, cache, pixels, out, count, distance, fresh, ONE_BYTE(style) only_proof(, style, room)) : fresh;
}

/* ---- Repeated rows ---- */

void
note_repeated_rows(Repeats *r)
{
	for (uint32_t i = 0; i < 16; i++)
	COUNTS(i, 16, r->rows)
	{
		const uint32_t start = r->first + i * r->size;
		if (start + r->size > r->to)
			break;
		r->rows |= (uint32_t) (start >= r->from) << i;
	}
}

/* Each of these pixels is a copy of the one above it, or all of them are copies of a single one. */
INLINE void
note_repeats(Repeats *r, uint32_t out, uint32_t count, uint32_t distance)
{
	const uint32_t from = distance == r->size ? out : out - distance + r->size;
	if (from >= out + count)
		return;
	if (from > r->to)
		r->from = from;
	r->to = out + count;
	note_repeated_rows(r);
}

/* The same as copy_bytes(), for such pixels. This is a function of its own to keep the loops short. */
STEP uint32_t
copy_repeats(const Symbols *s, uint8_t *pixels, uint32_t *cache, Repeats *repeats, uint32_t out, uint32_t from, uint32_t count, uint32_t distance, uint32_t fresh, Style style PLACES)
{
	note_repeats(repeats, out, count, distance);
	return copy_bytes(s, pixels, cache, out, from, count, distance, fresh, style THESE_PLACES);
}

#define PUT_RIGHT(old, pixels, out, count, distance, lap) (any_pixel < 0 || any_source < 0 || (uint32_t) any_pixel < (out) || (uint32_t) any_pixel - (out) >= (count) || \
	((distance) <= (out) ? (uint32_t) any_source != (uint32_t) any_pixel - (distance) || (pixels)[any_pixel] == (pixels)[any_source] : \
		(uint32_t) any_source != (uint32_t) any_pixel + ((lap) - (distance)) || (pixels)[any_pixel] == old((pixels)[any_source])))
/* Put a copy at l->out, if there is one with these numbers of bytes. In proofs, the program takes its pixels here if there is a cache. */
/* Proof: closed-tables; any-loads; separate; cases FOR_STYLE:4; batch 48 */
INLINE int
put_copy(const Symbols *s, const Buffers *b, Place *l, uint32_t count, uint32_t distance, Style style)
PROMISE(
	needs(object(s, sizeof(Symbols)) && SYMBOLS_RIGHT(s, style) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)))
	needs(object(b->pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && object(b->repeats, sizeof(Repeats)) && l->stop <= l->until && l->until <= s->end)
	needs(CACHED(style) ? object(b->cache, 4 * CACHE_ENTRIES) : missing(b->cache))
	needs(!CACHED(style) || (s->cache_shift >= 32 - MOST_CACHE_BITS && s->cache_shift < 32))
	needs(l->out < l->stop && l->out >= BYTES_KEPT(style, l->noted) && l->noted >= BYTES_KEPT(style, s->out))
	needs(STAYS_KNOWN(s, b->pixels, style, l->noted, l->out))
	needs(THIS_STYLE(style) && style > SIMPLE && style <= GREEN_AND_CACHE && (style != COLORS_AND_CACHE || (l->out % 4 == 0 && count % 4 == 0)))
	needs(!FOLLOWS || !CACHED(style) || (l->noted == l->out && count % PIXEL_SIZE(style) == 0 && count / PIXEL_SIZE(style) <= LONGEST_COPY && distance % PIXEL_SIZE(style) == 0 && distance >= 1 && distance / PIXEL_SIZE(style) <= FARTHEST && \
		steps.cache_bits == HASH_BITS(s) && steps.all <= 1 << 28 && COPY_AT(s, style, l->out, 0, count / PIXEL_SIZE(style), distance / PIXEL_SIZE(style)) && distance / PIXEL_SIZE(style) <= steps.done && \
		NOTED_SAME(s, style, l->out) && CACHE_FITS(s, style, b->cache, l->fresh, l->out)))
	writes(l->out, l->fresh, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) ALSO(place_says) ALSO(place_singles); CACHED(style): whole(b->cache); 1: whole(b->pixels), *b->repeats)
	gives(returned == FINISHED || returned == DAMAGED)
	gives(STEPS_KEPT && steps.at == before(steps.at) && (CACHED(style) || STEPS_SAME))
	gives(returned == DAMAGED || !FOLLOWS || !CACHED(style) || (steps.done == s->gone + l->out / PIXEL_SIZE(style) && steps.part == STEP_GREEN && NEW_SAME(s, style, b->pixels, before(l->out), l->out) && CACHE_FITS(s, style, b->cache, l->fresh, l->out)))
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
	const uint32_t from = distance > out ? out + s->lap - distance : out - distance;
#ifdef CBMC
	const uint32_t here = OLD_PLACE(style, s->gone), behind = here + s->lap;
#endif
	if (count >= ROW_COPY * PIXEL_SIZE(style) && (distance == b->repeats->size || distance == PIXEL_SIZE(style)))
		l->fresh = copy_repeats(s, b->pixels, b->cache, b->repeats, out, from, count, distance, l->fresh, style THESE_PLACES);
	else
		l->fresh = copy_bytes(s, b->pixels, b->cache, out, from, count, distance, l->fresh, style THESE_PLACES);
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
/* Copy pixels. `symbol` is the one for their number, and l->at is behind it. In proofs, its codeword begins at the bit `begin`. */
/* Proof: closed-tables; separate; cases FOR_PAIRS:3; parts 3; batch 13 */
INLINE int
read_copy(const Symbols *s, const Buffers *b, Place *l, uint32_t symbol, Style style, int wide only_proof(, uint32_t begin))
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(THESE_PAIRS(style) && style != COLORS_AND_CACHE && l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS + 15)
	needs(!FOLLOWS || style != WHOLE_COLORS || l->out % 4 == 0)
	needs(!FOLLOWS || (LOOP_FOLLOWED(s, b, l, style, begin, l->out) && l->noted == l->out && symbol >= LITERALS && symbol < LITERALS + LENGTHS && NEAR_SAYS(s->near, PIXEL_SIZE(style), s->w)))
	needs(!FOLLOWS || (begin <= l->at && LOOP_TAKES(b->data, l->group, GREEN, begin, symbol, l->at)))
	writes(l->at, l->out, l->fresh, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) COPY_NOTE(l) ALSO(place_says) ALSO(place_singles); CACHED(style): whole(b->cache); 1: whole(b->pixels), *b->repeats)
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || (l->at <= s->limit + MOST_BITS && l->out > before(l->out) && l->out <= s->end))
	gives(returned == DAMAGED || LOOP_FOLLOWED(s, b, l, style, l->at, l->out))
	gives(returned == DAMAGED || !FOLLOWS || style != WHOLE_COLORS || l->out % 4 == 0)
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
	check_entry(s, b, l, DISTANCE, style, wide, bits, far);
	bits >>= far & 15;
	const uint32_t number = (base >> 5) + ((uint32_t) bits & ((1u << (base & 31)) - 1));
#ifdef CBMC
	l->copy.count = count;
	l->copy.distance = number;
	l->copy.size = more + (far & 15) + (base & 31);
	l->copy.entry = far;
	const uint32_t out = l->out, behind = l->at, next = behind + more, last = next + (far & 15), size = DATA_SIZE(s);
#endif
	l->at += more + (far & 15) + (base & 31);
	const uint32_t distance = number <= 128 ? any_at(&s->near[number & 127]) : (number - 120) * each;
#ifdef CBMC
	if (FOLLOWS) {
		bits_follow(b->data, size, behind, bits_at(b->data, behind), LOADED_BITS, more);
		bits_follow(b->data, size, behind, bits_at(b->data, behind), LOADED_BITS, more + (far & 15));
		if (number <= 128)
			near_there(s->near, each, s->w, number);
		loop_length(b, size, l->group, begin, symbol - LITERALS, behind, next, count);
		loop_distance(b, size, l->group, next, far >> 4, last, last + (base & 31), number, s->w, distance / each);
	}
#endif
	const int status = put_copy(s, b, l, count * each, distance, style);
#ifdef CBMC
	if (status != DAMAGED && !CACHED(style))
		loop_copy(s, b->pixels, style, out, count, distance / each);
#endif
	return status;
}

/* Read a symbol that look-ups don't know: a length, a long code, or a color for the cache. */
/* Proof: closed-tables; separate; batch 48 */
INLINE int
read_rare_symbol(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(style != COLORS_AND_CACHE && l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS && l->place < PARTS(style) << wide)
	needs(!FOLLOWS || style != WHOLE_COLORS || (l->place >> wide) == (l->out & 3))
	needs((tables_lost || LOW_BITS(l->place, bits_at(b->data, l->at), wide)) && l->entry == (b->tables + l->tables)[l->place] && (CACHED(style) || l->entry & SPECIAL))
	needs(!FOLLOWS || (LOOP_FOLLOWED(s, b, l, style, l->at, l->out) && l->noted == l->out && NEAR_SAYS(s->near, PIXEL_SIZE(style), s->w)))
	writes(l->at, l->out, l->part, l->fresh, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) COPY_NOTE(l) ALSO(place_says) ALSO(place_singles); b->cache != NULL: whole(b->cache); 1: whole(b->pixels), *b->repeats)
	gives(returned == FINISHED || returned == DAMAGED || (returned == UNUSUAL && CACHED(style)))
	gives(returned != FINISHED || !FOLLOWS || style != WHOLE_COLORS || l->part == (l->out & 3))
	gives(returned == DAMAGED || (PLACE_RIGHT(l, s, style) && STAYS_KNOWN(s, b->pixels, style, l->noted, l->out)))
	gives(returned != UNUSUAL || l->out == before(l->out))
	gives(returned == DAMAGED || LOOP_FOLLOWED(s, b, l, style, l->at, l->out))
)
{
	const int cached = CACHED(style);
	const uint32_t entries = PAIRS_OF(style) << wide, start = l->at, part = l->place >> wide;
	const uint8_t *const tables = b->tables + l->tables;
	uint8_t *const to = b->pixels + l->out;
	uint32_t *const cache = b->cache;
#ifdef CBMC
	special_known(s, b, l, style, wide, l->place, bits_at(b->data, start));
#endif
	/* Unwritten places can be behind the segment, so look at a single symbol then. */
	uint32_t entry = !cached || l->entry & SPECIAL ? value_for(tables, tables + l->place, entries) : TOO_LONG;
	if ((entry & 15) == TOO_LONG) {
		entry = find_entry(codes_of(b, l, style, wide) + places[part], part ? COLOR_ROOM : s->green_room, bits_at(b->data, start));
		check_entry(s, b, l, part, style, wide, bits_at(b->data, start), entry);
	}
#ifdef CBMC
	__CPROVER_assert(tables_lost || entry == CODEWORD(CODE_OF(l->group, part), bits_at(b->data, start)), "this is the codeword of the file");
	if (FOLLOWS)
		same_part(s, b, l, part, style, wide, bits_at(b->data, start), bits_at(b->data, start));
#endif
	const uint32_t symbol = entry >> 4;
	l->part = 0;
	if (symbol >= LITERALS && (!cached || symbol < LITERALS + LENGTHS)) {
		l->at = start + (entry & 15);
		return read_copy(s, b, l, symbol, style, wide only_proof(, start));
	}
	if (cached) {
		const uint32_t color = symbol < LITERALS ? symbol << 8 | s->constant : any_at(&cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]);
		if (color == UNWRITTEN)
			return UNUSUAL;
#ifdef CBMC
		if (FOLLOWS) {
			const uint32_t end = start + (entry & 15);
			if (symbol < LITERALS)
				green_literal(s, b, l, wide, start, symbol, end, color);
			else
				green_take(s, b, l, l->fresh, l->out, start, symbol - LITERALS - LENGTHS + 1, end);
		}
#endif
		if (symbol < LITERALS && remember_color(cache, color, s->cache_shift only_proof(, s, style, l->fresh, l->out)))
			l->fresh = l->out;
		*to = color >> 8;
	}
	else {
		*to = symbol;
		l->part = (part + 1) & (PARTS(style) - 1);
	}
#ifdef CBMC
	if (FOLLOWS && !cached) {
		if (style == WHOLE_COLORS)
			whole_part(b, DATA_SIZE(s), l->group, start, part, WHOLE_WORD(b->pixels, l->out), start + (entry & 15));
		else
			loop_pixel(s, b, l, style, wide, start, symbol, start + (entry & 15));
	}
#endif
	l->at = start + (entry & 15);
	l->out++;
	return FINISHED;
}

/* ---- Pixels with four bytes, and a cache ---- */

/* Read up to three times one or two places in the cache, until the segment ends or something
 * else comes. Then l->entry has STOP, and l->bits is enough for three more look-ups. */
/* Proof: values; separate; z3; parts 3 */
INLINE void
look_up_places(const Symbols *s, const Buffers *b, Place *l, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit && BITS_KNOWN(b, l, BITS_FOR_ONE) && LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out))
	writes(l->at, l->out, l->entry, l->bits, whole(b->pixels), STEPS_CHANGE)
	gives(LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out))
	gives(l->at <= s->limit + FOUR_LOOK_UPS && l->out % 4 == 0 && l->out >= before(l->out) && l->out < l->stop + 8)
	gives(l->entry & STOP ? l->out < l->stop : l->out > before(l->out))
	/* These are the bits behind all of that, and the word says what comes there, or a single look-up has to. */
	gives(BITS_KNOWN(b, l, l->entry & STOP ? BITS_BEHIND_TWO : BITS_BEHIND_THREE))
	gives(tables_lost || !(l->entry & STOP) || l->entry == STOP || l->entry == GREEN_WORD(b, l, wide, l->bits))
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
#ifdef CBMC
	/* At least `known` of `bits` are those of the file from `now` on. */
	uint32_t now = at;
	int known = LOADED_BITS;
	/* All look-ups were for bits of the same load. */
	const uint64_t loaded = bits;
	uint32_t before_ = 0;
	Words words = { .count = 0 };
#define NOTE_WORD() { \
		uint32_t *const its_word = &words.word[words.count]; \
		*its_word = entry; \
		words.count++; \
		if (!tables_lost) { \
			shift_on(loaded, before_, bits, entry & 63); \
			before_ += entry & 63; \
		} \
	}
#define SKIP_BITS(n) if (!tables_lost) { \
		bits_follow(data, DATA_SIZE(s), now, bits, known, n); \
		now += (n); \
		known -= MOST_LOOP_BITS; \
	}
#define CHECK_NEXT() __CPROVER_assert(tables_lost || LOW_BITS(next, FILE_BITS(data, now), wide), "this look-up is for the bits of the file there");
#else
#define SKIP_BITS(n)
#define CHECK_NEXT()
#define NOTE_WORD()
#endif
#define LOOK_UP() { \
		CHECK_NEXT() \
		entry = load32(tables + 4 * (next & ((1u << wide) - 1))); \
		check_places(s, b, l, wide, next); \
		if (entry & STOP) \
			break; \
		const vec first_ = wasm_v128_load32_zero(&colors[entry >> FIRST_PLACE & 2047]); \
		const vec both_ = wasm_v128_load32_lane(&colors[entry >> SECOND_PLACE], first_, 1); \
		wasm_v128_store64_lane(to, both_, 0); \
		unknown = wasm_v128_or(unknown, wasm_i32x4_eq(both_, SPLAT32(UNWRITTEN))); \
		to += 4 + (entry >> 5 & 4); \
		used += entry; \
		NOTE_WORD() \
		SKIP_BITS(entry & 63) \
		bits >>= entry & 63; \
		next = bits; \
		if (to >= stop) \
			break; \
	}
	do {
		LOOK_UP() LOOK_UP() LOOK_UP()
	} while (0);
#undef LOOK_UP
#undef CHECK_NEXT
#undef NOTE_WORD
#undef SKIP_BITS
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
		only_proof(check_entry(s, b, l, GREEN, COLORS_AND_CACHE, wide, bits_at(data, at), find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[GREEN], s->green_room, bits_at(data, at)));)
		at += find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[GREEN], s->green_room, bits_at(data, at)) & 15;
		bits = bits_at(data, at);
		to -= entry >> 5 & 4;
#ifdef CBMC
		if (FOLLOWS)
			loop_words(s, b, l, wide, data, l->at, loaded, &words, 1, l->fresh, l->out, at);
#endif
	}
	else {
		at += used & 63;
#ifdef CBMC
		if (FOLLOWS)
			loop_words(s, b, l, wide, data, l->at, loaded, &words, 0, l->fresh, l->out, at);
#endif
	}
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
#ifdef CBMC
/* What copy_colors() has found for these bits: the word of the table, or the entry of a codeword that no look-up knows */
#define FAR_FOUND(s, b, l, wide, bits, far, size, more, distance) ((FAR_WORD((b)->tables + (l)->tables, wide, bits) & 31) != DISTANCE_LONG ? \
	(size) == (FAR_WORD((b)->tables + (l)->tables, wide, bits) & 31) && (more) == FAR_MORE(FAR_WORD((b)->tables + (l)->tables, wide, bits)) && \
		(distance) == (FAR_WORD((b)->tables + (l)->tables, wide, bits) >> LEAST_DISTANCE) + ((uint32_t) ((bits) >> (size)) & ((1u << (more)) - 1)) : \
	(far) == CODEWORD(CODE_OF((l)->group, DISTANCE), bits) && (far) >> 4 < DISTANCES && (size) == ((far) & 15) && (more) == EXTRA_OF((far) >> 4) && \
		(distance) == PIXELS_AWAY(s, NUMBER_FOR((far) >> 4, (bits) >> (size))))
/* The program takes both codewords of a copy. `bits` are those behind the first one, which begins at the bit `begin`, and its `extra` bits. */
/* Proof: closed-tables; separate */
static void
loop_far(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t begin, uint32_t length, uint32_t behind, uint32_t extra, uint32_t count, uint64_t bits, uint32_t far, uint32_t size, uint32_t more, uint32_t distance)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide) && NEAR_SAYS(s->near, 4u, s->w))
	needs(FOLLOWS && !tables_lost && LOOP_BITS(b, DATA_SIZE(s), begin) && s->limit <= 1u << 31 && behind <= s->limit + FOUR_LOOK_UPS + 15 && behind >= begin && behind - begin <= 15 && ((behind + 80) >> 3) + 16 <= DATA_SIZE(s))
	needs(length < LENGTHS && extra == EXTRA_OF(length) && count == LOOP_NUMBER(b->data, length, behind) && bits == bits_at(b->data, behind) >> extra)
	needs(size <= 31 && more <= 31 && FAR_FOUND(s, b, l, wide, bits, far, size, more, distance))
	needs(steps.at == bits_before + begin && steps.part == STEP_GREEN && steps.w == s->w && LOOP_TAKES(b->data, l->group, GREEN, begin, LITERALS + length, behind))
	writes(steps.at, steps.part, steps.copied, steps.count, steps.distance, steps.wrong)
	gives(STEPS_KEPT && count >= 1 && count <= LONGEST_COPY)
	gives(!FOLLOWS || (steps.at == bits_before + behind + extra + size + more && steps.done == before(steps.done) && steps.part == STEP_COPY && steps.copied == 0 && steps.count == count))
	gives(!FOLLOWS || (steps.distance == distance && distance >= 1 && distance <= FARTHEST && distance <= steps.done))
)
{
	const uint32_t data = DATA_SIZE(s), next = behind + extra, word = FAR_WORD(b->tables + l->tables, wide, bits);
	const uint64_t loaded = bits_at(b->data, behind);
	Far found;
	bits_follow(b->data, data, behind, loaded, LOADED_BITS, extra);
	if ((word & 31) != DISTANCE_LONG)
		far_there(s, b, l, wide, next, bits, word, &found);
	else {
		same_part(s, b, l, DISTANCE, COLORS_AND_CACHE, wide, bits, bits_at(b->data, next));
		bits_follow(b->data, data, behind, loaded, LOADED_BITS, extra + size);
		found.prefix = far >> 4;
		found.last = next + size;
		found.number = NUMBER_FOR(far >> 4, bits >> size);
		if (found.number <= 128)
			near_there(s->near, 4, s->w, found.number);
	}
	loop_length(b, data, l->group, begin, length, behind, next, count);
	loop_distance(b, data, l->group, next, found.prefix, found.last, next + size + more, found.number, s->w, distance);
}
#endif
/* Copy pixels. l->at is behind the codeword for their number, and the bits as well. In proofs, it begins at the bit `begin`. */
/* Proof: closed-tables; separate */
INLINE int
copy_colors(const Symbols *s, const Buffers *b, Place *l, uint32_t least, uint32_t extra, int wide only_proof(, uint32_t begin, uint32_t symbol))
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS + 15 && extra <= 31 && (tables_lost || extra <= 10))
	needs(LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, begin, l->out) && (!FOLLOWS || (l->noted == l->out && begin <= l->at && symbol >= LITERALS && symbol < LITERALS + LENGTHS && LOOP_TAKES(b->data, l->group, GREEN, begin, symbol, l->at))))
	needs(!FOLLOWS || (least == LEAST_OF(symbol - LITERALS) && extra == EXTRA_OF(symbol - LITERALS) && NEAR_SAYS(s->near, 4u, s->w)))
	writes(l->at, l->out, l->bits, l->fresh, whole(b->cache), whole(b->pixels), *b->repeats, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) COPY_NOTE(l) ALSO(place_says) ALSO(place_singles))
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out))
	gives(returned == DAMAGED || (l->at <= s->limit + MOST_BITS && l->out > before(l->out) && l->out <= s->end && l->out % 4 == 0 && BITS_KNOWN(b, l, BITS_FOR_ONE)))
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
#ifdef CBMC
	if (!tables_lost)
		bits_follow(b->data, DATA_SIZE(s), l->at, bits, LOADED_BITS, extra);
#endif
	bits >>= extra;
	const uint32_t entry = load32(tables + (8u << wide) + 4 * ((uint32_t) bits & ((1 << DISTANCE_BITS) - 1)));
	uint32_t distance = entry >> LEAST_DISTANCE, size = entry & 31, more = entry >> MORE_BITS & 31;
#ifdef CBMC
	if (!tables_lost)
		distance_known(s, b, l, wide, bits);
	const uint32_t behind = l->at;
	const uint64_t after = bits;
	uint32_t code = 0;
#endif
	if (size != DISTANCE_LONG)
		distance += (uint32_t) (bits >> size) & ((1u << more) - 1);
	else {
		const uint32_t far = find_entry(codes_of(b, l, COLORS_AND_CACHE, wide) + places[DISTANCE], DISTANCE_ROOM, bits), base = distances[far >> 4 & 63];
#ifdef CBMC
		l->copy.entry = far;
#endif
		check_entry(s, b, l, DISTANCE, COLORS_AND_CACHE, wide, bits, far);
		size = far & 15;
		more = base & 31;
		const uint32_t number = (base >> 5) + ((uint32_t) (bits >> size) & ((1u << more) - 1));
		distance = number <= 128 ? any_at(&s->near[number & 127]) / 4 : number - 120;
#ifdef CBMC
		code = far;
#endif
	}
#ifdef CBMC
	if (FOLLOWS)
		loop_far(s, b, l, wide, begin, symbol - LITERALS, behind, extra, count, after, code, size, more, distance);
	l->copy.count = count;
	l->copy.distance = distance;
	l->copy.size = size + more;
	if (!tables_lost)
		bits_follow(b->data, DATA_SIZE(s), l->at + extra, bits, LOADED_BITS - (int) extra, size + more);
#endif
	l->at += extra + size + more;
	l->bits = bits >> size >> more;
	return put_copy(s, b, l, 4 * count, 4 * distance, COLORS_AND_CACHE);
}

/* Put a color, whose green part ends at `at`. A look-up knows the other parts, and that this one has `used` bits. Or `others` is OTHERS_LONG,
 * and then the symbol can also be a place in the cache. */
/* Proof: closed-tables; separate; unwind put_color.0:4 */
INLINE int
put_color(const Symbols *s, const Buffers *b, Place *l, uint32_t at, uint32_t used, uint32_t symbol, uint32_t others, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS && BITS_KNOWN(b, l, BITS_BEHIND_TWO))
	needs(used <= 15 && at >= l->at && at <= l->at + 15)
	needs(tables_lost || others == OTHERS_LONG || (at == l->at + used && used <= (uint32_t) wide && (others >> 8 & 255) <= (uint32_t) wide))
	needs(LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out) && (!FOLLOWS || LOOP_TAKES(b->data, l->group, GREEN, l->at, symbol, at)))
	needs(!FOLLOWS || (symbol >= LITERALS + LENGTHS ? others == OTHERS_LONG && symbol < (uint32_t) ALPHABET(GREEN, s->green_room - GREEN_ROOM) : \
		symbol < LITERALS && (others == OTHERS_LONG || others == WORD_AT(b->tables + l->tables + (4u << wide), (uint32_t) (l->bits >> used) & ((1u << wide) - 1)))))
	writes(l->at, l->out, l->bits, l->fresh, whole(b->cache), whole(b->pixels), STEPS_CHANGE ALSO(green_says) ALSO(recent_says) ALSO(place_says) ALSO(place_singles))
	gives(returned == FINISHED || returned == UNUSUAL)
	gives(LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out))
	gives(PLACE_RIGHT(l, s, COLORS_AND_CACHE) && STAYS_KNOWN(s, b->pixels, COLORS_AND_CACHE, l->noted, l->out))
	gives(returned == UNUSUAL ? l->out == before(l->out) : l->out > before(l->out) && BITS_KNOWN(b, l, BITS_FOR_ONE))
)
{
	const uint8_t *const data = b->data;
	const uint16_t *const codes = codes_of(b, l, COLORS_AND_CACHE, wide);
	uint32_t *const cache = b->cache;
	const uint32_t more = others >> 8 & 255;
	uint8_t *const to = b->pixels + l->out;
	uint32_t parts = (others & ~OTHERS_LONG) | symbol << 8;
#ifdef CBMC
	const uint32_t green_end = at;
	LookEnds ends;
#endif
	if (more <= 15) {
#ifdef CBMC
		if (FOLLOWS) {
			bits_follow(data, DATA_SIZE(s), l->at, l->bits, BITS_BEHIND_TWO, used);
			others_there(s, b, l, wide, at, l->bits >> used, others, &ends);
		}
#endif
		at += more;
#ifdef CBMC
		if (!tables_lost)
			bits_follow(data, DATA_SIZE(s), l->at, l->bits, BITS_BEHIND_TWO, used + more);
#endif
		l->bits = l->bits >> used >> more;
	}
	else {
		if (symbol >= LITERALS + LENGTHS) {
			parts = any_at(&cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]);
			if (parts == UNWRITTEN)
				return UNUSUAL;
#ifdef CBMC
			if (FOLLOWS)
				loop_cached(s, b, l, COLORS_AND_CACHE, l->fresh, l->out, l->at, symbol - LITERALS - LENGTHS, at);
#endif
			store32(to, parts);
			l->at = at;
			l->bits = bits_at(data, at);
			l->out += 4;
			return FINISHED;
		}
		parts = symbol << 8;
		for (int i = RED; i <= ALPHA; i++) {
			const uint32_t next = find_entry(codes + places[i], COLOR_ROOM, bits_at(data, at));
			check_entry(s, b, l, i, COLORS_AND_CACHE, wide, bits_at(data, at), next);
			at += next & 15;
			parts |= next >> 4 << (i == RED ? 16 : i == BLUE ? 0 : 24);
#ifdef CBMC
			*(i == RED ? &ends.first : i == BLUE ? &ends.second : &ends.third) = at;
#endif
		}
		l->bits = bits_at(data, at);
	}
	const uint32_t complete = parts;
	if (complete == UNWRITTEN)
		return UNUSUAL;
#ifdef CBMC
	if (FOLLOWS)
		loop_color(s, b, l->group, l->at, complete, green_end, &ends);
#endif
	l->fresh = remember_color(cache, complete, s->cache_shift only_proof(, s, COLORS_AND_CACHE, l->fresh, l->out)) ? l->out : l->fresh;
	store32(to, complete);
	l->at = at;
	l->out += 4;
	return FINISHED;
}

/* Read a symbol that isn't a place in the cache, or that has a long codeword. */
/* Proof: closed-tables; separate; z3; parts 3 */
INLINE int
read_color(const Symbols *s, const Buffers *b, Place *l, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, COLORS_AND_CACHE, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS && BITS_KNOWN(b, l, BITS_BEHIND_TWO))
	needs(l->entry & STOP && (tables_lost || l->entry == STOP || l->entry == GREEN_WORD(b, l, wide, l->bits)))
	needs(LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out) && (!FOLLOWS || (l->noted == l->out && NEAR_SAYS(s->near, 4u, s->w))))
	writes(l->at, l->out, l->bits, l->fresh, whole(b->cache), whole(b->pixels), *b->repeats, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) COPY_NOTE(l) ALSO(place_says) ALSO(place_singles))
	gives(returned == FINISHED || returned == DAMAGED || returned == UNUSUAL)
	gives(returned == DAMAGED || LOOP_FOLLOWED(s, b, l, COLORS_AND_CACHE, l->at, l->out))
	gives(returned == DAMAGED || (PLACE_RIGHT(l, s, COLORS_AND_CACHE) && STAYS_KNOWN(s, b->pixels, COLORS_AND_CACHE, l->noted, l->out)))
	gives(returned == DAMAGED || l->out > before(l->out) || (returned == UNUSUAL && l->out == before(l->out)))
	gives(returned != FINISHED || BITS_KNOWN(b, l, BITS_FOR_ONE))
)
{
	const uint8_t *const tables = b->tables + l->tables;
	const uint16_t *const codes = codes_of(b, l, COLORS_AND_CACHE, wide);
	const uint32_t entry = l->entry;
	uint32_t at = l->at + (entry & 15), symbol = entry >> GREEN_PART, others = OTHERS_LONG;
#ifdef CBMC
	(void) bits_at(b->data, l->at);
#endif
	check_places(s, b, l, wide, l->bits);
#ifdef CBMC
	const uint32_t begin = l->at, coded = CODEWORD(CODE_OF(l->group, GREEN), bits_at(b->data, begin)) >> 4;
	if (FOLLOWS && entry != STOP)
		stop_there(s, b, l, wide, begin, l->bits, entry, coded);
#endif
	if (entry & LITERAL) {
		others = load32(tables + (4u << wide) + 4 * ((uint32_t) (l->bits >> (entry & 15)) & ((1u << wide) - 1)));
#ifdef CBMC
		if (!tables_lost)
			others_known(s, b, l, wide, l->bits >> (entry & 15));
#endif
	}
	else {
		uint32_t least = entry >> LEAST_LENGTH, extra = entry >> EXTRA_BITS & 31;
		int copy = entry & COPY;
		if (!copy) {
			const uint32_t next = find_entry(codes + places[GREEN], s->green_room, l->bits);
			check_entry(s, b, l, GREEN, COLORS_AND_CACHE, wide, l->bits, next);
			at = l->at + (next & 15);
			symbol = next >> 4;
			copy = symbol >= LITERALS && symbol < LITERALS + LENGTHS;
			least = lengths[(symbol - LITERALS) & 31] >> 5;
			extra = lengths[(symbol - LITERALS) & 31] & 31;
		}
		if (copy) {
			l->at = at;
			return copy_colors(s, b, l, least, extra, wide only_proof(, begin, coded));
		}
	}
	return put_color(s, b, l, at, entry & 15, symbol, others, wide);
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
	gives(GROUP_AT(s, segments) == tile_tables[x >> s->shift] && segment_groups[s->next] == tile_groups[x >> s->shift])
)
{
	(void) s, (void) segments, (void) x, (void) style;
}

/* The tables of this tile say what the codes of its group do. */
/* Proof: choose; cases OPAQUE:1 */
static void
tile_known(const Symbols *s, const Buffers *b, Place *l, uint32_t tile, Style style, int wide)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && s->w >= 1 && s->w <= 1 << 14 && s->shift >= 2 && s->shift <= 14)
	needs(s->last_group <= 1 << 23 && s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(tile <= (s->w - 1) >> s->shift && tile < 1 << 12 && tile_tables[tile] <= s->last_group && l->tables == tile_tables[tile])
	needs(choose(any_tile, tile) && TILES_SAY(s, b->tables, style, wide))
	writes(l->group, l->kind, l->wide ALSO(place_says) ALSO(place_singles))
	gives(l->group == tile_groups[tile] && PLACE_SAYS(s, b, l, style, wide))
)
{
	(void) s, (void) b;
	l->group = tile_groups[tile];
	l->kind = style;
	l->wide = wide;
}

/* The next codeword is read with the tables of the tile that has the next pixel. All other pixels up to the end of the segment
 * have the same tables and group. */
static void
check_tables(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
{
	const uint32_t pixel = s->gone + l->out / PIXEL_SIZE(style), y = line_of(pixel, s->w, s->low, s->high), x = pixel - PRODUCT(y, s->w);
	segment_known(b->segments, s->next);
	if (style == WHOLE_COLORS) {
		if (s->next + 1 < s->count)
			segment_known(b->segments, s->next + 1);
		__CPROVER_assert(l->stop % 4 == 0, "an uncached color segment ends between complete pixels");
	}
	if (s->count > 1) {
		lines_apart(y, l->y, s->w);
		lines_apart(l->y, y, s->w);
	}
	column_known(s, b->segments, x, style);
	__CPROVER_assert(y >= s->low && y < s->high && l->tables == tile_tables[x >> s->shift], "the tables belong to the tile of the pixel");
	tile_known(s, b, l, x >> s->shift, style, wide);
	/* A single segment has all columns, and doesn't end with a row. */
	const uint32_t other = any_pixel, column = s->count > 1 ? x + (other / PIXEL_SIZE(style) - l->out / PIXEL_SIZE(style)) : (uint32_t) any_column;
	if (s->count > 1 ? other >= l->out && other < l->stop : column < s->w) {
		__CPROVER_assert(column < s->w && HAS_COLUMN(s->next, column), "the pixel is in the segment, and in the same row");
		column_known(s, b->segments, column, style);
		__CPROVER_assert(l->tables == tile_tables[column >> s->shift] && l->group == tile_groups[column >> s->shift], "its tile has the same tables and group");
	}
}
#else
#define note_pixels(s, b, l, style) ((void) 0)
#define check_tables(s, b, l, style, wide) ((void) 0)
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
		writes(place, status, s->next COLOR_NOTE, STEPS_CHANGE ALSO(green_says) ALSO(recent_says) ALSO(place_says) ALSO(place_singles); CACHED(style): whole(own.cache); 1: whole(own.pixels), *own.repeats)
		keeps(status >= FINISHED && status <= UNUSUAL && (status != UNUSUAL || CACHED(style)) && (status != OUT_OF_BITS || place.at > s->limit))
		keeps(status == DAMAGED || (place.out >= BYTES_KEPT(style, s->out) && place.out <= s->end + 28 && (style != COLORS_AND_CACHE || place.out % 4 == 0)))
		keeps(status != FINISHED || (PLACE_RIGHT(&place, s, style) && place.until == until))
		keeps(style != WHOLE_COLORS || s->count != 1 || place.stop == until)
		keeps(status != FINISHED || style != WHOLE_COLORS || !FOLLOWS || place.part == (place.out & 3))
		keeps(status != FINISHED || style != COLORS_AND_CACHE || BITS_KNOWN(&own, &place, BITS_FOR_ONE))
		keeps(status == DAMAGED || LOOP_FOLLOWED(s, &own, &place, style, place.at, place.out))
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
		check_tables(s, b, l, style, wide);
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
	LOOP_PROMISE(s, b, until, style, MOST_LOOP_BITS) \
	{ \
		return read_symbols(s, b, until, style, MOST_LOOP_BITS); \
	}
/* All of them. Proof: closed-tables; separate */
LOOPS(whole_colors, WHOLE_COLORS)
LOOPS(only_green, ONLY_GREEN)
LOOPS(colors_and_cache, COLORS_AND_CACHE)
LOOPS(green_and_cache, GREEN_AND_CACHE)
#undef LOOPS

int
read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
{
#define EITHER(name) (bits == 8 ? name##_8(s, b, until) : name##_large(s, b, until))
	return style == WHOLE_COLORS ? EITHER(whole_colors) : style == ONLY_GREEN ? EITHER(only_green) :
		style == COLORS_AND_CACHE ? EITHER(colors_and_cache) : EITHER(green_and_cache);
#undef EITHER
}

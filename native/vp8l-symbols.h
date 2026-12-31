/* The loops which read the pixels of a lossless WebP picture. They only know some
 * kinds of pictures, and need tables for the groups of codes. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"
#include "vp8l-codes.h"

/* ---- Tables ---- */

/* The codes of a group. The first four are for the parts of a color, in the order
 * of the data. Green also has lengths of copies and the cache. */
enum { GREEN, RED, BLUE, ALPHA, DISTANCE, CODES };

/* There is a loop for these kinds of pictures, and a simple function for all others. */
typedef enum {
	/* Colors with four bytes: blue, green, red, alpha */
	SIMPLE,
	/* Colors with four bytes: green, red, blue, alpha. There is no cache. */
	WHOLE_COLORS,
	/* Only the green bytes, because the others never change */
	ONLY_GREEN,
	/* Like SIMPLE and ONLY_GREEN, but with a cache */
	COLORS_AND_CACHE,
	GREEN_AND_CACHE,
} Style;

/* The tables of each code, for a loop and for everybody else: how many entries there
 * is room for, and where they start. Only the last one can have another size, because
 * it has all colors of the cache. */
enum { CODES_ROOM = 3 * COLOR_ROOM + DISTANCE_ROOM + GREEN_ROOM };
static const int rooms[CODES] = { GREEN_ROOM, COLOR_ROOM, COLOR_ROOM, COLOR_ROOM, DISTANCE_ROOM },
	places[CODES] = { 3 * COLOR_ROOM + DISTANCE_ROOM, 0, COLOR_ROOM, 2 * COLOR_ROOM, 3 * COLOR_ROOM };

/* The tables of a group for a loop, in bytes. A single look-up knows 8 bits, or more in
 * a large picture. The one for distances always knows the same number. */
enum { MOST_LOOP_BITS = 10, DISTANCE_BITS = 7 };
#define PAIRS_OF(style) (1u + 3 * ((style) == WHOLE_COLORS))
#define LOOP_TABLES_SIZE(style, bits) (((style) == COLORS_AND_CACHE) * ((8u << (bits)) + (4u << DISTANCE_BITS)) + \
	((style) != COLORS_AND_CACHE) * (5 * PAIRS_OF(style) << (bits)))
/* In promises: the codes of a group, and what the loops know */
#define CODES_RIGHT(codes) (CODE_RIGHT(&(codes)[0]) && CODE_RIGHT(&(codes)[1]) && CODE_RIGHT(&(codes)[2]) && CODE_RIGHT(&(codes)[3]) && CODE_RIGHT(&(codes)[4]))
#define LOOP_RIGHT(style, bits) ((style) > SIMPLE && (style) <= GREEN_AND_CACHE && ((bits) == 8 || (bits) == MOST_LOOP_BITS))

/* ---- What the entries of the tables for the loops mean ---- */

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

#ifdef CBMC
#include "distances.h"
/* Any of the first 128 distances */
anything(any_near);
/* A table with all of them, with so many bytes for each pixel */
#define NEAR_SAYS(near, each, w) (any_near < 1 || any_near > 128 || (near)[any_near & 127] == (each) * DISTANCE_OF(any_near, w))
/* The number of a code in codewords[] */
#define CODE_OF(group, part) (8 * (uint32_t) (group) + (part))
/* These are the codes of this group. */
#define ITS_CODES(codes, group) ((codes)[GREEN].number == CODE_OF(group, GREEN) && (codes)[RED].number == CODE_OF(group, RED) && (codes)[BLUE].number == CODE_OF(group, BLUE) && \
	(codes)[ALPHA].number == CODE_OF(group, ALPHA) && (codes)[DISTANCE].number == CODE_OF(group, DISTANCE))
/* Any place in the tables of each part. The proofs say something if each one is where the bits behind the codeword
 * of the part before lead. */
anything(any_green);
anything(any_red);
anything(any_blue);
anything(any_alpha);
#define PLACE_IN(part) ((part) == GREEN || (part) == DISTANCE ? any_green : (part) == RED ? any_red : (part) == BLUE ? any_blue : any_alpha)
/* The codeword and its symbol for the bits at a place, or TOO_LONG */
#define ENTRY_AT(group, part, x, bits) KNOWN_ENTRY(CODEWORD(CODE_OF(group, part), x), bits)
#define ITS_ENTRY(g, part, bits) ENTRY_AT(g, part, PLACE_IN(part), bits)
#define ITS_SIZE(g, part, bits) (ITS_ENTRY(g, part, bits) & 15)
#define ITS_SYMBOL(g, part, bits) (ITS_ENTRY(g, part, bits) >> 4)
#define IS_BYTE(g, part, bits) (ITS_SIZE(g, part, bits) != TOO_LONG && ITS_SYMBOL(g, part, bits) < LITERALS)
#define LINKED(g, part, bits) (PLACE_IN(part) >= 0 && PLACE_IN(part) < 1 << (bits) && \
	((part) == ALPHA || (uint32_t) PLACE_IN((part) + 1) == (uint32_t) PLACE_IN(part) >> ITS_SIZE(g, part, bits)))
/* This is true for all parts from this one on, or their sum. */
#define FROM(part, F, g, bits) ((GREEN < (part) || F(g, GREEN, bits)) && (RED < (part) || F(g, RED, bits)) && (BLUE < (part) || F(g, BLUE, bits)) && F(g, ALPHA, bits))
#define SIZE_FROM(part, g, bits) ((GREEN < (part) ? 0 : ITS_SIZE(g, GREEN, bits)) + (RED < (part) ? 0 : ITS_SIZE(g, RED, bits)) + \
	(BLUE < (part) ? 0 : ITS_SIZE(g, BLUE, bits)) + ITS_SIZE(g, ALPHA, bits))
#define BYTE_FROM(part, q, g, bits) ((q) < (part) ? 0 : ITS_SYMBOL(g, q, bits) << 8 * ((q) - (part) & 3))
#define BYTES_FROM(part, g, bits) (BYTE_FROM(part, GREEN, g, bits) + BYTE_FROM(part, RED, g, bits) + BYTE_FROM(part, BLUE, g, bits) + BYTE_FROM(part, ALPHA, g, bits))
/* WHOLE_COLORS: the pair of tables for this part. A look-up gives this part, or all from this one on. */
#define SIZE_THERE(t, bits, part, x) (t)[((part) << (bits)) + (x)]
#define VALUE_THERE(t, bits, pairs, part, x) (((const AnyWord *) ((t) + ((pairs) << (bits)) + (4 * (part) << (bits)) + 4 * (x)))->v)
#define COLORS_SAY(t, bits, g, part) (!FROM(part, LINKED, g, bits) || \
	(!IS_BYTE(g, part, bits) ? SIZE_THERE(t, bits, part, PLACE_IN(part)) == SPECIAL && VALUE_THERE(t, bits, 4u, part, PLACE_IN(part)) == ITS_ENTRY(g, part, bits) : \
	(SIZE_THERE(t, bits, part, PLACE_IN(part)) == (ITS_SIZE(g, part, bits) | ((part) + 1) << 5) && VALUE_THERE(t, bits, 4u, part, PLACE_IN(part)) == ITS_SYMBOL(g, part, bits)) || \
	(FROM(part, IS_BYTE, g, bits) && SIZE_FROM(part, g, bits) <= (uint32_t) (bits) && SIZE_THERE(t, bits, part, PLACE_IN(part)) == (SIZE_FROM(part, g, bits) | 4 << 5) && \
		VALUE_THERE(t, bits, 4u, part, PLACE_IN(part)) == BYTES_FROM(part, g, bits))))
/* ONLY_GREEN and GREEN_AND_CACHE: any bits for a look-up, those behind their first codeword, and those behind the second
 * one. The last two have names, because look-ups inside of look-ups would make the proof slow. */
anything(any_look);
anything(any_second);
anything(any_third);
/* This codeword is a pixel with this number, which begins with `least` for the symbol `first` and has `width` bits. */
#define PIXEL_NUMBER(e, first, least) (((e) >> 4) - (first) + (least))
#define IS_NUMBER(e, first, least, width) (((e) & 15) != TOO_LONG && (e) >> 4 >= (uint32_t) (first) && PIXEL_NUMBER(e, first, least) >> (width) == 0)
/* The pair of tables has so many pixels there, with this number of bits. */
#define HAS_PIXELS(size_, value_, bits, n, size, value) (((n) == 1 || (size) <= (uint32_t) (bits)) && (size_) == ((size) | (n) << 5) && (value_) == (value))
/* What a look-up finds for the codewords a, b and c, which follow each other. The third number has less than `width` bits if these are 11, so it has to be
 * small enough. */
#define LOOKED(size_, value_, bits, first, least, width, a, b, c) (!IS_NUMBER(a, first, least, width) ? (size_) == SPECIAL && (value_) == (a) : \
	HAS_PIXELS(size_, value_, bits, 1, (a) & 15, PIXEL_NUMBER(a, first, least)) || \
	(IS_NUMBER(b, first, least, width) && (HAS_PIXELS(size_, value_, bits, 2, ((a) & 15) + ((b) & 15), PIXEL_NUMBER(a, first, least) | PIXEL_NUMBER(b, first, least) << (width)) || \
	(IS_NUMBER(c, first, least, width) && PIXEL_NUMBER(c, first, least) >> (32 - 2 * (width)) == 0 && HAS_PIXELS(size_, value_, bits, 3, ((a) & 15) + ((b) & 15) + ((c) & 15), \
		PIXEL_NUMBER(a, first, least) | PIXEL_NUMBER(b, first, least) << (width) | PIXEL_NUMBER(c, first, least) << (width) << (width))))))
#define LOOK_SAYS(t, bits, first, least, width, a, b, c) (any_look < 0 || any_look >= 1 << (bits) || \
	(uint32_t) any_second != (uint32_t) any_look >> ((a) & 15) || (uint32_t) any_third != (uint32_t) any_second >> ((b) & 15) || \
	LOOKED((t)[any_look], VALUE_THERE(t, bits, 1u, 0, any_look), bits, first, least, width, a, b, c))
#define FIRST_PIXEL(style) ((style) == ONLY_GREEN ? 0 : LITERALS + LENGTHS)
#define LEAST_NUMBER(style) ((style) == ONLY_GREEN ? 0 : 1)
#define NUMBER_WIDTH(style) ((style) == ONLY_GREEN ? 8 : PLACE_BITS)
#define PIXELS_SAY(t, style, bits, g) LOOK_SAYS(t, bits, FIRST_PIXEL(style), LEAST_NUMBER(style), NUMBER_WIDTH(style), \
	ENTRY_AT(g, GREEN, any_look, bits), ENTRY_AT(g, GREEN, any_second, bits), ENTRY_AT(g, GREEN, any_third, bits))
/* COLORS_AND_CACHE: a word of the table, or a part of it */
#define WORD_AT(table, x) (((const AnyWord *) ((table) + 4 * (x)))->v)
#define FIELD(word, from, count) ((word) >> (from) & ((1u << (count)) - 1))
#define IS_PLACE(e) (((e) & 15) != TOO_LONG && (e) >> 4 >= LITERALS + LENGTHS)
/* No code has other symbols. */
#define KNOWN_SYMBOL(e) (((e) & 15) == TOO_LONG || (e) >> 4 < MOST_SYMBOLS)
#define CACHE_PLACE(e) (((e) >> 4) - LITERALS - LENGTHS)
/* The word for the bits that begin with codeword e, with another one behind it */
#define GREEN_RIGHT(e, next, w, bits) (!KNOWN_SYMBOL(e) || !KNOWN_SYMBOL(next) || (((e) & 15) == TOO_LONG ? (w) == STOP : \
	(e) >> 4 < LITERALS ? (w) == (((e) & 15) | STOP | LITERAL | (uint32_t) ((e) >> 4) << GREEN_PART) : \
	(e) >> 4 < LITERALS + LENGTHS ? FIELD(w, 0, 6) == ((e) & 15) && ((w) & (STOP | LITERAL | COPY)) == (STOP | COPY) && \
		FIELD(w, EXTRA_BITS, 5) == EXTRA_OF(((e) >> 4) - LITERALS) && (w) >> LEAST_LENGTH == LEAST_OF(((e) >> 4) - LITERALS) : \
	((w) & STOP) == 0 && FIELD(w, FIRST_PLACE, 11) == CACHE_PLACE(e) && (!((w) & TWO_PLACES) ? FIELD(w, 0, 6) == ((e) & 15) && (w) >> SECOND_PLACE == CACHE_PLACE(e) : \
		IS_PLACE(next) && ((e) & 15) + ((next) & 15) <= (bits) && FIELD(w, 0, 6) == ((e) & 15) + ((next) & 15) && \
		(w) >> SECOND_PLACE == CACHE_PLACE(next))))
#define GREENS_SAY(table, bits, g) (any_green < 0 || any_green >= 1 << (bits) || \
	GREEN_RIGHT(ITS_ENTRY(g, GREEN, bits), ENTRY_AT(g, GREEN, any_green >> ITS_SIZE(g, GREEN, bits), bits), WORD_AT(table, any_green), bits))
#define OTHERS_WORD(w, g, bits) ((w) == OTHERS_LONG || (ITS_SIZE(g, RED, bits) != TOO_LONG && ITS_SIZE(g, BLUE, bits) != TOO_LONG && ITS_SIZE(g, ALPHA, bits) != TOO_LONG && \
	SIZE_FROM(RED, g, bits) <= (uint32_t) (bits) && (!FROM(RED, IS_BYTE, g, bits) || \
	(w) == (ITS_SYMBOL(g, ALPHA, bits) << 24 | ITS_SYMBOL(g, RED, bits) << 16 | ITS_SYMBOL(g, BLUE, bits) | SIZE_FROM(RED, g, bits) << 8))))
#define OTHERS_SAY(table, bits, g) (!FROM(RED, LINKED, g, bits) || OTHERS_WORD(WORD_AT(table, any_red), g, bits))
/* RFC 9649, 3.6.2.2: a number has a symbol for the smallest one with as many extra bits. */
#define EXTRA_OF(symbol) ((symbol) < 4 ? 0 : ((symbol) - 2) >> 1)
#define LEAST_OF(symbol) ((symbol) < 4 ? (symbol) + 1 : ((2 + ((symbol) & 1)) << EXTRA_OF(symbol)) + 1)
/* Distances: the look-up knows the extra bits, or how many they are, or nothing. There are 22 bits for a distance.
 * Near pixels are less than eight rows away, and no row has more than 16,384 pixels. */
#define NUMBER_IN(x, e) (LEAST_OF((e) >> 4) + FIELD((x) >> ((e) & 15), 0, EXTRA_OF((e) >> 4)))
#define DISTANCE_RIGHT(x, e, w, near) DISTANCE_IS(x, e, w, (near)[NUMBER_IN(x, e)] / 4 & (1 << 22) - 1)
#define DISTANCE_IS(x, e, w, near) (FIELD(w, 0, 5) == DISTANCE_LONG || (e) >> 4 >= DISTANCES || (((e) & 15) != TOO_LONG && \
	(FIELD(w, 0, 5) == ((e) & 15) + EXTRA_OF((e) >> 4) && FIELD(w, 0, 5) <= DISTANCE_BITS && FIELD(w, MORE_BITS, 5) == 0 ? \
		(w) >> LEAST_DISTANCE == (NUMBER_IN(x, e) <= 120 ? (near) : NUMBER_IN(x, e) - 120) : \
	FIELD(w, 0, 5) == ((e) & 15) && FIELD(w, MORE_BITS, 5) == EXTRA_OF((e) >> 4) && LEAST_OF((e) >> 4) > 120 && \
		(w) >> LEAST_DISTANCE == LEAST_OF((e) >> 4) - 120)))
#define ITS_DISTANCE(g) ITS_ENTRY(g, DISTANCE, DISTANCE_BITS)
#define DISTANCES_SAY(table, columns, g) (any_green < 0 || any_green >= 1 << DISTANCE_BITS || \
	DISTANCE_IS(any_green, ITS_DISTANCE(g), WORD_AT(table, any_green), (uint32_t) DISTANCE_OF(NUMBER_IN(any_green, ITS_DISTANCE(g)), columns)))
/* Any of the codes */
anything(any_part);
#define ALPHABET(part, cached) ((part) == GREEN ? LITERALS + LENGTHS + (cached) : (part) == DISTANCE ? DISTANCES : LITERALS)
#define IS_COLOR(part) ((part) == RED || (part) == BLUE || (part) == ALPHA)
/* These parts of a color have a single symbol, which is in `constant`. */
#define CONSTANT_ENTRY(constant, part) (((constant) >> ((part) == RED ? 16 : (part) == BLUE ? 0 : 24) & 255) << 4)
#define CONSTANTS_SAY(constant, g) (!IS_COLOR(any_part) || !FIFTEEN(any_next) || (CODEWORD(CODE_OF(g, any_part), any_next) == CONSTANT_ENTRY(constant, any_part) && ((constant) & 0xff00) == 0))
/* The table of each code of group g says what the code does. They need none if they are constant. */
#define CODES_SAY(all, cached, is_constant, constant, g) (any_part < 0 || any_part >= CODES || !FIFTEEN(any_next) || \
	(CODEWORDS_RIGHT(CODE_OF(g, any_part), ALPHABET(any_part, cached)) && ((is_constant) && IS_COLOR(any_part) ? CONSTANTS_SAY(constant, g) : \
		TABLE_SAYS((all) + places[any_part], rooms[any_part] + (any_part == GREEN ? (cached) : 0), CODE_OF(g, any_part), any_next))))
extern _Bool codes_say;
/* All tables for a loop say what the codes of group g do. */
extern _Bool loop_says;
#define PARTS_SAY(t, style, bits, g, part) ((style) != WHOLE_COLORS || COLORS_SAY(t, bits, g, part))
#define LOOP_SAYS(t, style, bits, g, columns) (PARTS_SAY(t, style, bits, g, GREEN) && PARTS_SAY(t, style, bits, g, RED) && PARTS_SAY(t, style, bits, g, BLUE) && PARTS_SAY(t, style, bits, g, ALPHA) && \
	((style) != COLORS_AND_CACHE || GREENS_SAY(t, bits, g)) && ((style) != COLORS_AND_CACHE || OTHERS_SAY((t) + (4u << (bits)), bits, g)) && \
	((style) != COLORS_AND_CACHE || DISTANCES_SAY((t) + (8u << (bits)), columns, g)) && (((style) != ONLY_GREEN && (style) != GREEN_AND_CACHE) || PIXELS_SAY(t, style, bits, g)))
#ifdef OPAQUE
/* With "cases OPAQUE:1", for functions that only pass this on, and that change no table after they
 * know something about it. What is true for any such facts is also true for the one that says for which tables it holds. The numbers
 * are: where the tables begin (less than 2^26), the group or code, and what belongs to the format. */
static _Bool any_loops[__CPROVER_constant_infinity_uint], any_singles[__CPROVER_constant_infinity_uint], any_codes[__CPROVER_constant_infinity_uint],
	any_constants[__CPROVER_constant_infinity_uint];
#undef LOOP_SAYS
#define LOOP_SAYS(t, style, bits, g, columns) any_loops[(uint64_t) __CPROVER_POINTER_OFFSET(t) << 38 | (uint64_t) (uint16_t) (g) << 22 | (uint64_t) (uint16_t) ((style) == COLORS_AND_CACHE ? (columns) : 0) << 7 | (uint64_t) ((bits) & 15) << 3 | ((style) & 7)]
#undef TABLE_SAYS
#define TABLE_SAYS(table, room, code, next) any_singles[(uint64_t) __CPROVER_POINTER_OFFSET(table) << 32 | (uint64_t) ((room) & 4095) << 20 | ((code) & 0xfffff)]
#undef CODEWORDS_RIGHT
#define CODEWORDS_RIGHT(code, alphabet) any_codes[(uint64_t) ((code) & 0xfffff) << 12 | ((alphabet) & 4095)]
#undef CONSTANTS_SAY
#define CONSTANTS_SAY(constant, g) any_constants[(uint64_t) (constant) << 20 | ((g) & 0xfffff)]
#endif
#endif

/* `near` has the first 128 distances, in bytes. */
/* Proof: cases OPAQUE:1 */
void build_loop_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES], const uint32_t *near only_proof(, uint32_t group, int w))
PROMISE(
	needs(LOOP_RIGHT(style, bits) && object(tables, LOOP_TABLES_SIZE(style, bits)))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group) && object(near, 512) && w >= 1 && w <= 1 << 14)
	needs(style != COLORS_AND_CACHE || NEAR_SAYS(near, 4u, w))
	writes(bytes(tables, LOOP_TABLES_SIZE(style, bits)) ALSO(loop_says))
	gives(CLOSED(loop_says, LOOP_SAYS(tables, style, bits, group, w)))
);

/* ---- Loops ---- */

enum { LONGEST_COPY = 4096,
	/* So many bytes of the data a loop can read behind the place where it has to stop, */
	SPARE_BYTES = 64,
	/* and so many it can read and write behind the pixels. */
	BYTES_BEHIND = 64,
	CACHE_ENTRIES = 1 + (1 << MOST_CACHE_BITS) };

/* A part of a row whose tiles have the same group */
typedef struct {
	uint32_t length;             /* in bytes */
	uint32_t group;              /* where the tables of the group begin */
} Segment;

/* Only copies with so many pixels say something about rows. */
enum { ROW_COPY = 256 };

/* Which rows are the same as the one above them? Copies tell it, without a look at the pixels. All places are bytes. */
typedef struct {
	uint32_t size;               /* of a row */
	uint32_t first;              /* where the next rows begin */
	uint32_t from, to;           /* Each pixel between them is the same as the one above it. */
	uint32_t rows;               /* a bit for each of the next rows */
} Repeats;

/* What a loop reads and writes */
typedef struct {
	const uint8_t *data;
	/* Tables of all groups. Behind those of build_loop_tables() are the ones of all
	 * codes, at `places`. */
	const uint8_t *tables;
	const Segment *segments;     /* of a row */
	uint8_t *pixels;
	/* The place of a color in the cache is a product, shifted by `cache_shift`, plus 1.
	 * The entry 0 is always 0. */
	uint32_t *cache;
	Repeats *repeats;
} Buffers;

typedef struct {
	/* The bits, and behind which one a loop has to stop. There are at least
	 * SPARE_BYTES more. */
	uint32_t at, limit;
	uint32_t last_group;         /* where the tables of the last group begin */
	int count, next;             /* the segments, and the one where the next pixel is */
	/* Where the next byte belongs, and where the segment ends. All pixels are counted in
	 * bytes. */
	uint32_t out, stop;
	uint32_t end;                /* No pixel comes behind this. */
	/* What was here before the pixels moved is still this much further, or 0. */
	uint32_t lap;
	int green_room;              /* for the table of the green code */
	uint32_t constant;           /* What isn't green, if this is the same everywhere */
	int cache_shift;
	/* The colors of all pixels from here on are in the cache. */
	uint32_t fresh;
	/* The first 128 distances, in bytes */
	uint32_t near[128];
#ifdef CBMC
	uint32_t gone;               /* so many pixels came before those in memory */
	uint32_t w, all;             /* the pixels of a row, and of the picture */
	int shift;                   /* A tile has 1 << shift columns. */
	uint32_t low, high;          /* the first row of the line of tiles, and the one behind it */
	uint32_t row, y;             /* where the row of the next pixel begins, in bytes, and its number */
#endif
} Symbols;

#define CACHED(style) ((style) == COLORS_AND_CACHE || (style) == GREEN_AND_CACHE)
#define ONE_BYTE(style) ((style) == ONLY_GREEN || (style) == GREEN_AND_CACHE)
#define PIXEL_SIZE(style) (ONE_BYTE(style) ? 1u : 4u)

/* ---- Pixels that a copy can still need, in promises ---- */

/* The largest number of a distance is 1 << 20, and the first 120 numbers have another meaning. So no distance is larger
 * than this, and the pixels move back by a little more. What is written behind the next pixel never reaches this far. */
enum { WHOLE_LAP = 1 << 20, FARTHEST = WHOLE_LAP - 120, PIXELS_SPOILED = 64 };
#ifdef CBMC
/* Any pixel of the picture, by its number, and any of its four bytes. As soon as somebody has written it, its_color is
 * what the memory had there. */
anything(any_old);
anything(any_channel);
extern uint32_t its_color;
#define COLOR_NOTE , its_color
#define ITS_BYTE(style) ((uint8_t) (ONE_BYTE(style) ? its_color : its_color >> 8 * (any_channel & 3)))
/* It is one of the first `count` pixels, and has this place in memory after `gone` others. */
#define IS_OLD(gone, count) (any_old >= 0 && any_channel >= 0 && any_channel < 4 && (uint32_t) any_old < (gone) + (count))
#define OLD_PLACE(style, gone) (PIXEL_SIZE(style) * ((uint32_t) any_old - (gone)) + (ONE_BYTE(style) ? 0 : any_channel & 3))
/* If it was in front of the lap or is one of the first pixels behind it, it's also at its old place, as long as that is far
 * enough behind the next pixel. */
#define IS_BEHIND(style, gone, lap, out) ((lap) && (gone) <= (uint32_t) any_old + WHOLE_LAP && (uint32_t) any_old < (gone) + LONGEST_COPY && \
	OLD_PLACE(style, gone) + (lap) >= ((out) / PIXEL_SIZE(style) + PIXELS_SPOILED) * PIXEL_SIZE(style))
/* The memory still has its color. The first `known` bytes of the pixels are complete, and somebody has written up to `out`. */
#define OLD_STAYS(style, pixels, gone, lap, known, out) (!IS_OLD(gone, (known) / PIXEL_SIZE(style)) || \
	(((uint32_t) any_old < (gone) || (pixels)[OLD_PLACE(style, gone)] == ITS_BYTE(style)) && \
	(!IS_BEHIND(style, gone, lap, out) || (pixels)[OLD_PLACE(style, gone) + (lap)] == ITS_BYTE(style))))
/* Pixels are only gone after a lap. Then the memory has more pixels than the longest copy. All but the lap are pixels. */
#define GONE_RIGHT(style, gone, lap, out) ((gone) <= 1 << 30 && ((gone) ? (lap) == WHOLE_LAP * PIXEL_SIZE(style) && (out) >= LONGEST_COPY * PIXEL_SIZE(style) : !(lap)))
/* A byte of a copy gets the value of the old one, if that was `distance` bytes in front of it. any_source is the place where the
 * copy finds it. Only a damaged file has larger distances or longer copies. */
#define COPIES_OLD(style, pixels, gone, lap, known, out, count, distance) (!IS_OLD(gone, (known) / PIXEL_SIZE(style)) || (gone) > (uint32_t) any_old + WHOLE_LAP || \
	(distance) < 1 || (distance) > PIXEL_SIZE(style) * FARTHEST || (count) > PIXEL_SIZE(style) * LONGEST_COPY || any_pixel < 0 || (uint32_t) any_pixel < (out) || (uint32_t) any_pixel - (out) >= (count) || \
	(uint32_t) any_pixel - (distance) != OLD_PLACE(style, gone) || (uint32_t) any_source != OLD_PLACE(style, gone) + ((distance) > (out) ? (lap) : 0) || \
	(pixels)[any_pixel] == ITS_BYTE(style))
/* Any byte of the pixels in memory, and the one that it's a copy of */
anything(any_pixel);
anything(any_source);
#else
#define COLOR_NOTE
#endif
/* The first bytes of a copy equal their sources, which can be a part of the same copy. But if they come from behind the last
 * lap, they stand behind the copy, and it can overwrite them. Then they are what was there before. */
#define IS_COPIED(out, from, size) (any_pixel >= 0 && any_source >= 0 && (uint32_t) any_pixel >= (out) && (uint32_t) any_pixel - (out) < (size) && \
	(uint32_t) any_source == (from) + ((uint32_t) any_pixel - (out)))
#define COPIED(old, pixels, out, from, size) (!IS_COPIED(out, from, size) || \
	(pixels)[any_pixel] == ((from) < (out) ? (pixels)[any_source] : old((pixels)[any_source])))
/* The byte at this place stays, too, if the copy doesn't write from `out` up to there. There are `room` bytes. */
#define STAYS_AT(old, pixels, place, out, end, room) ((place) >= (room) || ((place) >= (out) && (place) < (end)) || (pixels)[place] == old((pixels)[place]))
/* Two such places are arguments of these functions, but only in proofs. */
#define PLACES only_proof(, uint32_t here, uint32_t behind)
#define THESE_PLACES only_proof(, here, behind)
#define BOTH_STAY(old, pixels, out, end, room) (STAYS_AT(old, pixels, here, out, end, room) && STAYS_AT(old, pixels, behind, out, end, room))

/* ---- The tables of each tile, in promises ---- */

#ifdef CBMC
/* The line of tiles that is being read: where the tables of each tile begin, and the byte of the row where each segment
 * begins. Behind the last one is the end of the row. */
extern uint32_t tile_tables[1 << 12], segment_begins[(1 << 12) + 1];
/* The group of each tile, and the one of the tiles of each segment */
extern uint32_t tile_groups[1 << 12], segment_groups[1 << 12];
anything(any_tile);
/* A slot was taken from a group that this line of tiles needs, too, because all slots were like that. Or the codes of
 * a group couldn't be read again. groups_fit() excludes the first one. The second one doesn't happen, because reading
 * depends on the bits alone. No proof says these two things. */
extern int tables_lost;
extern struct {
	uint32_t w, each;            /* how many pixels a row has, and how many bytes a pixel */
	int shift;                   /* A tile has 1 << shift columns. */
	uint32_t columns;            /* so many of them are in the segments already, */
	int count;                   /* and these are so many segments */
	int single;                  /* One segment has all rows of the picture, and its length doesn't matter. */
	uint32_t last_group;         /* No tables begin behind this. */
} tiled;
/* Any segment, and any column of the picture */
anything(any_segment);
anything(any_column);
#define SEGMENT_BEGIN(k) segment_begins[(k) & 4095]
#define SEGMENT_END(k) segment_begins[((k) & 4095) + 1]
#define SEGMENT_PLACE(segments, k) ((k) < 0 || (k) >= tiled.count || (SEGMENT_BEGIN(k) < SEGMENT_END(k) && \
	SEGMENT_END(k) <= tiled.each * tiled.columns && SEGMENT_BEGIN(k) % tiled.each == 0 && (segments)[k].group <= tiled.last_group && \
	(tiled.single || (segments)[k].length == SEGMENT_END(k) - SEGMENT_BEGIN(k))))
/* This segment has this column. */
#define HAS_COLUMN(k, column) (tiled.each * (uint32_t) (column) >= SEGMENT_BEGIN(k) && tiled.each * (uint32_t) (column) < SEGMENT_END(k))
/* So it leads to the tables of the tile there, which has the same group. */
#define SEGMENT_TILES(segments, k, column) ((k) < 0 || (k) >= tiled.count || (column) < 0 || (uint32_t) (column) >= tiled.columns || \
	!HAS_COLUMN(k, column) || ((segments)[k].group == tile_tables[(uint32_t) (column) >> tiled.shift] && segment_groups[(k) & 4095] == tile_groups[(uint32_t) (column) >> tiled.shift]))
#define ROW_NUMBERS (tiled.w >= 1 && tiled.w <= 1 << 14 && (tiled.each == 1 || tiled.each == 4) && tiled.shift >= 2 && tiled.shift <= 14 && \
	(tiled.w - 1) >> tiled.shift < 1 << 12 && tiled.columns <= tiled.w && tiled.count >= 0 && tiled.count <= 1 << 12 && (!tiled.single || tiled.count == 1))
/* The segments that are there follow each other, and each one leads to the tables of its tiles. */
extern _Bool segments_say;
#define SEGMENTS_SAY(segments) CLOSED(segments_say, segment_begins[0] == 0 && segment_begins[tiled.count & 8191] == tiled.each * tiled.columns && \
	SEGMENT_PLACE(segments, any_segment) && SEGMENT_TILES(segments, any_segment, any_column))
/* These are all segments of the row. */
#define SEGMENTS_KNOWN(s, segments, style) (ROW_NUMBERS && tiled.columns == tiled.w && tiled.w == (s)->w && tiled.each == PIXEL_SIZE(style) && \
	tiled.shift == (s)->shift && tiled.count == (s)->count && tiled.count >= 1 && (tiled.count > 1 || SEGMENT_END(0) == tiled.each * tiled.w) && \
	tiled.last_group == (s)->last_group && SEGMENTS_SAY(segments))
/* The next pixel is in the segment s->next or behind it, and `q` knows the row where that one begins. */
#define SMALLER(a, b) ((a) < (b) ? (a) : (b))
#define ROW_KNOWN(s, q, until, style) ((s)->count == 1 || ((q)->row % PIXEL_SIZE(style) == 0 && (q)->row <= (q)->out && \
	(q)->row / PIXEL_SIZE(style) + (s)->gone == PRODUCT((q)->y, (s)->w) && (q)->y >= (s)->low && (q)->y < (s)->high && \
	(q)->out - (q)->row >= SEGMENT_BEGIN((s)->next) && SMALLER((q)->stop, until) == SMALLER((q)->row + SEGMENT_END((s)->next), until)))
/* All pixels up to the byte `until` belong to the line of tiles. */
#define LINE_KNOWN(s, from, until, style) ((until) % PIXEL_SIZE(style) == 0 && (s)->low <= (s)->high && (s)->high <= 1 << 15 && (s)->gone <= 1 << 30 && PRODUCT((s)->low, (s)->w) <= (s)->gone + (from) / PIXEL_SIZE(style) && \
	PRODUCT((s)->high, (s)->w) <= 1 << 30 && (s)->gone + (until) / PIXEL_SIZE(style) <= PRODUCT((s)->high, (s)->w))
/* The tables that begin at t say what the codes of group g do: those for the loop, and those for a single symbol. */
#define SINGLES_SAY(t, s, style, bits, g) CODES_SAY((const uint16_t *) ((t) + LOOP_TABLES_SIZE(style, bits)), (s)->green_room - GREEN_ROOM, ONE_BYTE(style), (s)->constant, g)
#define GROUP_SAYS(t, s, style, bits, g) (LOOP_SAYS(t, style, bits, g, (s)->w) && SINGLES_SAY(t, s, style, bits, g))
/* This is true for the tables of any tile. */
extern _Bool tiles_say;
/* And this for those of the tile that a loop is in. */
extern _Bool place_says, place_singles;
#define TILES_SAY(s, tables, style, bits) CLOSED(tiles_say, tables_lost || any_tile < 0 || (uint32_t) any_tile > ((s)->w - 1) >> (s)->shift || \
	GROUP_SAYS((tables) + tile_tables[any_tile & 4095], s, style, bits, tile_groups[any_tile & 4095]))
#define TILES_READ(s, segments, until, style) (SEGMENTS_KNOWN(s, segments, style) && ROW_KNOWN(s, s, until, style) && LINE_KNOWN(s, (s)->out, until, style))

/* What is true for any segment is true for this one. The last one ends where the row does. */
/* Proof: choose */
static inline void
segment_known(const Segment *segments, int k)
PROMISE(
	needs(ROW_NUMBERS && k >= 0 && k < tiled.count && object(segments, sizeof(Segment) * tiled.count))
	needs(SEGMENTS_SAY(segments) && choose(any_segment, k))
	writes()
	gives(SEGMENT_PLACE(segments, k) && segment_begins[0] == 0 && (k < tiled.count - 1 || SEGMENT_END(k) == tiled.each * tiled.columns))
)
{
	(void) segments, (void) k;
}
#endif

/* In promises: pixels which don't all fit into the memory can have been moved. Then
 * the longest copy can still come from behind them. */
#define PIXELS_ROOM(s) ((s)->lap && (s)->end < (s)->lap + 4 * LONGEST_COPY ? (s)->lap + 4 * LONGEST_COPY : (s)->end)
#define GROUP_SIZE(style, bits, green_room) (LOOP_TABLES_SIZE(style, bits) + 2 * (CODES_ROOM - GREEN_ROOM + (green_room)))
#define SYMBOLS_RIGHT(s, style) (GONE_RIGHT(style, (s)->gone, (s)->lap, (s)->out) && (s)->limit <= 1u << 31 && (s)->at <= (s)->limit && (s)->last_group <= 1 << 23 && \
	(s)->count >= 1 && (s)->count <= 1 << 12 && (s)->next >= 0 && (s)->next < (s)->count && \
	(s)->end <= 1 << 28 && (s)->out <= (s)->end && (s)->lap <= 1 << 24 && \
	(s)->green_room >= GREEN_ROOM && (s)->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS))
/* The old pixel stays in memory. So many of the first bytes are known. */
#define STAYS_KNOWN(s, pixels, style, known, out) OLD_STAYS(style, pixels, (s)->gone, (s)->lap, known, out)
#define READS(needs, s, b, until, style, bits) \
	needs(LOOP_RIGHT(style, bits) && object(s, sizeof(Symbols)) && SYMBOLS_RIGHT(s, style) && ((style) != COLORS_AND_CACHE || (s)->out % 4 == 0)) \
	needs((until) <= (s)->end && object(b, sizeof(Buffers))) \
	needs(object((b)->data, ((s)->limit >> 3) + SPARE_BYTES)) \
	needs(object((b)->tables, (s)->last_group + GROUP_SIZE(style, bits, (s)->green_room))) \
	needs(object((b)->segments, sizeof(Segment) * (s)->count)) \
	needs(object((b)->pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && object((b)->repeats, sizeof(Repeats))) \
	needs(!CACHED(style) || ((s)->cache_shift >= 32 - MOST_CACHE_BITS && (s)->cache_shift < 32))

/* A place of the cache that nobody has written. This stands for the color 0. If this is
 * a possible color, the first place has it from the start, because it belongs there. So
 * does the color UNWRITTEN itself. */
#define UNWRITTEN 0x22b54b95u

/* UNUSUAL: The next symbol needs an unwritten place of the cache, or is the color
 * UNWRITTEN. Loops can't read this. */
enum { FINISHED, OUT_OF_BITS, DAMAGED, UNUSUAL };

/* In promises: nothing gets lost. But colors without a cache are read in parts, and a
 * look-up can start at the first one again. */
#define BYTES_KEPT(style, out) ((style) == WHOLE_COLORS ? (out) & ~3u : (out))
/* The place of a color in the cache. Two different colors can have the same. */
#define REAL_PLACE(color, shift) ((uint32_t) (color) * 0x1e35a7bdu >> (shift))
#if defined CBMC && defined KNOWS_STEPS && !defined FOR_LANE
/* A solver takes much too long to see that two such products are the same. So in the proofs of the readers, this is any function with numbers of so
 * many bits that maps zero to zero, for them and for the program that runs next to them. What is true for each such function is also true for the real one.
 * real_places() proves that this is one, and the one of the program. missing_colors() calculates it with vectors. Only its own proof, which defines
 * FOR_LANE, has the real one. */
static uint32_t any_hashes[__CPROVER_constant_infinity_uint];
#define HASH_PLACE(color, shift) (!(uint32_t) (color) ? 0u : any_hashes[(uint64_t) (32 - (shift)) << 32 | (uint32_t) (color)] & ((1u << (32 - (shift))) - 1))
#define STEP_PLACE(color, bits) HASH_PLACE(color, 32 - (bits))
#else
#define HASH_PLACE(color, shift) REAL_PLACE(color, shift)
#endif
/* A file that defines KNOWS_STEPS also knows the program that runs next to a loop, see vp8l-follow.h. */
#if defined CBMC && defined KNOWS_STEPS
#include "proofs/memory/vp8l-follow.h"
#define LOOP_STEPS , STEPS_CHANGE ALSO(green_says) ALSO(recent_says)
#define LOOP_FINISHED(style, out) ((style) != WHOLE_COLORS || !FOLLOWS || (out) % 4 == 0)
#else
#define LOOP_STEPS
#define LOOP_FINISHED(style, out) 1
#define LOOP_STATE_FOLLOWED(s, b, style, bit) 1
#endif
/* Read until there are so many bytes. A copy can add more. */
#define LOOP_PROMISE(s, b, until, style, bits) PROMISE( \
	READS(needs, s, b, until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	needs(STAYS_KNOWN(s, (b)->pixels, style, (s)->out, (s)->out) && LOOP_STATE_FOLLOWED(s, b, style, (s)->at)) \
	/* The segments lead to the tables of the tile that has the next pixel. */ \
	needs(TILES_READ(s, (b)->segments, until, style)) \
	needs((style) != WHOLE_COLORS || (s)->count != 1 || (s)->stop >= (until)) \
	/* And these say what the codes of its group do. */ \
	needs(TILES_SAY(s, (b)->tables, style, bits) && NEAR_SAYS((s)->near, PIXEL_SIZE(style), (s)->w)) \
	writes((s)->at, (s)->next, (s)->out, (s)->stop, (s)->row, (s)->y, (s)->fresh COLOR_NOTE LOOP_STEPS ALSO(tiles_say) ALSO(place_says) ALSO(place_singles); CACHED(style): whole((b)->cache); 1: whole((b)->pixels), *(b)->repeats) \
	gives(returned >= FINISHED && returned <= UNUSUAL && (returned != FINISHED || (s)->out >= (until))) \
	gives(CACHED(style) || returned != UNUSUAL) \
	gives(returned == DAMAGED || ((s)->out >= BYTES_KEPT(style, before((s)->out)) && (s)->out <= (s)->end && ((style) != COLORS_AND_CACHE || (s)->out % 4 == 0))) \
	gives(returned != OUT_OF_BITS || (s)->at > (s)->limit) \
	gives(returned == DAMAGED || (style) != WHOLE_COLORS || (s)->count != 1 || (s)->stop == (until)) \
	gives(returned != FINISHED || LOOP_FINISHED(style, (s)->out)) \
	gives((s)->next >= 0 && (s)->next < (s)->count) \
	gives(returned == DAMAGED || ROW_KNOWN(s, s, until, style)) \
	/* No old pixel changes, and the new ones stay, too. */ \
	gives(returned == DAMAGED || (STAYS_KNOWN(s, (b)->pixels, style, (s)->out, (s)->out) && LOOP_STATE_FOLLOWED(s, b, style, (s)->at))) \
	gives(!(any_old >= 0 && (uint32_t) any_old < (s)->gone + before((s)->out) / PIXEL_SIZE(style)) || its_color == before(its_color)) \
)
/* Proof: separate; cases OPAQUE:1 */
int read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
LOOP_PROMISE(s, b, until, style, bits);

/* Note the rows between r->from and r->to, as far as they belong to the next ones. */
void note_repeated_rows(Repeats *r)
PROMISE(needs(object(r, sizeof(Repeats))) writes(r->rows));

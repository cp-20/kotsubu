/* The loops which read the pixels of a lossless WebP picture. They only know some
 * kinds of pictures, and need tables for the groups of codes. */
#pragma once
#include <stddef.h>
#include <stdint.h>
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
#define LARGE_LOOK_UP(style) ((style) == COLORS_AND_CACHE ? 9 : MOST_LOOP_BITS)
#define PAIRS_OF(style) (1u + 3 * ((style) == WHOLE_COLORS))
#define LOOP_TABLES_SIZE(style, bits) (((style) == COLORS_AND_CACHE) * ((8u << (bits)) + (4u << DISTANCE_BITS)) + \
	((style) != COLORS_AND_CACHE) * (5 * PAIRS_OF(style) << (bits)))
/* In promises: the codes of a group, and what the loops know */
#define CODES_RIGHT(codes) (CODE_RIGHT(&(codes)[0]) && CODE_RIGHT(&(codes)[1]) && CODE_RIGHT(&(codes)[2]) && CODE_RIGHT(&(codes)[3]) && CODE_RIGHT(&(codes)[4]))
#define LOOP_RIGHT(style, bits) ((style) > SIMPLE && (style) <= GREEN_AND_CACHE && ((bits) == 8 || (bits) == LARGE_LOOK_UP(style)))
/* `near` has the first 128 distances, in bytes. */
void build_loop_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES], const uint32_t *near)
PROMISE(
	needs(LOOP_RIGHT(style, bits) && object(tables, LOOP_TABLES_SIZE(style, bits)))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && object(near, 512))
	writes(bytes(tables, LOOP_TABLES_SIZE(style, bits)))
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
} Symbols;

/* In promises: pixels which don't all fit into the memory can have been moved. Then
 * the longest copy can still come from behind them. */
#define PIXELS_ROOM(s) ((s)->lap && (s)->end < (s)->lap + 4 * LONGEST_COPY ? (s)->lap + 4 * LONGEST_COPY : (s)->end)
#define GROUP_SIZE(style, bits, green_room) (LOOP_TABLES_SIZE(style, bits) + 2 * (CODES_ROOM - GREEN_ROOM + (green_room)))
#define SYMBOLS_RIGHT(s) ((s)->limit <= 1u << 31 && (s)->at <= (s)->limit && (s)->last_group <= 1 << 23 && \
	(s)->count >= 1 && (s)->count <= 1 << 12 && (s)->next >= 0 && (s)->next < (s)->count && \
	(s)->end <= 1 << 28 && (s)->out <= (s)->end && (s)->lap <= 1 << 24 && \
	(s)->green_room >= GREEN_ROOM && (s)->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS))
#define CACHED(style) ((style) == COLORS_AND_CACHE || (style) == GREEN_AND_CACHE)
#define READS(needs, s, b, until, style, bits) \
	needs(LOOP_RIGHT(style, bits) && object(s, sizeof(Symbols)) && SYMBOLS_RIGHT(s) && ((style) != COLORS_AND_CACHE || (s)->out % 4 == 0)) \
	needs((until) <= (s)->end && object(b, sizeof(Buffers))) \
	needs(object((b)->data, ((s)->limit >> 3) + SPARE_BYTES)) \
	needs(object((b)->tables, (s)->last_group + GROUP_SIZE(style, bits, (s)->green_room))) \
	needs(object((b)->segments, sizeof(Segment) * (s)->count)) \
	needs(object((b)->pixels, PIXELS_ROOM(s) + BYTES_BEHIND)) \
	needs(!CACHED(style) || ((s)->cache_shift >= 32 - MOST_CACHE_BITS && (s)->cache_shift < 32 && (!(s)->lap || (s)->out)))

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
/* Read until there are so many bytes. A copy can add more. */
#define LOOP_PROMISE(s, b, until, style, bits) PROMISE( \
	READS(needs, s, b, until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	writes((s)->at, (s)->next, (s)->out, (s)->stop, (s)->fresh; CACHED(style): whole((b)->cache); 1: whole((b)->pixels)) \
	gives(returned >= FINISHED && returned <= UNUSUAL && (returned != FINISHED || (s)->out >= (until))) \
	gives(CACHED(style) || returned != UNUSUAL) \
	gives(returned == DAMAGED || ((s)->out >= BYTES_KEPT(style, before((s)->out)) && (s)->out <= (s)->end && ((style) != COLORS_AND_CACHE || (s)->out % 4 == 0))) \
	gives(returned != OUT_OF_BITS || (s)->at > (s)->limit) \
	gives((s)->next >= 0 && (s)->next < (s)->count) \
)
int read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
LOOP_PROMISE(s, b, until, style, bits);

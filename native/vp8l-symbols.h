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
#ifdef CBMC
	uint32_t gone;               /* so many pixels came before those in memory */
	uint32_t w;                  /* the pixels of a row */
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
/* So it leads to the tables of the tile there. */
#define SEGMENT_TILES(segments, k, column) ((k) < 0 || (k) >= tiled.count || (column) < 0 || (uint32_t) (column) >= tiled.columns || \
	!HAS_COLUMN(k, column) || (segments)[k].group == tile_tables[(uint32_t) (column) >> tiled.shift])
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
	needs(object((b)->pixels, PIXELS_ROOM(s) + BYTES_BEHIND)) \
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
/* Read until there are so many bytes. A copy can add more. */
#define LOOP_PROMISE(s, b, until, style, bits) PROMISE( \
	READS(needs, s, b, until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	needs(STAYS_KNOWN(s, (b)->pixels, style, (s)->out, (s)->out)) \
	/* The segments lead to the tables of the tile that has the next pixel. */ \
	needs(TILES_READ(s, (b)->segments, until, style)) \
	writes((s)->at, (s)->next, (s)->out, (s)->stop, (s)->row, (s)->y, (s)->fresh COLOR_NOTE; CACHED(style): whole((b)->cache); 1: whole((b)->pixels)) \
	gives(returned >= FINISHED && returned <= UNUSUAL && (returned != FINISHED || (s)->out >= (until))) \
	gives(CACHED(style) || returned != UNUSUAL) \
	gives(returned == DAMAGED || ((s)->out >= BYTES_KEPT(style, before((s)->out)) && (s)->out <= (s)->end && ((style) != COLORS_AND_CACHE || (s)->out % 4 == 0))) \
	gives(returned != OUT_OF_BITS || (s)->at > (s)->limit) \
	gives((s)->next >= 0 && (s)->next < (s)->count) \
	gives(returned == DAMAGED || ROW_KNOWN(s, s, until, style)) \
	/* No old pixel changes, and the new ones stay, too. */ \
	gives(returned == DAMAGED || STAYS_KNOWN(s, (b)->pixels, style, (s)->out, (s)->out)) \
	gives(!(any_old >= 0 && (uint32_t) any_old < (s)->gone + before((s)->out) / PIXEL_SIZE(style)) || its_color == before(its_color)) \
)
int read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
LOOP_PROMISE(s, b, until, style, bits);

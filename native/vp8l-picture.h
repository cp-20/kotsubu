/* The pictures inside of the data of a lossless WebP file: the large one with the pixels,
 * and small ones with a pixel for each tile of it, or for each color. All of them consist
 * of symbols: colors, copies of pixels that came before, and colors from a cache. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "geometry.h"
#include "lines.h"
#include "vp8l-codes.h"
#include "vp8l-rows.h"
#include "vp8l-symbols.h"

/* At most so many rows are read together. */
enum { PICTURE_ROWS = 16 };

/* A group of codes: its first bit in the data, and the slot which has its tables if this
 * says so, too */
typedef struct {
	uint32_t start;
	int slot;
} Group;

/* Room for the tables of a group. In front of those of the codes are the ones for the loop.
 * line: the last line of tiles that needed them, or -1 */
typedef struct {
	int group;
	int line;
} Slot;

/* The tiles of a picture, and the groups of codes that they have */
typedef struct {
	int shift;                   /* A tile has 1 << shift pixels in both directions. */
	uint32_t across, tiles;      /* how many tiles there are, or 1 and 0 with a single group */
	uint16_t *index;             /* the group of each tile, or NULL */
	int count;
	Group *group;
	/* If there are more groups than slots, their codes are read again when a line of tiles
	 * needs them. There are enough slots for all groups of a line. */
	int slots, next;             /* how many, and which one may be the next to get another group */
	uint32_t slot_size, loop_size; /* in bytes */
	uint8_t *tables;
	Slot *slot;
} Groups;

/* The literals with which a pixel of the result is always opaque. The code that decides it is ALPHA, or GREEN if
 * colors have numbers. A copy and a color from the cache come from literals, too. */
typedef struct {
	int code;
	uint8_t there[LITERALS];
} OpaqueLiterals;

typedef struct {
	int w, h;
	uint32_t all;                /* the number of pixels */
	Style style;
	int look_up;                 /* how many bits a loop looks up */
	int plain;                   /* Red, blue and alpha never change inside of a group. */
	uint32_t constant;           /* what green parts are added to if they are alone */
	int opaque;                  /* The codes of all tiles have only such literals. */
	int never_zero;              /* And the color 0 isn't one of them. */
	int cache_bits;
	uint32_t *cache;
	uint32_t *colors;            /* These replace their numbers in the codes, or NULL. */
	Groups groups;

	/* There is memory for so many pixels. It has only the last ones of a large picture. */
	uint32_t room;
	int narrow;                  /* It's one byte for each, and not four. */
	uint8_t *pixels;
	uint32_t at;                 /* where the next one belongs */
	uint32_t done;               /* how many there are already */
	uint32_t lap;                /* What is needed later moves back by this much. */

	/* For the loop */
	Symbols symbols;
	Segment *segments;           /* of a row */
	int line;                    /* the line of tiles that has these segments */
	Repeats repeats;
} Vp8lPicture;

/* ---- In promises ---- */

/* A list of opaque literals, and whether a literal belongs to it. A symbol for something else does, too. */
#define OPAQUE_CODE(o) ((o)->code == GREEN || (o)->code == ALPHA)
#define OPAQUE_LITERALS(o) (object(o, sizeof(OpaqueLiterals)) && OPAQUE_CODE(o))
#define LITERAL_OPAQUE(l, o) ((l) < 0 || (l) >= LITERALS || (o)->there[(l) & 255])
#if defined CBMC && defined KNOWS_TABLES
/* Any symbol of the code that decides it, in the group with any number: -1 if it has fewer, and UNSEEN until somebody
 * has looked at this group */
enum { UNSEEN = -2 };
extern int any_number, any_listed, its_literal;
#define LITERAL_IN(c) (any_listed >= 0 && any_listed < (c)->count ? (c)->entries[any_listed] >> 4 : -1)
#define LITERAL_OF(codes, o) ((o)->code == GREEN ? LITERAL_IN(&(codes)[GREEN]) : LITERAL_IN(&(codes)[ALPHA]))
#define OPAQUE_SO_FAR(p, o) (!(p)->opaque || ((o) != NULL && LITERAL_OPAQUE(its_literal, o)))
#define ONLY_OPAQUE(p, o) ((o) == NULL ? !(p)->opaque && !(p)->never_zero : \
	(!(p)->opaque || LITERAL_OPAQUE(its_literal, o)) && !(p)->never_zero == (!(p)->opaque || (o)->there[0]))
#define LITERAL_NOTE , its_literal
#else
#define ONLY_OPAQUE(p, o) 1
#define LITERAL_NOTE
#endif

/* Can the picture have more groups than there are surely tables for? Only then, or if a request for memory fails, a valid one
 * gets 413. A file that wants to pass this on defines KNOWS_GROUPS. */
#if defined CBMC && defined KNOWS_GROUPS
extern int many_groups;
#define TOO_MANY_GROUPS (many_groups != 0)
#define GROUPS_NOTE , many_groups
#else
#define TOO_MANY_GROUPS 1
#define GROUPS_NOTE
#endif

#if defined CBMC && defined KNOWS_TABLES
/* Tables stay as they were built until a loop has read the pixels of all tiles that need them. The proofs look at any
 * byte of any slot: which group it was built for (-1 before that), and what it was then. */
anything(any_slot);
extern int its_group;
anything(any_byte);
extern uint8_t its_byte;
/* The slot that find_group() has found. And for any tile of the line, its slot. */
extern int found_slot, its_slot;
/* The number of its group */
extern int its_number;
/* For functions that find the segments of a line */
#define TILE_NOTES , whole(tile_tables), whole(tile_groups), whole(segment_groups), whole(segment_begins), tiled ALSO(segments_say)
#define TABLE_NOTES , its_group, its_byte, tables_lost, found_slot, its_slot, its_number ALSO(slot_codes) ALSO(slot_loops) ALSO(group_says)
#define TABLE_NOTES_IF(when) ; when: its_color; when: followed; when: bits_before; when: STEPS_CHANGE; when: its_number; when: its_group; when: its_byte; when: tables_lost; when: found_slot; when: its_slot; when: whole(tile_tables); when: whole(tile_groups); when: whole(segment_groups); when: whole(segment_begins); when: tiled ALSO(segments_say) ALSO(slot_codes) ALSO(slot_loops) ALSO(group_says)
#define SLOT_IS_ANY(p) (any_slot >= 0 && any_slot < (p)->groups.slots && any_byte >= 0 && (uint32_t) any_byte < (p)->groups.slot_size)
#define ANY_TABLE_BYTE(p) (p)->groups.tables[PRODUCT(any_slot, (p)->groups.slot_size) + any_byte]
#define TABLE_STAYS(p) ((!SLOT_IS_ANY(p) || ((p)->groups.slot[any_slot].group == its_group && (its_group < 0 || ANY_TABLE_BYTE(p) == its_byte))) && SLOT_CODES(p) && SLOT_LOOPS(p))
/* The tables in each slot say what the codes of its group do: those for a single symbol, and those for the loop. */
extern _Bool slot_codes, slot_loops;
/* And the ones that the simple function has found, for a single symbol */
extern _Bool group_says;
#define SLOT_GROUP(p) (p)->groups.slot[any_slot].group
#define SLOT_TABLES(p) ((p)->groups.tables + PRODUCT(any_slot, (p)->groups.slot_size))
#define SLOT_EMPTY(p) (tables_lost || !SLOT_IS_ANY(p) || SLOT_GROUP(p) < 0)
#define SLOT_CODES(p) CLOSED(slot_codes, SLOT_EMPTY(p) || CODES_SAY((const uint16_t *) (SLOT_TABLES(p) + (p)->groups.loop_size), CACHED_COLORS(p), NO_TABLES(p), (p)->constant, SLOT_GROUP(p)))
#define SLOT_LOOPS(p) ((p)->style == SIMPLE || CLOSED(slot_loops, SLOT_EMPTY(p) || ((!HAS_GREEN(p) || CONSTANTS_SAY((p)->constant, SLOT_GROUP(p))) && \
	LOOP_SAYS(SLOT_TABLES(p), (p)->style, (p)->look_up, SLOT_GROUP(p), (p)->w))))
#define ONE_COLOR(codes) ((codes)[RED].count == 1 && (codes)[BLUE].count == 1 && (codes)[ALPHA].count == 1)
#define CONSTANT_OF(codes) ((uint32_t) ((codes)[ALPHA].entries[0] >> 4) << 24 | (uint32_t) ((codes)[RED].entries[0] >> 4) << 16 | (codes)[BLUE].entries[0] >> 4)
/* The codes of a group have the constant parts of the picture, if there are some. */
#define CONSTANT_RIGHT(p, codes) (!(HAS_GREEN(p) || NO_TABLES(p)) || (ONE_COLOR(codes) && CONSTANT_OF(codes) == (p)->constant))
/* An old pixel is still in memory, at its place and behind the lap, see vp8l-symbols.h. */
#define PIXEL_NOTE , its_color, followed, bits_before, STEPS_CHANGE
/* The pixels that read_small_picture() gives are those of any picture, unless something is wrong with that. Then the program says so. */
#define SMALL_FOLLOWED(b, pixels, size) (tables_lost || (followed && (steps.wrong || (steps.done == (size) && steps.all == (size) && steps.at == (b)->at && steps.part == STEP_GREEN && \
	(any_old < 0 || (uint32_t) any_old >= (size) || any_channel < 0 || any_channel > 3 || ((const uint8_t *) (pixels))[4 * (uint32_t) any_old + any_channel] == (uint8_t) (picture[any_old] >> 8 * any_channel))))))
/* The program is at the first pixel of the large picture, unless that has a loop which doesn't tell the program what it reads. */
#define LARGE_BEGINS(b, p) (PICTURE_FOLLOWED(b, p) && (tables_lost || !IS_TOLD((p)->style) || (followed && !steps.wrong)))
/* And it runs until the last one. */
#define STILL_FOLLOWED(old, style) ((!old(followed) || followed || tables_lost || !IS_TOLD(style)) && (!old(tables_lost) || tables_lost))
#define GONE(p) ((p)->done - (p)->at)
#define LAP_NOW(p) ((p)->done > (p)->at ? PIXEL_SIZE((p)->style) * (p)->lap : 0)
#define PIXELS_STAY(p) OLD_STAYS((p)->style, (p)->pixels, GONE(p), LAP_NOW(p), PIXEL_SIZE((p)->style) * (p)->at, PIXEL_SIZE((p)->style) * (p)->at)
/* Its color doesn't change, but has all parts as soon as the loop for green ones is left. */
#define WAS_GREEN(p) (before((p)->style) == GREEN_AND_CACHE && (p)->style == SIMPLE)
#define COLOR_SAME(p) (any_old < 0 || (uint32_t) any_old >= before((p)->done) || its_color == (WAS_GREEN(p) ? (p)->constant | (before(its_color) & 255) << 8 : before(its_color)))
/* The group of a tile of a line of them */
#define FIRST_TILE(g, line) PRODUCT(line, (g).across)
#define GROUP_NUMBER(g, i) ((i) < (uint32_t) (g).count ? (int) (i) : 0)
#define TILE_GROUP(g, line) GROUP_NUMBER(g, (g).index[FIRST_TILE(g, line) + any_tile])
#define SLOT_HAS(k, number) (tables_lost || any_slot != (k) || any_byte < 0 || (uint32_t) any_byte >= p->groups.slot_size || its_group == (number))
#define SEGMENT_AT(p, i, k) ((k) >= 0 && (k) < (p)->groups.slots && (p)->segments[i].group == PRODUCT(k, (p)->groups.slot_size))
/* A picture without tiles has a single group in the first slot. */
#define SINGLE_RIGHT(p) ((p)->groups.tiles || SLOT_HAS(0, 0))
#define TILE_AT(p, k) ((k) >= 0 && (k) < (p)->groups.slots && tile_tables[any_tile] == PRODUCT(k, (p)->groups.slot_size))
#define TILE_SHIFT(p) ((p)->groups.tiles ? (p)->groups.shift : 14)
/* Where the segments of the line are, and which tables its tiles have */
#define PLACES_FOUND(p) ((p)->symbols.w == (uint32_t) (p)->w && (p)->symbols.shift == TILE_SHIFT(p) && ((p)->groups.tiles == 0 ? \
	(p)->symbols.count == 1 && SEGMENTS_KNOWN(&(p)->symbols, (p)->segments, (p)->style) && tile_tables[0] == 0 && tile_groups[0] == 0 : \
	(p)->line < 0 || SEGMENTS_KNOWN(&(p)->symbols, (p)->segments, (p)->style)))
#define TABLES_FOUND(p) ((p)->groups.tiles == 0 ? SLOT_HAS(0, 0) : \
	(p)->line < 0 || any_tile < 0 || any_tile >= (int) (p)->groups.across || (TILE_AT(p, its_slot) && tile_groups[any_tile] == (uint32_t) its_number && its_number >= 0 && SLOT_HAS(its_slot, its_number)))
#define SEGMENTS_RIGHT(p) (PLACES_FOUND(p) && TABLES_FOUND(p))
#ifdef OPAQUE
/* With "cases OPAQUE:1", for functions that only pass this on. What is true for any such table is also true for the one that says for which lines
 * and numbers it holds. They don't change the tiles. */
static _Bool any_facts[__CPROVER_constant_infinity_uint];
#define NUMBER_RIGHT(p) ((p)->line < 0 || any_facts[(uint64_t) (uint32_t) (p)->line << 32 | (uint32_t) its_number])
#else
#define NUMBER_RIGHT(p) ((p)->groups.tiles == 0 || (p)->line < 0 || any_tile < 0 || any_tile >= (int) (p)->groups.across || \
	its_number == TILE_GROUP((p)->groups, (p)->line))
#endif
#else
#define TILE_NOTES
#define TABLE_NOTES
#define TABLE_NOTES_IF(when)
#define PIXEL_NOTE
#define CACHE_CHANGES
#define SMALL_FOLLOWED(b, pixels, size) 1
#define PICTURE_FOLLOWED(b, p) 1
#define LARGE_BEGINS(b, p) 1
#define STILL_FOLLOWED(old, style) 1
#define PIXELS_STAY(p) 1
#define COLOR_SAME(p) 1
#define TABLE_STAYS(p) 1
#define SINGLE_RIGHT(p) 1
#define SEGMENTS_RIGHT(p) 1
#define NUMBER_RIGHT(p) 1
#endif

#define HAS_GREEN(p) ((p)->style == ONLY_GREEN || (p)->style == GREEN_AND_CACHE)
/* With a single group, constant parts of a color have no bits to read. The loops for whole colors don't know that. */
#define NO_TABLES(p) (!(p)->groups.tiles && (p)->plain)
#define COLORS_READ(p) ((p)->style == SIMPLE || HAS_GREEN(p) || !NO_TABLES(p))
/* The first distances are those of the picture, in bytes. */
#define NEAR_RIGHT(p) ((p)->w >= 1 && (p)->w <= VP8L_MOST_SIDE && \
	NEAR_SAYS((p)->symbols.near, HAS_GREEN(p) ? 1u : 4u, (p)->w))
#define CACHED_COLORS(p) ((p)->cache_bits ? 1 << (p)->cache_bits : 0)
#define PICTURE_SIDES(p) ((p)->w >= 1 && (p)->w <= VP8L_MOST_SIDE && (p)->h >= 1 && (p)->h <= VP8L_MOST_SIDE && \
	(p)->all == PRODUCT((p)->h, (p)->w) && (p)->all >= 1 && (p)->all <= 1 << 30)
#define PIXEL_BYTES(p) ((p)->narrow ? (p)->room : 4 * (p)->room)
/* All pixels stay in memory, or there is room for a lap and the longest copy. */
#define PLACES_RIGHT(p) ((p)->lap ? (p)->lap == WHOLE_LAP && (p)->room <= 1 << 21 && (p)->lap + 4 * LONGEST_COPY <= (p)->room : (p)->room == (p)->all && (p)->all <= 1 << 26)
#define PROGRESS_RIGHT(p) ((p)->done <= (p)->all && (p)->at <= (p)->room && ((p)->at == (p)->done || ((p)->lap && (p)->at >= LONGEST_COPY && (p)->at < (p)->done)))
#define LOOK_UP_RIGHT(p) ((p)->style == SIMPLE || (p)->look_up == 8 || (p)->look_up == MOST_LOOP_BITS)
#define STYLE_RIGHT(p) ((p)->style >= SIMPLE && (p)->style <= GREEN_AND_CACHE && LOOK_UP_RIGHT(p) && \
	((p)->style == SIMPLE || (CACHED((p)->style) == ((p)->cache_bits > 0) && \
		(p)->groups.loop_size == LOOP_TABLES_SIZE((p)->style, (p)->look_up))))
#define NEXT_RIGHT(p) ((p)->groups.next >= 0 && (p)->groups.next < (p)->groups.slots)
#define SLOTS_RIGHT(p) (STYLE_RIGHT(p) && NEXT_RIGHT(p) && ((p)->style == SIMPLE || NEAR_RIGHT(p)) && \
	(p)->cache_bits >= 0 && (p)->cache_bits <= MOST_CACHE_BITS && \
	(p)->groups.count >= 1 && (p)->groups.count <= 1 << 16 && (p)->groups.slots >= 1 && (p)->groups.slots <= 1 << 12 && \
	(p)->groups.loop_size <= 20 << MOST_LOOP_BITS && (p)->groups.loop_size % 2 == 0 && \
	(p)->groups.slot_size == (p)->groups.loop_size + 2 * (CODES_ROOM + CACHED_COLORS(p)))
/* A line of tiles has all columns, and there are as many lines as the rows need. */
#define LINES_OF_TILES(p) ((((uint32_t) (p)->h - 1) >> (p)->groups.shift) + 1)
#define TILES_COMPLETE(p) ((p)->groups.tiles == 0 || ((p)->groups.across == (((uint32_t) (p)->w - 1) >> (p)->groups.shift) + 1 && \
	(p)->groups.tiles == PRODUCT(LINES_OF_TILES(p), (p)->groups.across)))
#define TILES_KNOWN(p) ((p)->groups.shift >= ((p)->groups.tiles ? 2 : 0) && (p)->groups.shift <= 9 && TILES_COMPLETE(p) && (p)->groups.across >= 1 && (p)->groups.across <= 1 << 12 && \
	(p)->groups.tiles <= 1 << 25 && ((p)->groups.tiles == 0 || (p)->groups.tiles >= (p)->groups.across))
#define TABLES_FIT(p) (PRODUCT((p)->groups.slots, (p)->groups.slot_size) <= 1 << 23 && PRODUCT((p)->groups.slots, (p)->groups.slot_size) >= (p)->groups.slot_size)
#define TABLES_KNOWN(p) (SLOTS_RIGHT(p) && TILES_KNOWN(p) && TABLES_FIT(p))
#define TABLES_RIGHT(needs, p, when) needs(!(when) || TABLES_KNOWN(p)) TABLES_THERE(needs, p, when)
#define TABLES_THERE(needs, p, when) \
	needs(!(when) || object((p)->groups.tables, PRODUCT((p)->groups.slots, (p)->groups.slot_size))) \
	needs(!(when) || object((p)->groups.slot, sizeof(Slot) * (p)->groups.slots)) \
	needs(!(when) || object((p)->groups.group, sizeof(Group) * (p)->groups.count)) \
	needs(!(when) || TABLE_STAYS(p))
#define EXTRAS_RIGHT(needs, p, when) \
	needs(!(when) || ((p)->groups.tiles ? object((p)->groups.index, sizeof(uint16_t) * (p)->groups.tiles) : missing((p)->groups.index))) \
	needs(!(when) || ((p)->cache_bits ? object((p)->cache, 4 * CACHE_ENTRIES) : missing((p)->cache)))
#define COLORS_RIGHT(needs, p, when) needs(!(when) || (p)->colors == NULL || object((p)->colors, 1024))
/* What a loop knows besides of the bits and places */
#define LOOP_NUMBERS(p) ((p)->symbols.last_group == PRODUCT((p)->groups.slots, (p)->groups.slot_size) - (p)->groups.slot_size && \
	(p)->groups.slot_size <= PRODUCT((p)->groups.slots, (p)->groups.slot_size) && \
	(p)->symbols.count >= 1 && (p)->symbols.count <= (int) (p)->groups.across && (p)->symbols.next >= 0 && (p)->symbols.next < (p)->symbols.count && \
	NEAR_RIGHT(p) && (p)->symbols.constant == (p)->constant && (p)->symbols.green_room == GREEN_ROOM + CACHED_COLORS(p) && (p)->symbols.cache_shift == 32 - (p)->cache_bits)
/* All that is known about its numbers. Reading needs this and gives it back, so that more can be
 * read. That includes those which never change, because then nobody has to tell which ones do. */
#define PICTURE_STATE(p) (COLORS_READ(p) && PICTURE_SIDES(p) && PLACES_RIGHT(p) && TABLES_KNOWN(p) && PROGRESS_RIGHT(p) && \
	!!(p)->narrow == ((p)->style == ONLY_GREEN) && ((p)->style == SIMPLE || ((p)->segments != NULL && LOOP_NUMBERS(p))))
/* A complete picture whose pixels can be read */
#define PICTURE_RIGHT(needs, p, when) \
	needs(!(when) || PICTURE_STATE(p)) \
	TABLES_THERE(needs, p, when) \
	EXTRAS_RIGHT(needs, p, when) \
	needs(!(when) || object((p)->pixels, PIXEL_BYTES(p) + BYTES_BEHIND)) \
	needs(!(when) || (PIXELS_STAY(p) && SINGLE_RIGHT(p))) \
	needs(!(when) || ((p)->style == SIMPLE && (p)->segments == NULL) || object((p)->segments, sizeof(Segment) * (p)->groups.across)) \
	needs(!(when) || (p)->style == SIMPLE || SEGMENTS_RIGHT(p)) \
	needs(!(when) || (p)->style == SIMPLE || NUMBER_RIGHT(p))
/* What reading changes. In a loop, each condition can only have one place. */
#define PICTURE_CHANGES(p, when) when: (p)->style; when: (p)->at; when: (p)->done; when: (p)->line; when: (p)->symbols; when: (p)->repeats; \
	when: whole((p)->pixels); when: (p)->groups.next; when: whole((p)->groups.tables); when: whole((p)->groups.slot); when: whole((p)->groups.group); \
	(when) && (p)->cache != NULL: whole((p)->cache); (when) && (p)->segments != NULL: whole((p)->segments) TABLE_NOTES_IF(when)
#define PICTURE_BLOCKS(what, p) what((p)->cache) && what((p)->colors) && what((p)->groups.index) && what((p)->groups.tables) && \
	what((p)->groups.slot) && what((p)->groups.group) && what((p)->pixels) && what((p)->segments)

/* ---- Functions ---- */

/* Read a whole small picture, which has a single group. The caller frees the pixels. NULL
 * if the data is damaged or there is not enough memory. The status says which one. */
uint32_t *read_small_picture(Vp8lBits *b, int w, int h, int *status)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(status, sizeof(int)))
	needs(w >= 1 && w <= 1 << 12 && h >= 1 && h <= 1 << 12)
	writes(b->at, *status, heap TABLE_NOTES LITERAL_NOTE PIXEL_NOTE GROUPS_NOTE ALSO(segments_say))
	gives(*status == 0 || (*status == 413 && heap_can_fail) || *status == 422)
	gives(PRODUCT(h, w) >= 1 && PRODUCT(h, w) <= 1 << 25)
	gives(*status ? missing(returned) : object(returned, 4 * PRODUCT(h, w)))
	gives(*status || SMALL_FOLLOWED(b, returned, PRODUCT(h, w)))
);

/* How many groups may be read again for all pictures of a file together, with so many pixels in all
 * of its frames? Small changes of a large canvas don't allow more than the largest animation of
 * whole frames. This is the rule in native/proofs/Spec/Limits.lean. */
INLINE uint32_t
most_again(uint32_t pixels, int frames)
PROMISE(needs(pixels <= 1 << 28 && frames >= 1 && frames <= 1000) writes() gives(returned <= 1 << 28))
{
	const uint64_t all = (uint64_t) pixels * frames;
	return 4096 + (uint32_t) ((all < MOST_FRAME_PIXELS ? all : MOST_FRAME_PIXELS) / 1024);
}

/* Read everything in front of the pixels of the large picture. With `colors`, the codes
 * can get these instead of their numbers. Then they belong to the picture. `opaque` can be
 * NULL, and then p->opaque becomes 0. `again` is how
 * many groups may be read again, and becomes what is left of it. Returns 0, or 413 or 422,
 * and the picture has no memory then. */
int open_main_picture(Vp8lBits *b, Vp8lPicture *p, int w, int h, uint32_t *colors, const OpaqueLiterals *opaque, uint32_t *again)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE && (colors == NULL || object(colors, 1024)))
	needs(object(again, sizeof(uint32_t)) && (opaque == NULL || OPAQUE_LITERALS(opaque)))
	writes(b->at, *p, *again, heap TABLE_NOTES TILE_NOTES LITERAL_NOTE PIXEL_NOTE GROUPS_NOTE)
	gives(returned == 0 || (returned == 413 && (heap_can_fail || TOO_MANY_GROUPS)) || returned == 422)
	gives(returned ? PICTURE_BLOCKS(missing, p) : p->w == w && p->h == h && p->at == 0 && p->done == 0 && LARGE_BEGINS(b, p))
	PICTURE_RIGHT(gives, p, !returned)
	gives(returned || (colors != NULL && !p->cache_bits ? points(p->colors, colors) : missing(p->colors)))
	gives(returned || ONLY_OPAQUE(p, opaque))
);

/* Read `count` rows from y on, which are the next ones. Returns the place of the first one
 * among the pixels, in bytes, or -1 if the data is damaged. The rows have no gaps. */
#define ROWS_BEFORE(p, y) ((p)->done >= PRODUCT(y, (p)->w) && (p)->done - PRODUCT(y, (p)->w) <= (p)->at)
/* The reader can already have produced part of this strip while
 * finishing a copy. Its first byte is relative to the current lap,
 * in the format used on return, even if the reader just left a loop. */
#define ROWS_FIRST(p, place, y) (ROWS_BEFORE(p, y) && (uint32_t) (place) == \
	(HAS_GREEN(p) ? 1u : 4u) * ((p)->at - ((p)->done - PRODUCT(y, (p)->w))))
#define ROWS_AT(p, place, count) ((place) >= 0 && (HAS_GREEN(p) ? \
	PRODUCT(count, (p)->w) <= (p)->room && (uint32_t) (place) <= (p)->room - PRODUCT(count, (p)->w) : \
	(place) % 4 == 0 && PRODUCT(count, (p)->w) <= (p)->room && (uint32_t) (place) <= 4 * (p)->room - 4 * PRODUCT(count, (p)->w)))
int read_picture_rows(Vp8lBits *b, Vp8lPicture *p, int y, int count)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(y >= 0 && count >= 1 && count <= PICTURE_ROWS && y <= p->h - count && ROWS_BEFORE(p, y) && PICTURE_FOLLOWED(b, p))
	writes(b->at; PICTURE_CHANGES(p, 1))
	gives(returned < 0 || (PICTURE_STATE(p) && ROWS_BEFORE(p, y + count)))
	gives(returned < 0 || ROWS_AT(p, returned, count))
	gives(returned == -1 || (returned >= 0 && ROWS_FIRST(p, returned, y)))
	gives(returned < 0 || (PIXELS_STAY(p) && COLOR_SAME(p)))
	gives(returned < 0 || (PICTURE_FOLLOWED(b, p) && STILL_FOLLOWED(before, before(p->style))))
	gives(returned < 0 || (TABLE_STAYS(p) && SINGLE_RIGHT(p) && (p->style == SIMPLE || (SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p)))))
);

/* Free everything that belongs to it. */
void free_picture(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	needs(OWNED(p->cache)) needs(OWNED(p->colors)) needs(OWNED(p->groups.index)) needs(OWNED(p->groups.tables))
	needs(OWNED(p->groups.slot)) needs(OWNED(p->groups.group)) needs(OWNED(p->pixels)) needs(OWNED(p->segments))
	writes(*p, heap ALSO(slot_codes) ALSO(slot_loops) ALSO(segments_say) CACHE_CHANGES)
	frees(p->cache, p->colors, p->groups.index, p->groups.tables, p->groups.slot, p->groups.group, p->pixels, p->segments)
	gives(PICTURE_BLOCKS(missing, p))
);

/* Is there one byte for each pixel, the green one? */
INLINE int
has_green(const Vp8lPicture *p)
{
	return HAS_GREEN(p);
}

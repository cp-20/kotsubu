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

typedef struct {
	int w, h;
	uint32_t all;                /* the number of pixels */
	Style style;
	int look_up;                 /* how many bits a loop looks up */
	int plain;                   /* Red, blue and alpha never change inside of a group. */
	uint32_t constant;           /* what green parts are added to if they are alone */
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
} Vp8lPicture;

/* ---- In promises ---- */

#define CACHED_COLORS(p) ((p)->cache_bits ? 1 << (p)->cache_bits : 0)
#define PICTURE_SIDES(p) ((p)->w >= 1 && (p)->w <= VP8L_MOST_SIDE && (p)->h >= 1 && (p)->h <= VP8L_MOST_SIDE && \
	(p)->all == PRODUCT((p)->h, (p)->w) && (p)->all >= 1 && (p)->all <= 1 << 30)
#define PIXEL_BYTES(p) ((p)->narrow ? (p)->room : 4 * (p)->room)
/* All pixels stay in memory, or there is room for a lap and the longest copy. */
#define PLACES_RIGHT(p) ((p)->lap ? (p)->lap <= 1 << 20 && (p)->room <= 1 << 21 && (p)->lap + 4 * LONGEST_COPY <= (p)->room : (p)->room == (p)->all && (p)->all <= 1 << 26)
#define PROGRESS_RIGHT(p) ((p)->done <= (p)->all && (p)->at <= (p)->room && ((p)->at == (p)->done || ((p)->lap && (p)->at >= 1 && (p)->at < (p)->done)))
#define LOOK_UP_RIGHT(p) ((p)->style == SIMPLE || (p)->look_up == 8 || (p)->look_up == LARGE_LOOK_UP((p)->style))
#define STYLE_RIGHT(p) ((p)->style >= SIMPLE && (p)->style <= GREEN_AND_CACHE && LOOK_UP_RIGHT(p) && \
	((p)->style == SIMPLE || (CACHED((p)->style) == ((p)->cache_bits > 0) && \
		(p)->groups.loop_size == LOOP_TABLES_SIZE((p)->style, (p)->look_up))))
#define NEXT_RIGHT(p) ((p)->groups.next >= 0 && (p)->groups.next < (p)->groups.slots)
#define SLOTS_RIGHT(p) (STYLE_RIGHT(p) && NEXT_RIGHT(p) && \
	(p)->cache_bits >= 0 && (p)->cache_bits <= MOST_CACHE_BITS && \
	(p)->groups.count >= 1 && (p)->groups.count <= 1 << 16 && (p)->groups.slots >= 1 && (p)->groups.slots <= 1 << 12 && \
	(p)->groups.loop_size <= 20 << MOST_LOOP_BITS && (p)->groups.loop_size % 2 == 0 && \
	(p)->groups.slot_size == (p)->groups.loop_size + 2 * (CODES_ROOM + CACHED_COLORS(p)))
#define TILES_KNOWN(p) ((p)->groups.shift >= 0 && (p)->groups.shift <= 9 && (p)->groups.across >= 1 && (p)->groups.across <= 1 << 12 && \
	(p)->groups.tiles <= 1 << 25 && ((p)->groups.tiles == 0 || (p)->groups.tiles >= (p)->groups.across))
#define TABLES_FIT(p) (PRODUCT((p)->groups.slots, (p)->groups.slot_size) <= 1 << 23 && PRODUCT((p)->groups.slots, (p)->groups.slot_size) >= (p)->groups.slot_size)
#define TABLES_KNOWN(p) (SLOTS_RIGHT(p) && TILES_KNOWN(p) && TABLES_FIT(p))
#define TABLES_RIGHT(needs, p, when) needs(!(when) || TABLES_KNOWN(p)) TABLES_THERE(needs, p, when)
#define TABLES_THERE(needs, p, when) \
	needs(!(when) || object((p)->groups.tables, PRODUCT((p)->groups.slots, (p)->groups.slot_size))) \
	needs(!(when) || object((p)->groups.slot, sizeof(Slot) * (p)->groups.slots)) \
	needs(!(when) || object((p)->groups.group, sizeof(Group) * (p)->groups.count))
#define EXTRAS_RIGHT(needs, p, when) \
	needs(!(when) || ((p)->groups.tiles ? object((p)->groups.index, sizeof(uint16_t) * (p)->groups.tiles) : missing((p)->groups.index))) \
	needs(!(when) || ((p)->cache_bits ? object((p)->cache, 4 * CACHE_ENTRIES) : missing((p)->cache)))
#define COLORS_RIGHT(needs, p, when) needs(!(when) || (p)->colors == NULL || object((p)->colors, 1024))
/* What a loop knows besides of the bits and places */
#define LOOP_NUMBERS(p) ((p)->symbols.last_group <= PRODUCT((p)->groups.slots, (p)->groups.slot_size) - (p)->groups.slot_size && \
	(p)->groups.slot_size <= PRODUCT((p)->groups.slots, (p)->groups.slot_size) && \
	(p)->symbols.count >= 1 && (p)->symbols.count <= (int) (p)->groups.across && (p)->symbols.next >= 0 && (p)->symbols.next < (p)->symbols.count && \
	(p)->symbols.green_room == GREEN_ROOM + CACHED_COLORS(p) && (p)->symbols.cache_shift == 32 - (p)->cache_bits)
/* All that is known about its numbers. Reading needs this and gives it back, so that more can be
 * read. That includes those which never change, because then nobody has to tell which ones do. */
#define PICTURE_STATE(p) (PICTURE_SIDES(p) && PLACES_RIGHT(p) && TABLES_KNOWN(p) && PROGRESS_RIGHT(p) && \
	!!(p)->narrow == ((p)->style == ONLY_GREEN) && ((p)->style == SIMPLE || ((p)->segments != NULL && LOOP_NUMBERS(p))))
/* A complete picture whose pixels can be read */
#define PICTURE_RIGHT(needs, p, when) \
	needs(!(when) || PICTURE_STATE(p)) \
	TABLES_THERE(needs, p, when) \
	EXTRAS_RIGHT(needs, p, when) \
	needs(!(when) || object((p)->pixels, PIXEL_BYTES(p) + BYTES_BEHIND)) \
	needs(!(when) || ((p)->style == SIMPLE && (p)->segments == NULL) || object((p)->segments, sizeof(Segment) * (p)->groups.across))
/* What reading changes. In a loop, each condition can only have one place. */
#define PICTURE_CHANGES(p, when) when: (p)->style; when: (p)->at; when: (p)->done; when: (p)->line; when: (p)->symbols; \
	when: whole((p)->pixels); when: (p)->groups.next; when: whole((p)->groups.tables); when: whole((p)->groups.slot); when: whole((p)->groups.group); \
	(when) && (p)->cache != NULL: whole((p)->cache); (when) && (p)->segments != NULL: whole((p)->segments)
#define PICTURE_BLOCKS(what, p) what((p)->cache) && what((p)->colors) && what((p)->groups.index) && what((p)->groups.tables) && \
	what((p)->groups.slot) && what((p)->groups.group) && what((p)->pixels) && what((p)->segments)

/* ---- Functions ---- */

/* Read a whole small picture, which has a single group. The caller frees the pixels. NULL
 * if the data is damaged or there is not enough memory. The status says which one. */
uint32_t *read_small_picture(Vp8lBits *b, int w, int h, int *status)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(status, sizeof(int)))
	needs(w >= 1 && w <= 1 << 12 && h >= 1 && h <= 1 << 12)
	writes(b->at, *status, heap)
	gives(*status == 0 || *status == 413 || *status == 422)
	gives(PRODUCT(h, w) >= 1 && PRODUCT(h, w) <= 1 << 25)
	gives(*status ? missing(returned) : object(returned, 4 * PRODUCT(h, w)))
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
 * can get these instead of their numbers. Then they belong to the picture. `again` is how
 * many groups may be read again, and becomes what is left of it. Returns 0, or 413 or 422,
 * and the picture has no memory then. */
int open_main_picture(Vp8lBits *b, Vp8lPicture *p, int w, int h, uint32_t *colors, uint32_t *again)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE && (colors == NULL || object(colors, 1024)))
	needs(object(again, sizeof(uint32_t)))
	writes(b->at, *p, *again, heap)
	gives(returned == 0 || returned == 413 || returned == 422)
	gives(returned ? PICTURE_BLOCKS(missing, p) : p->w == w && p->h == h && p->at == 0 && p->done == 0)
	PICTURE_RIGHT(gives, p, !returned)
	gives(returned || (colors != NULL && !p->cache_bits ? points(p->colors, colors) : missing(p->colors)))
);

/* Read `count` rows from y on, which are the next ones. Returns the place of the first one
 * among the pixels, in bytes, or -1 if the data is damaged. The rows have no gaps. */
#define ROWS_BEFORE(p, y) ((p)->done >= PRODUCT(y, (p)->w) && (p)->done - PRODUCT(y, (p)->w) <= (p)->at)
#define HAS_GREEN(p) ((p)->style == ONLY_GREEN || (p)->style == GREEN_AND_CACHE)
#define ROWS_AT(p, place, count) ((place) >= 0 && (HAS_GREEN(p) ? \
	PRODUCT(count, (p)->w) <= (p)->room && (uint32_t) (place) <= (p)->room - PRODUCT(count, (p)->w) : \
	(place) % 4 == 0 && PRODUCT(count, (p)->w) <= (p)->room && (uint32_t) (place) <= 4 * (p)->room - 4 * PRODUCT(count, (p)->w)))
int read_picture_rows(Vp8lBits *b, Vp8lPicture *p, int y, int count)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(y >= 0 && count >= 1 && count <= PICTURE_ROWS && y <= p->h - count && ROWS_BEFORE(p, y))
	writes(b->at; PICTURE_CHANGES(p, 1))
	gives(returned < 0 || (PICTURE_STATE(p) && ROWS_BEFORE(p, y + count)))
	gives(returned < 0 || ROWS_AT(p, returned, count))
);

/* Free everything that belongs to it. */
void free_picture(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	needs(OWNED(p->cache)) needs(OWNED(p->colors)) needs(OWNED(p->groups.index)) needs(OWNED(p->groups.tables))
	needs(OWNED(p->groups.slot)) needs(OWNED(p->groups.group)) needs(OWNED(p->pixels)) needs(OWNED(p->segments))
	writes(*p, heap)
	frees(p->cache, p->colors, p->groups.index, p->groups.tables, p->groups.slot, p->groups.group, p->pixels, p->segments)
	gives(PICTURE_BLOCKS(missing, p))
);

/* Is there one byte for each pixel, the green one? */
INLINE int
has_green(const Vp8lPicture *p)
{
	return HAS_GREEN(p);
}

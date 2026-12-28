/* What the decoder for lossy pictures knows between two rows of macroblocks. The
 * promises of its functions need all of this. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../contracts.h"
#include "../lines.h"
#include "../simd.h"

/* ---- Bools ---- */

/* One of the partitions of a frame */
typedef struct {
	const uint8_t *data;
	uint32_t at, end;            /* the next byte, and the place behind the last one */
	uint64_t value;              /* The next bits, from the highest one on. Behind them is a 1, and then zeros. */
	uint32_t range;              /* 128 to 255 */
	int missing;                 /* Did a bool need more than there is? */
} Bools;

/* What changes when bools are read, and what stays true */
#define READING(b) (b)->at, (b)->value, (b)->range, (b)->missing
#define PARTITION(b) ((b)->at <= (b)->end && (b)->end <= 1u << 28 && (b)->range >= 128 && (b)->range <= 255)
#define BOOLS(b) (object(b, sizeof(Bools)) && PARTITION(b) && object((b)->data, (b)->end))
/* The 1 behind the data is in the first byte, or already gone, and nothing can come behind it. So
 * the next bool would need bits that don't exist. */
#define NOTHING_LEFT(at, value, end) (!((value) << 8) && ((at) == (end) || !(value)))

/* ---- Levels ---- */

/* Kinds of blocks, in the order of the tables: those of a macroblock whose first
 * levels are in a block of their own, that block, colors, and all others */
enum { WITHOUT_FIRST, SECOND, COLOR, COMPLETE, KINDS };

/* The blocks of a macroblock in the order of the file: maybe one for all first
 * levels, 16 of brightness, and four of each color */
enum { FIRST_BRIGHTNESS = 1, FIRST_COLOR = 17, BLOCKS = 25 };

/* What the blocks add to the predictions: their levels at first, in the order of
 * the file, and then changes of the samples. All are zero again when the
 * macroblock was drawn. */
typedef struct {
	_Alignas(16) int16_t second[1][16];
	int16_t y[16][16], color[8][16];
	int parts;                   /* which parts get some: brightness has bit 0, and colors have bit 1 */
} Changes;

/* What is known about blocks: 2 bits for each one, from the lowest bits on */
typedef uint64_t Found;
enum { EMPTY, ONE, MANY };           /* nothing, only the first level, or more */

/* How large the steps between two levels are: for the first one of a block, and
 * for all others */
typedef uint16_t Steps[2];

/* The chances for the tokens at a place in a block: by the size of the level
 * before it, and then for each decision. There is room for 4 x 16. */
typedef uint8_t Chances[4][16];

/* The next 16 bits of a partition nearly always tell what the next level is. For
 * each range, place and context, a table has four answers to this question. The
 * right one is the last one whose least value isn't larger than these bits.
 *
 * An answer has this value in its upper half. The lower half has a level, the row
 * with the next question, and in its lowest bits by how many places the bits move.
 *
 * In a block, the range is even behind a level that isn't zero, because of its sign.
 * So there are half as many rows for these two contexts. */
typedef uint32_t Answer;
typedef struct {
	Answer zero, plus, minus;    /* 0, 1 and -1. If the bits are less than the first value, the block ends. */
	Answer large;                /* its row is one of the next table */
} Small;

/* For larger levels, without their sign. The rows only have the ranges. */
typedef struct {
	Answer two, three, four, huge;
} Large;

/* The numbers that say where to look can only be too large by less than what follows.
 * So any content of the tables is safe to use. */
enum { AFTER_ONE = 128, AFTER_LARGE = 192, ROWS = 256 };
typedef struct {
	Large large[8][3][128];      /* band, context, range */
	Small next[4][ROWS][2];      /* for the levels behind a first one: two bands each */
	Small first[4][128];         /* context, range. In place of context 3, see four_ends(). */
	Chances chances[8];
} Tables;

/* ---- Macroblocks ---- */

/* The samples of a macroblock in blocks of 4x4, each of them in column order */
typedef struct {
	vec y[16], color[8];         /* four of u, then four of v */
} Blocks;
/* So many bytes are in front of a sample there. Plane 0 is brightness, 1 is u, and 2 is v. Only the proofs need this. */
#define PLACE_IN_BLOCKS(plane, column, row) \
	(16 * (((plane) ? 12 + 4 * (plane) : 0) + (row) / 4 * ((plane) ? 2 : 4) + (column) / 4) + (column) % 4 * 4 + (row) % 4)

/* So many macroblocks are drawn before they get into the picture. The code for both together is too
 * long for the first caches of some processors. */
enum { DRAWN_AT_ONCE = 16 };

/* The samples next to a macroblock on one side: brightness, and eight of each
 * color */
typedef struct {
	uint8_t y[16], color[16];
} Border;

/* The samples between both sides */
typedef struct {
	uint8_t y, u, v;
} Corner;

/* The segment and the predictions of a macroblock */
typedef struct {
	uint8_t segment, skipped;
	uint8_t brightness, color;
	uint8_t small[16];
} Modes;

/* What the macroblocks below and on the right have to know */
typedef struct {
	Border samples;              /* before the edges are smoothed */
	uint8_t modes[4];
	Modes next;                  /* of the macroblock below */
	uint64_t full;               /* what its levels add to the contexts of their blocks */
} Neighbour;

/* What the loop filter does with a macroblock. Each number is there for 16 samples. */
typedef struct {
	vec outer, inner;            /* Larger differences at the edges of a macroblock, or inside of it, belong to the picture. */
	vec interior;                /* So do larger ones between two neighbours on the same side. */
	vec rough;                   /* With such a difference next to the edge, only the two samples at the edge change. */
	int level;                   /* 0 to 63. Nothing changes for 0. */
} Smoothing;

/* ---- The picture ---- */

/* The rows of a picture that are in memory. The plane of brightness starts with
 * row `first`, which is even. Both planes of colors have half the size in both
 * directions, so they start with row first / 2. */
typedef struct {
	const uint8_t *y;
	uint32_t u, v;               /* so many bytes behind the plane of brightness */
	int stride, color_stride;    /* These are longer than a row by 32 bytes or more. */
	int room;                    /* so many rows of brightness are in memory. One more row of each plane can be read. */
	int first, end;              /* The last finished row is the one before `end`. */
} Vp8Rows;

typedef struct {
	Vp8Rows rows;
	uint32_t size;               /* of the data */
	int h, across, down;         /* rows of samples, and macroblocks */
	/* ---- The header ---- */
	int has_map, has_skips;
	uint8_t segment_chances[3], skip_chance;
	int simple;                  /* Only brightness is smoothed, in a simple way. */
	Steps steps[4][KINDS];       /* for each segment */
	Smoothing smoothing[4][2];   /* for each segment: one prediction for all, and small ones */
	Chances chances[KINDS][8];
	Bools modes, parts[8];       /* all from the same data */
	int last_part;
	size_t bytes;                /* of all these parts */
	Tables *tables;              /* NULL if there are few levels */
	/* ---- Macroblocks ---- */
	Neighbour *above, left;      /* one more than there are columns */
	Corner corner;
	Changes *changes;            /* of each macroblock in this row, between reading its levels and drawing it */
	Blocks blocks[DRAWN_AT_ONCE]; /* of the macroblocks that were drawn, but aren't in the picture yet */
	/* ---- Finished rows, in macroblocks ---- */
	uint8_t *planes;             /* brightness, u and v */
	int room, first;             /* so many rows are there, from this one on */
	int kept, next;              /* The reader can want to see so many rows before the next one again. */
} Vp8Reader;

/* levels.c also proves that the levels are the right ones, with a second program next to the
 * reader. All other files prove without it that the memory is safe. */
#ifdef VP8_SAYS
#include "../proofs/memory/vp8.h"
#define VP8_MEANS(...) __VA_ARGS__
#define VP8_ALSO(...) , __VA_ARGS__
/* A number stands for the contents of a table. */
#define VP8_TABLE_BYTES(p, size) said_tables.row
#define VP8_CHANCE_BYTES(p, size) said_tables.chance
/* This is always the size, but CBMC doesn't see that. So it takes these bytes as one piece, wherever they are in a row of them.
 * Otherwise, each of them would be a change of its own. */
#define VP8_ALL_OF(c) bytes(c, sizeof(*(c)) * ((any_place & 15) < 16))
#else
#define VP8_MEANS(...)
#define VP8_ALSO(...)
#define VP8_TABLE_BYTES(p, size) bytes(p, size)
#define VP8_CHANCE_BYTES(p, size) bytes(p, size)
#define VP8_ALL_OF(c) *(c)
#define vp8_says_before(b, chance) ((void) 0)
#define vp8_says_after(b, one) ((void) 0)
#define vp8_says_filling(b) ((void) 0)
#define vp8_says_filled(b) ((void) 0)
#define vp8_says_tables() ((void) 0)
#define vp8_says_tables_end(t) ((void) 0)
#define vp8_says_row(band, context) ((void) 0)
#define vp8_says_blocks(large, contexts) ((void) 0)
#define vp8_says_end_at(tables) ((void) 0)
#define vp8_says_four_empty(b, value) ((void) 0)
#define vp8_says_block(i) ((void) 0)
#define vp8_says_block_end(i, levels) ((void) 0)
#define vp8_says_second(levels) ((void) 0)
#define vp8_says_transform(b, step, alone) ((void) 0)
#define vp8_says_transformed(b) ((void) 0)
#define vp8_says_changed(i) ((void) 0)
#define vp8_says_part_from(first) ((void) 0)
#define vp8_says_second_transform(levels, steps) ((void) 0)
#define vp8_says_firsts(blocks) ((void) 0)
#define vp8_says_macroblock(x, skipped, large, above, left) ((void) 0)
#define vp8_says_macroblock_end(x, large) ((void) 0)
#define vp8_says_any_column(d, x) ((void) 0)
#define vp8_says_waiting(x) ((void) 0)
#define vp8_says_drawing(d, x) ((void) 0)
#define vp8_says_draw(edge, mode, change) ((void) 0)
#define vp8_says_sample(samples) ((void) 0)
#define vp8_says_drew(i) ((void) 0)
#define vp8_says_undrawn() ((void) 0)
#define vp8_says_begins(b) ((void) 0)
#define vp8_says_again(b) ((void) 0)
#define vp8_says_new_row(b, part, parts) ((void) 0)
#define vp8_says_row_end() ((void) 0)
#endif

/* samples.c proves which samples each macroblock is drawn from, and where it goes, with another program. */
#ifdef VP8_SAMPLES_SAYS
#include "../proofs/memory/vp8-samples.h"
#define VP8_SAMPLES_MEANS(...) __VA_ARGS__
#define VP8_SAMPLES_ALSO(...) , __VA_ARGS__
#undef VP8_ALL_OF
#define VP8_ALL_OF(c) bytes(c, sizeof(*(c)) * ((any_sample & 15) < 16))
#else
#define VP8_SAMPLES_MEANS(...)
#define VP8_SAMPLES_ALSO(...)
#define vp8_says_picture() ((void) 0)
#define vp8_says_around_row(across) ((void) 0)
#define vp8_says_around_next(across) ((void) 0)
#define vp8_says_around_end(across) ((void) 0)
#define vp8_says_row_modes(d) ((void) 0)
#define vp8_says_row_parts(d, x) ((void) 0)
#define vp8_says_plane(b, colors) ((void) 0)
#define vp8_says_put(d, x) ((void) 0)
#define VP8_PLACES(d, call) call
#define vp8_says_stored(d) ((void) 0)
#define vp8_says_moved(d) ((void) 0)
#endif

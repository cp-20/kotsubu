/* Reduces pictures with the Lanczos kernel, see KERNEL_LANCZOS in resize.h.
 *
 * Most rows of a screenshot are the same as the one above, at least in large parts. So
 * the new columns are made in strips of 16, and each strip only gets the lines that differ
 * from the one above it in the pixels that the strip needs. A line is a source row, or a
 * row of blocks. Four of these lines become a group at once. All numbers of a group which
 * later get a weight for the same new row lie next to each other, so that no product
 * is wasted, and nothing has to change places in between.
 *
 * A new row is a sum of groups. Lines that were the same count with the sum of
 * their weights, which gives exactly the same result. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "planned.h"

/* In heic.wasm the resizer has only the ways which this reader needs, and no versions of loops for common numbers of weights.
 * That takes 30 KB less. Decoding takes much longer than resizing there. */
#ifdef HEIC
#define SLIM 1
#else
#define SLIM 0
#endif

/* Large reductions have two steps: first the average of blocks of the source, and then
 * Lanczos, which still reduces these to half their size or less. So the result is
 * almost the same, but it takes much less time. The first and the last block can have fewer
 * pixels, see block_count() in lanczos.h. They count so much less, in the middle of the pixels
 * that they have. */
enum { LANCZOS_ONE = 1 << 14 };    /* the sum of the weights of a new pixel, or a bit more */
typedef struct {
	int w, h;                  /* the pixels on its sides, or 1 for a small reduction */
	int bits;                  /* The sum of a block has so many bits more than a pixel. Opaque ones get up to 7. */
	int one;                   /* the sum of the weights for columns: LANCZOS_ONE * 2^bits / (w * h) */
} PixelBlock;
#define PIXEL_BLOCK(b) (((b).w == 1 && (b).h == 1 && (b).bits == 0) || \
	((b).w >= 2 && (b).w <= MOST_BLOCK && (b).h >= 2 && (b).h <= MOST_BLOCK && (b).bits >= 2 && (b).bits <= 7))

/* An odd number of pixels needs an odd side, so that both ends can lack the same. */
static inline int
side_of_blocks(int samples, int to)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SOURCE && to >= 1 && to <= MOST_SAMPLES)
	writes()
	gives(returned >= 1 && returned <= MOST_BLOCK && (returned == 1 || 2 * returned <= samples))
)
{
	const int most = between(1, samples / (2 * to), MOST_BLOCK);
	return most - (samples & ~most & 1);
}

static inline PixelBlock
resize_block(int w, int h, int out_w, int out_h)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && h >= 1 && h <= MOST_SOURCE && out_w >= 1 && out_w <= MOST_SAMPLES && out_h >= 1 && out_h <= MOST_SAMPLES)
	writes()
	gives(PIXEL_BLOCK(returned) && returned.one >= LANCZOS_ONE && returned.one < 2 * LANCZOS_ONE)
	gives(returned.w == 1 || 2 * returned.w <= w)
)
{
	PixelBlock b = { side_of_blocks(w, out_w), side_of_blocks(h, out_h), 0, LANCZOS_ONE };
	if (b.w == 1 || b.h == 1)
		b.w = b.h = 1;
	const int all = b.w * b.h;
	while (1 << b.bits < all)
	LOOP(writes(b.bits) keeps(b.bits >= 0 && b.bits <= 7) lessens(7 - b.bits))
		b.bits++;
	b.one = between(LANCZOS_ONE, ((LANCZOS_ONE << b.bits) + all / 2) / all, 2 * LANCZOS_ONE - 1);
	return b;
}

/* A step has at most as many whole blocks as it has whole samples. */
static inline void
fewer_blocks(uint32_t samples, uint32_t to, uint32_t pad, uint32_t block)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SOURCE && to >= 1 && to <= MOST_SAMPLES && block >= 1 && block <= MOST_BLOCK && pad <= 7)
	writes()
	gives((8 * samples - pad) / (8 * to * block) <= samples / to)
)
{
	(void) samples, (void) to, (void) pad, (void) block;
}

/* Lanczos for blocks, whose weights have the sum `one`. `pad` eighths of the last pixel are behind the picture. */
static inline Lanczos
blocks_axis(int samples, int to, int pad, int block, int one)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SOURCE && to >= 1 && to <= MOST_SAMPLES && block >= 1 && block <= MOST_BLOCK && pad >= 0 && pad <= 7)
	writes()
	gives(AXIS(returned) && returned.to == to && returned.period <= 8 * to * block && returned.shift <= 8 * samples)
	gives(returned.from <= samples && (block == 1 ? returned.from == samples : returned.from <= MOST_SOURCE / 2 && 2 * returned.from <= samples + 2))
	gives(returned.from * block >= samples && returned.from * block < samples + 2 * block)
	gives(returned.whole <= samples / to)
)
{
	const int blocks = block_count(samples, block);
	fewer_blocks(samples, to, pad, block);
	Lanczos a = lanczos_axis(blocks, to, 8 * samples - pad, 8 * to * block, 0, one);
	/* All blocks but the first and the last one have their middle at 0, 1, 2, ... */
	a.lack = (double) block_out(samples, block, blocks) / block;
	a.first += a.lack;
	return a;
}

enum {
	STRIP = 16,                /* new columns */
	CHUNK = 16,                /* source pixels that are compared at a time */
	MOST_LINES = 16,           /* source rows that become groups at a time */
};

typedef struct {
	int head, groups;          /* the first group that is still necessary, and the end */
	int where;                 /* the sample where the last line differed */
} ColumnStrip;

typedef struct Strips {
	int w, h, out_w, out_h, alpha;
	PixelBlock block;
	int blocks;                /* in a line, or pixels */
	Lanczos down;
	int column_pairs, row_pairs;
	Pair *columns, *rows;      /* the same number for each new pixel */
	int count, room;           /* strips, and the groups for which each has room */
	ColumnStrip *strip;
	int16_t *values;           /* the groups: for each number of the 16 pixels, that of its four lines */
	int16_t *begin;            /* and from which line on each of these counts. NEVER if it's empty. */
	int16_t *partial;          /* the sums of the first weights for a new row */
	int16_t *lanes;            /* the weights for the lines of the groups, twice for each four */
	uint8_t *last;             /* the last source row */
	uint8_t *held;             /* pixels: up to three rows that wait for others */
	uint64_t *differ;          /* pixels: which of the last rows differ from the one above, for each chunk */
	uint8_t *packed;           /* pixels: four rows as they are multiplied */
	int16_t *wide;             /* the same with 16 bits. Blocks: the last line in a group, and up to four behind it */

	int fed;                   /* source rows */
	int lines;                 /* those that new rows can use */
	int done;                  /* new rows */
	Window window;             /* the lines below the next new row */
	int waiting;               /* pixels: rows in `held` */
	int wait, longer;          /* So many times, don't try if translucent rows are opaque. And how long the last wait was */
	int number[4], pending;    /* blocks: complete lines that are not part of a group yet */
	int seen;                  /* blocks: all complete lines, also those that repeat the one above */
	int added;                 /* blocks: source rows in the next line */
	int equal, where;          /* blocks: so many source rows were the same as the one above. Where the last one differed */
} Strips;

/* Rows of blocks have complete pairs of them. */
#define EVEN(n) ((n) + 1 & ~1)
#define BLOCK_ROW(s) (8 * EVEN((s)->blocks))
#define STRIPS_CHUNKS(w) (((w) + CHUNK - 1) / CHUNK)
/* The bytes for a new row */
#define STRIPS_LINE(out_w) (4 * STRIP * (((out_w) + STRIP - 1) / STRIP))
/* The numbers in a group: four lines for each channel of the 16 pixels, one behind the other */
#define GROUP_NUMBERS(alpha) ((alpha) ? 4 * 4 * STRIP : 3 * 4 * STRIP)
/* How many groups a strip can need at a time. The next new row looks at less than 2 * row_pairs lines that are there. Each four of
 * these are a group, but the first one can begin before them, and the last one can have fewer. Up to MOST_LINES / 4 are new. */
#define STRIPS_ROOM(row_pairs) ((row_pairs) / 2 + 2 + MOST_LINES / 4)
enum { MOST_GROUPS = STRIPS_ROOM(MOST_PAIRS) };
/* For four rows of w pixels: packed, or with 16 bits */
#define STRIPS_PACKED(w) (12 * PADDED(w))
#define STRIPS_WIDE(w) (4 * 8 * PADDED(w))

/* What the proofs have to know about it. The sizes and the buffers stay the same: */
#define STRIPS_SIZES(s) ((s)->w >= 1 && (s)->w <= MOST_SOURCE && (s)->h >= 1 && (s)->h <= MOST_SOURCE && \
	(s)->out_w >= 1 && (s)->out_w <= MOST_SAMPLES && (s)->out_h >= 1 && (s)->out_h <= MOST_SAMPLES && NOT_TOO_SMALL((s)->h, (s)->out_h) && \
	PIXEL_BLOCK((s)->block) && (s)->block.one >= LANCZOS_ONE && (s)->block.one < 2 * LANCZOS_ONE && (s)->blocks >= 1 && STRIPS_BLOCKS_FIT(s) && \
	AXIS((s)->down) && (s)->down.from <= (s)->h && ((s)->block.w > 1 || (s)->down.from == (s)->h) && (s)->down.to == (s)->out_h && \
	(s)->column_pairs >= 1 && (s)->column_pairs <= MOST_PAIRS && 2 * (s)->column_pairs <= (s)->blocks + 1 && \
	(s)->row_pairs >= 1 && (s)->row_pairs <= MOST_PAIRS && \
	(s)->count == ((s)->out_w + STRIP - 1) / STRIP && (s)->room == STRIPS_ROOM((s)->row_pairs))
#define STRIPS_BLOCKS_FIT(s) ((s)->block.w == 1 ? (s)->blocks == (s)->w : (s)->blocks <= MOST_SOURCE / 2 && (s)->blocks <= ((s)->w + 2) / 2 && \
	2 * (s)->block.w <= (s)->w && (s)->blocks <= (s)->w && (s)->blocks * (s)->block.w >= (s)->w && (s)->blocks * (s)->block.w < (s)->w + 2 * (s)->block.w)
#define STRIPS_SELF(s) (object(s, sizeof(Strips)) && STRIPS_SIZES(s))
/* These numbers change with source rows and new ones. */
#define STRIPS_STATE(s) ((s)->fed >= 0 && (s)->fed <= (s)->h && (s)->done >= 0 && (s)->done <= (s)->out_h && \
	(s)->window.start >= 0 && (s)->window.start < (s)->window.end && (s)->window.end <= (s)->down.from + 1 && \
	(s)->waiting >= 0 && (s)->waiting <= 3 && (s)->wait >= 0 && (s)->wait <= 256 && (s)->longer >= 0 && (s)->longer <= 256 && \
	((s)->block.w > 1 || ((s)->lines >= 0 && (s)->lines == (s)->fed - (s)->waiting)) && \
	(s)->pending >= 0 && (s)->pending <= 3 && (s)->seen >= 0 && (s)->seen <= (s)->down.from && (s)->added >= 0 && (s)->added < (s)->block.h && STRIPS_FIT(s))
#define STRIPS_NUMBERS(s) FIELDS(s, fed, where)

/* The blocks of memory: only strips.c has to know them. */
#ifdef KNOWS_STRIPS
anything(any_strip);
/* No strip ever has more groups than there is room for. */
#define STRIPS_FIT(s) whichever(any_strip, (s)->count, GROUPS_FIT(s, 0))
/* `more` can still be added to strip any_strip. This reads the number only once, which keeps proofs small. */
#define GROUPS_FIT(s, more) ((uint32_t) (s)->strip[any_strip].groups <= (uint32_t) ((s)->room - (more)))
#define STRIPS(s) (STRIPS_SELF(s) && STRIPS_BUFFERS(s))
#define STRIPS_BUFFERS(s) (STRIPS_COLUMNS(s) && STRIPS_ROWS(s) && STRIPS_GROUPS(s) && object((s)->lanes, 16 * (s)->room) && STRIPS_SOURCE(s))
#define STRIPS_SOURCE(s) (object((s)->last, 4 * (s)->w) && \
	((s)->block.w > 1 ? (s)->held == NULL && (s)->differ == NULL && (s)->packed == NULL && object((s)->wide, 5 * BLOCK_ROW(s)) : \
		object((s)->held, 16 * (s)->w) && object((s)->differ, 8 * STRIPS_CHUNKS((s)->w)) && object((s)->packed, STRIPS_PACKED((s)->w)) && \
		((s)->alpha ? object((s)->wide, STRIPS_WIDE((s)->w)) : (s)->wide == NULL)))
#define STRIPS_COLUMNS(s) PAIR_TABLE((s)->columns, (s)->out_w, (s)->column_pairs)
#define STRIPS_ROWS(s) (PAIR_TABLE((s)->rows, (s)->out_h, (s)->row_pairs) && object((s)->partial, 2 * (2 * (s)->row_pairs + 1)))
/* A block for each source row or line */
#define STRIPS_BLOCKS(s) STRIPS_SELF(s)
#define STRIPS_PLACES(s) PRODUCT((s)->count, (s)->room)
#define STRIPS_GROUPS(s) (object((s)->strip, sizeof(ColumnStrip) * (s)->count) && STRIPS_BEGIN(s) && object((s)->values, 2 * GROUP_NUMBERS((s)->alpha) * STRIPS_PLACES(s)))
#define STRIPS_BEGIN(s) (STRIPS_PLACES(s) >= 1 && STRIPS_PLACES(s) <= 1 << 22 && object((s)->begin, 8 * STRIPS_PLACES(s)))
#define STRIPS_CHANGES(s) STRIPS_NUMBERS(s), whole((s)->strip), whole((s)->values), whole((s)->begin), whole((s)->partial), whole((s)->lanes), whole((s)->last); \
	IF_ANY((s)->held); IF_ANY((s)->differ); IF_ANY((s)->packed); IF_ANY((s)->wide)
#define STRIPS_BLOCKS_OWNED(s) (OWNED((s)->columns) && OWNED((s)->rows) && OWNED((s)->strip) && OWNED((s)->values) && OWNED((s)->begin) && OWNED((s)->partial) && \
	OWNED((s)->lanes) && OWNED((s)->last) && OWNED((s)->held) && OWNED((s)->differ) && OWNED((s)->packed) && OWNED((s)->wide))
#define STRIPS_OWNED(s) (object(s, sizeof(Strips)) && STRIPS_BLOCKS_OWNED(s))
#define STRIPS_MEMORY(s) (s), (s)->columns, (s)->rows, (s)->strip, (s)->values, (s)->begin, (s)->partial, (s)->lanes, (s)->last, (s)->held, (s)->differ, (s)->packed, (s)->wide
#else
#define STRIPS(s) STRIPS_SELF(s)
#define STRIPS_FIT(s) 1
#define STRIPS_CHANGES(s) STRIPS_NUMBERS(s)
#define STRIPS_OWNED(s) object(s, sizeof(Strips))
#define STRIPS_MEMORY(s) (s)
#endif
/* How many bytes all of them have */
#define STRIPS_BYTES(s) ((uint64_t) sizeof(Strips) + STRIPS_TABLE_BYTES(s) + STRIPS_GROUP_BYTES(s) + STRIPS_SOURCE_BYTES(s))
#define STRIPS_TABLE_BYTES(s) (TABLE_BYTES((s)->out_w, (s)->column_pairs) + TABLE_BYTES((s)->out_h, (s)->row_pairs))
#define STRIPS_GROUP_BYTES(s) (sizeof(ColumnStrip) * (s)->count + (2 * GROUP_NUMBERS((s)->alpha) + 8) * PRODUCT((s)->count, (s)->room) + \
	2 * (2 * (s)->row_pairs + 1) + 16 * (s)->room)
#define STRIPS_SOURCE_BYTES(s) (4 * (s)->w + ((s)->block.w > 1 ? 5 * BLOCK_ROW(s) : \
	16 * (s)->w + 8 * STRIPS_CHUNKS((s)->w) + STRIPS_PACKED((s)->w) + ((s)->alpha ? STRIPS_WIDE((s)->w) : 0)))

/* For a picture of w x h BGRA pixels, see resize_new(). lobes: of the kernel, see Lanczos. Returns NULL if memory runs out. Before the first row, call
 * strips_restart(). */
Strips *strips_new(int w, int h, int out_w, int out_h, int alpha, int pad_x, int pad_y, int lobes)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && h >= 1 && h <= MOST_SOURCE && out_w >= 1 && out_w <= MOST_SAMPLES && out_h >= 1 && out_h <= MOST_SAMPLES && NOT_TOO_SMALL(h, out_h))
	needs(pad_x >= 0 && pad_x <= 7 && pad_y >= 0 && pad_y <= 7 && (lobes == 2 || lobes == 3))
	writes(heap)
	gives(returned == NULL || (STRIPS(returned) && returned->w == w && returned->h == h && returned->out_w == out_w && returned->out_h == out_h))
	gives(returned != NULL || heap_can_fail)
	gives(returned == NULL || (heap_grew(STRIPS_BYTES(returned)) && heap_peak(STRIPS_BYTES(returned))))
);
void strips_free(Strips *s)
PROMISE(
	needs(s == NULL || STRIPS_OWNED(s))
	writes(heap)
	frees(s != NULL: STRIPS_MEMORY(s))
);
/* Go back to the first row. */
void strips_restart(Strips *s)
PROMISE(
	needs(STRIPS(s))
	writes(STRIPS_CHANGES(s))
	gives(STRIPS_STATE(s) && s->fed == 0 && s->done == 0)
);
/* Take some of the next rows, which are `stride` bytes apart, or all the same without a stride. Returns how many. */
int strips_add(Strips *s, const uint8_t *rows, size_t stride, int count)
PROMISE(
	needs(STRIPS(s) && STRIPS_STATE(s) && count >= 1 && count <= s->h - s->fed && SOURCE_ROWS(rows, stride, count, s->w))
	writes(STRIPS_CHANGES(s))
	gives(STRIPS_STATE(s) && returned >= 1 && returned <= count && s->fed == before(s->fed) + returned && s->done == before(s->done))
);
/* Are there all lines for the next new row? Then make it, with room for complete strips. */
int strips_ready(const Strips *s)
PROMISE(needs(object(s, sizeof(Strips))) writes() gives(!returned || s->done < s->out_h));
void strips_row(Strips *s, uint8_t *line)
PROMISE(
	needs(STRIPS(s) && STRIPS_STATE(s) && s->done < s->out_h && object(line, STRIPS_LINE(s->out_w)))
	writes(whole(line), STRIPS_CHANGES(s))
	gives(STRIPS_STATE(s) && s->done == before(s->done) + 1 && s->fed == before(s->fed))
);

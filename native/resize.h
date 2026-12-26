/* Reduces pictures. Their rows can arrive in any number at a time. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "areas.h"
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "rect.h"

enum Kernel {
	/* Reductions to a quarter or less take the average of small blocks first, see below. */
	KERNEL_LANCZOS,
	/* The average of the area below a new pixel. Positive weights do not
	 * create rings of extra colors around line art. If there are more rows
	 * for each new one than areas_fit() in areas.h allows, this is the same
	 * as KERNEL_LANCZOS. */
	KERNEL_AREA,
	/* The same, but a reduction of more than two takes only two samples in
	 * each direction. This limits the number of new colors at edges. */
	KERNEL_GRID,
};

/* Large reductions with Lanczos have two steps: first the average of blocks of the source,
 * and then Lanczos, which still reduces these to half their size or less. So the result is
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
	needs(samples >= 1 && samples <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES)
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
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && out_w >= 1 && out_w <= MOST_SAMPLES && out_h >= 1 && out_h <= MOST_SAMPLES)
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

/* Lanczos for blocks, whose weights have the sum `one`. `pad` eighths of the last pixel are behind the picture. */
static inline Lanczos
blocks_axis(int samples, int to, int pad, int block, int one)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES && block >= 1 && block <= MOST_BLOCK && pad >= 0 && pad <= 7)
	writes()
	gives(AXIS(returned) && returned.to == to && returned.period <= 8 * to * block && returned.shift <= 8 * samples)
	gives(returned.from <= samples && (block == 1 ? returned.from == samples : returned.from <= MOST_SAMPLES / 2 && 2 * returned.from <= samples + 2))
	gives(returned.from * block >= samples && returned.from * block < samples + 2 * block)
)
{
	const int blocks = block_count(samples, block);
	Lanczos a = lanczos_axis(blocks, to, 8 * samples - pad, 8 * to * block, 0, one);
	/* All blocks but the first and the last one have their middle at 0, 1, 2, ... */
	a.lack = (double) block_out(samples, block, blocks) / block;
	a.first += a.lack;
	return a;
}

typedef struct Filter {
	int w, h, out_w, out_h;
	int orientation, alpha;
	enum { WAY_COPY, WAY_HALF, WAY_AREA, WAY_LANCZOS } way;
	Areas x, y;
	Lanczos down;
	int column_pairs, row_pairs;
	Pair *columns, *rows;      /* the same number for each new pixel */
	uint8_t *line;             /* a new row, before it is oriented */
	uint8_t *held;             /* WAY_HALF: the first row of an incomplete pair */
	int16_t *sums;             /* WAY_AREA: of rows */
	PixelBlock block;          /* WAY_LANCZOS */
	int blocks;                /* WAY_LANCZOS: in a row */
	int16_t *wide;             /* WAY_LANCZOS: a source row, or two rows of blocks */
	int16_t *kept;             /* WAY_LANCZOS: the last rows with reduced columns */

	int fed;                   /* source rows */
	int done;                  /* new rows */
	int next;                  /* WAY_AREA: the next source row to use */
	int total;                 /* WAY_AREA: of the weights in the sums */
	int clear;                 /* WAY_AREA: if there are any pixels which are not opaque */
	int added;                 /* WAY_LANCZOS: source rows in the next row of blocks */
	int side;                  /* WAY_LANCZOS: where that is in `wide` */
	int lines;                 /* WAY_LANCZOS: rows whose columns are reduced, of the source or of blocks */
	int first;                 /* WAY_LANCZOS: the first one of them in kept */
	Window window;             /* WAY_LANCZOS: those below the next new row */
	int update;                /* note what differs from the old picture */
	/* The columns that an update needs, in the source and in new rows. Otherwise, these are all.
	 * They begin with whole groups of four pixels. WAY_LANCZOS always needs all. */
	Window above, below;
	Rect changed;
} Filter;

/* What the proofs have to know about a filter. Its buffers belong to it, and
 * stay the same until the end: */
#define FILTER_BUFFERS(f) ( \
	OWNS((f)->way != WAY_COPY, (f)->line, 4 * PADDED((f)->out_w)) && \
	OWNS((f)->way == WAY_HALF, (f)->held, 4 * (f)->w) && \
	OWNS((f)->way == WAY_AREA, (f)->sums, WIDE_ROW((f)->w)) && \
	((f)->way != WAY_LANCZOS || FILTER_BLOCKS(f)) && OWNS((f)->way == WAY_LANCZOS, (f)->wide, WIDE_SIZE(f)) && \
	((f)->way < WAY_AREA ? (f)->columns == NULL : FILTER_COLUMNS(f)) && \
	((f)->way != WAY_LANCZOS ? (f)->rows == NULL && (f)->kept == NULL : FILTER_ROWS(f) && FILTER_KEPT(f)))
#define OWNS(needed, p, size) ((needed) ? object(p, size) : (p) == NULL)
#define FILTER_OWNED(f) (OWNED((f)->columns) && OWNED((f)->rows) && OWNED((f)->line) && OWNED((f)->held) && \
	OWNED((f)->sums) && OWNED((f)->wide) && OWNED((f)->kept))
/* 16 bits per channel. A pair of columns can begin with the last one. */
#define WIDE_ROW(w) (8 * (PADDED(w) + 2))
#define FILTER_COLUMNS(f) ((f)->column_pairs >= 1 && (f)->column_pairs <= MOST_PAIRS && PAIR_TABLE((f)->columns, (f)->out_w, (f)->column_pairs) && \
	((f)->way == WAY_LANCZOS ? 16 * (f)->column_pairs <= BLOCK_ROW(f) : \
		PLACED((f)->columns, ALL_PAIRS((f)->out_w, (f)->column_pairs), (f)->w, 8)))
#define FILTER_ROWS(f) ((f)->row_pairs >= 1 && (f)->row_pairs <= MOST_PAIRS && PAIR_TABLE((f)->rows, (f)->out_h, (f)->row_pairs) && FILTER_DOWN(f))
#define FILTER_DOWN(f) (AXIS((f)->down) && (f)->down.from <= (f)->h && ((f)->block.h > 1 || (f)->down.from == (f)->h) && (f)->down.to == (f)->out_h)
/* Rows of blocks have complete pairs. If blocks are pixels, a row of the source has the
 * same size, and only the kernels which write four pixels at a time need more. */
#define FILTER_BLOCKS(f) (PIXEL_BLOCK((f)->block) && (f)->block.one >= LANCZOS_ONE && (f)->block.one < 2 * LANCZOS_ONE && (f)->blocks >= 1 && \
	((f)->block.w == 1 ? (f)->blocks == (f)->w : (f)->blocks <= MOST_SAMPLES / 2 && (f)->blocks <= ((f)->w + 2) / 2 && 2 * (f)->block.w <= (f)->w && \
		(f)->blocks <= (f)->w && (f)->blocks * (f)->block.w >= (f)->w && (f)->blocks * (f)->block.w < (f)->w + 2 * (f)->block.w))
#define BLOCK_ROW(f) (8 * ((f)->blocks + 1 & ~1))
#define WIDE_SIZE(f) ((f)->block.w == 1 ? 8 * PADDED((f)->w) : 2 * BLOCK_ROW(f))
/* With some more room than necessary, moving the rows in `kept` is rare. What
 * follows them may be read with the weight zero. */
#define KEPT_ROWS(f) (3 * (f)->row_pairs)
#define KEPT_PIXELS(f) PRODUCT(5 * (f)->row_pairs, PADDED((f)->out_w))
#define FILTER_KEPT(f) (KEPT_PIXELS(f) >= 1 && KEPT_PIXELS(f) <= 1 << 28 && object((f)->kept, 8 * KEPT_PIXELS(f)))

#define FILTER_SIDES(f) ((f)->out_w >= 1 && (f)->out_w <= (f)->w && (f)->w <= MOST_SAMPLES && \
	(f)->out_h >= 1 && (f)->out_h <= (f)->h && (f)->h <= MOST_SAMPLES && (f)->orientation >= 1 && (f)->orientation <= 8)
#define COLUMN_GROUPS(columns, w) ((columns).start >= 0 && (columns).start < (columns).end && (columns).end <= (w) && \
	(columns).start % 4 == 0 && ((columns).end % 4 == 0 || (columns).end == (w)))
#define FILTER_SIZES(f) (FILTER_SIDES(f) && (f)->way >= WAY_COPY && (f)->way <= WAY_LANCZOS && \
	((f)->way != WAY_COPY || ((f)->w == (f)->out_w && (f)->h == (f)->out_h)) && \
	((f)->way != WAY_HALF || ((f)->w == 2 * (f)->out_w && (f)->h == 2 * (f)->out_h)) && \
	((f)->way != WAY_AREA || (AREAS((f)->x) && AREAS((f)->y) && (f)->y.src == (f)->h && (f)->y.dst == (f)->out_h)))

/* The numbers change with each source row. Between two calls: */
#define FILTER_CHOICE(f) (COLUMN_GROUPS((f)->above, (f)->w) && COLUMN_GROUPS((f)->below, (f)->out_w))
#define FILTER_STATE(f) (FILTER_CHOICE(f) && (f)->fed >= 0 && (f)->fed <= (f)->h && (f)->done >= 0 && (f)->done <= (f)->out_h && \
	((f)->way != WAY_COPY || (f)->done == (f)->fed) && \
	((f)->way != WAY_HALF || (f)->done == (f)->fed / 2) && \
	((f)->way != WAY_AREA || (((f)->done == (f)->out_h || (f)->next == (f)->fed) && AREA_TOTAL(f))) && \
	((f)->way != WAY_LANCZOS || (FILTER_WINDOW(f) && (f)->lines - (f)->first <= KEPT_ROWS(f) && (f)->window.end > (f)->lines && \
		(f)->lines >= 0 && (f)->lines <= (f)->down.from && ((f)->block.h > 1 || (f)->lines == (f)->fed) && \
		(f)->added >= 0 && (f)->added < (f)->block.h)) && \
	IN_RESULT(f, (f)->changed))
#define AREA_TOTAL(f) ((f)->total >= 0 && (f)->total <= (f)->y.most)
/* All rows from the first one of the window on are kept. */
#define FILTER_WINDOW(f) ((f)->first >= 0 && (f)->first <= (f)->lines && (f)->first <= (f)->window.start && \
	(f)->window.start < (f)->window.end && (f)->window.end - (f)->window.start <= 2 * (f)->row_pairs && \
	(f)->window.end <= (f)->down.from + 1 && ((f)->done < (f)->out_h || (f)->window.start == (f)->down.from))
/* The result has other sides if it's turned. */
#define RESULT_W(f) ((f)->orientation >= 5 ? (f)->out_h : (f)->out_w)
#define RESULT_H(f) ((f)->orientation >= 5 ? (f)->out_w : (f)->out_h)
#define IN_RESULT(f, r) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && \
	(r).x <= RESULT_W(f) - (r).w && (r).y <= RESULT_H(f) - (r).h)
#define FILTER_CHANGES(f) (f)->fed, (f)->done, (f)->next, (f)->total, (f)->clear, (f)->added, (f)->side, (f)->lines, (f)->first, (f)->window, (f)->changed; \
	IF_ANY((f)->line); IF_ANY((f)->held); IF_ANY((f)->sums); IF_ANY((f)->wide); IF_ANY((f)->kept)

#define FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_BUFFERS(f) && FILTER_STATE(f))
/* Source rows for it, with nothing behind the last one, and the picture for
 * the result */
#define SOURCE_ROWS(rows, stride, count, w) ((count) >= 0 && (count) <= MOST_SAMPLES && (stride) <= 1 << 16 && \
	((count) == 0 || (BEFORE_LAST(stride, count) <= 1 << 29 && object(rows, BEFORE_LAST(stride, count) + 4 * (w)))))
#define BEFORE_LAST(stride, count) ((count) <= 1 ? 0 : PRODUCT((count) - 1, stride))
#define FILTER_RESULT(f, out) (PRODUCT((f)->out_w, (f)->out_h) <= 1 << 26 && object(out, 4 * PRODUCT((f)->out_w, (f)->out_h)))

/* The bytes of all blocks of a filter */
#define FILTER_BYTES(f) (sizeof(Filter) + ((f)->way == WAY_COPY ? 0 : 4 * PADDED((f)->out_w)) + \
	((f)->way == WAY_HALF ? 4 * (f)->w : (f)->way == WAY_AREA ? AREA_BYTES(f) : (f)->way == WAY_LANCZOS ? LANCZOS_BYTES(f) : 0))
#define AREA_BYTES(f) (TABLE_BYTES((f)->out_w, (f)->column_pairs) + WIDE_ROW((f)->w))
#define LANCZOS_BYTES(f) (TABLE_BYTES((f)->out_w, (f)->column_pairs) + WIDE_SIZE(f) + TABLE_BYTES((f)->out_h, (f)->row_pairs) + 8 * KEPT_PIXELS(f))

/* In frees(): all blocks of a filter, if there is one */
#define FILTER_MEMORY(f) (f) != NULL: (f), (f)->columns, (f)->rows, (f)->line, (f)->held, (f)->sums, (f)->wide, (f)->kept

/* For a picture of w x h BGRA pixels. They must be opaque unless alpha is
 * set. The EXIF orientation applies to the result, so orientations of five
 * and more exchange its sides. The last column and row can be incomplete:
 * the padding is what they lack, in eighths of a pixel. Returns NULL if
 * resizable() in geometry.h is false, or if memory runs out. */
Filter *resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha,
	int pad_x, int pad_y, enum Kernel kernel)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || (FILTER(returned) && returned->w == w && returned->h == h &&
		returned->out_w == out_w && returned->out_h == out_h && returned->orientation == orientation))
	gives(returned == NULL || (heap_grew(FILTER_BYTES(returned)) && heap_peak(FILTER_BYTES(returned))))
);
void resize_free(Filter *f)
PROMISE(
	needs(f == NULL || (object(f, sizeof(Filter)) && FILTER_OWNED(f)))
	writes(heap)
	frees(FILTER_MEMORY(f))
);

/* Add the next rows, which are stride bytes apart. This finishes the rows of
 * out that depend on nothing below. */
void resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(FILTER(f) && SOURCE_ROWS(rows, stride, count, f->w) && FILTER_RESULT(f, out))
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
);
/* Reduce a whole picture. The filter can be used again. */
void resize_frame(Filter *f, const uint8_t *pixels, uint8_t *out)
PROMISE(
	needs(FILTER(f) && PRODUCT(f->w, f->h) <= 1 << 26 && object(pixels, 4 * PRODUCT(f->w, f->h)) && FILTER_RESULT(f, out))
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
);
/* Replace a picture whose source changed only in `part`. Return the smallest
 * rectangle with all differences. It is empty if there are none. */
Rect resize_update(Filter *f, const uint8_t *pixels, Rect part, uint8_t *picture)
PROMISE(
	needs(FILTER(f) && PRODUCT(f->w, f->h) <= 1 << 26 && object(pixels, 4 * PRODUCT(f->w, f->h)) && FILTER_RESULT(f, picture))
	needs(IN_CANVAS(part, f->w, f->h))
	writes(whole(picture), f->update, f->above, f->below, FILTER_CHANGES(f))
	gives(FILTER_STATE(f) && IN_RESULT(f, returned))
);

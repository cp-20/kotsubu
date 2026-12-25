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
	int16_t *wide;             /* WAY_LANCZOS: a source row */
	int16_t *kept;             /* WAY_LANCZOS: the last rows with reduced columns */

	int fed;                   /* source rows */
	int done;                  /* new rows */
	int next;                  /* WAY_AREA: the next source row to use */
	int total;                 /* WAY_AREA: of the weights in the sums */
	int clear;                 /* WAY_AREA: if there are any pixels which are not opaque */
	int first;                 /* WAY_LANCZOS: the first row in kept */
	Window window;             /* WAY_LANCZOS: the source rows below the next new one */
	int update;                /* note what differs from the old picture */
	Rect changed;
} Filter;

/* What the proofs have to know about a filter. Its buffers belong to it, and
 * stay the same until the end: */
#define FILTER_BUFFERS(f) ( \
	OWNS((f)->way != WAY_COPY, (f)->line, 4 * PADDED((f)->out_w)) && \
	OWNS((f)->way == WAY_HALF, (f)->held, 4 * (f)->w) && \
	OWNS((f)->way == WAY_AREA, (f)->sums, WIDE_ROW((f)->w)) && \
	OWNS((f)->way == WAY_LANCZOS, (f)->wide, WIDE_ROW((f)->w)) && \
	((f)->way < WAY_AREA ? (f)->columns == NULL : FILTER_COLUMNS(f)) && \
	((f)->way != WAY_LANCZOS ? (f)->rows == NULL && (f)->kept == NULL : FILTER_ROWS(f) && FILTER_KEPT(f)))
#define OWNS(needed, p, size) ((needed) ? object(p, size) : (p) == NULL)
#define FILTER_OWNED(f) (OWNED((f)->columns) && OWNED((f)->rows) && OWNED((f)->line) && OWNED((f)->held) && \
	OWNED((f)->sums) && OWNED((f)->wide) && OWNED((f)->kept))
/* 16 bits per channel. A pair of columns can begin with the last one. */
#define WIDE_ROW(w) (8 * (PADDED(w) + 2))
#define FILTER_COLUMNS(f) ((f)->column_pairs >= 1 && (f)->column_pairs <= MOST_PAIRS && PAIR_TABLE((f)->columns, (f)->out_w, (f)->column_pairs) && \
	PLACED((f)->columns, ALL_PAIRS((f)->out_w, (f)->column_pairs), (f)->w, 8))
#define FILTER_ROWS(f) ((f)->row_pairs >= 1 && (f)->row_pairs <= MOST_PAIRS && PAIR_TABLE((f)->rows, (f)->out_h, (f)->row_pairs) && \
	AXIS((f)->down) && (f)->down.from == (f)->h && (f)->down.to == (f)->out_h)
/* With some more room than necessary, moving the rows in `kept` is rare. What
 * follows them may be read with the weight zero. */
#define KEPT_ROWS(f) (3 * (f)->row_pairs)
#define KEPT_PIXELS(f) PRODUCT(5 * (f)->row_pairs, PADDED((f)->out_w))
#define FILTER_KEPT(f) (KEPT_PIXELS(f) >= 1 && KEPT_PIXELS(f) <= 1 << 28 && object((f)->kept, 8 * KEPT_PIXELS(f)))

#define FILTER_SIDES(f) ((f)->out_w >= 1 && (f)->out_w <= (f)->w && (f)->w <= MOST_SAMPLES && \
	(f)->out_h >= 1 && (f)->out_h <= (f)->h && (f)->h <= MOST_SAMPLES && (f)->orientation >= 1 && (f)->orientation <= 8)
#define FILTER_SIZES(f) (FILTER_SIDES(f) && (f)->way >= WAY_COPY && (f)->way <= WAY_LANCZOS && \
	((f)->way != WAY_COPY || ((f)->w == (f)->out_w && (f)->h == (f)->out_h)) && \
	((f)->way != WAY_HALF || ((f)->w == 2 * (f)->out_w && (f)->h == 2 * (f)->out_h)) && \
	((f)->way != WAY_AREA || (AREAS((f)->x) && AREAS((f)->y) && (f)->y.src == (f)->h && (f)->y.dst == (f)->out_h)))

/* The numbers change with each source row. Between two calls: */
#define FILTER_STATE(f) ((f)->fed >= 0 && (f)->fed <= (f)->h && (f)->done >= 0 && (f)->done <= (f)->out_h && \
	((f)->way != WAY_COPY || (f)->done == (f)->fed) && \
	((f)->way != WAY_HALF || (f)->done == (f)->fed / 2) && \
	((f)->way != WAY_AREA || (((f)->done == (f)->out_h || (f)->next == (f)->fed) && AREA_TOTAL(f))) && \
	((f)->way != WAY_LANCZOS || (FILTER_WINDOW(f) && (f)->fed - (f)->first <= KEPT_ROWS(f) && (f)->window.end > (f)->fed)) && \
	IN_RESULT(f, (f)->changed))
#define AREA_TOTAL(f) ((f)->total >= 0 && (f)->total <= (f)->y.most)
/* All rows from the first one of the window on are kept. */
#define FILTER_WINDOW(f) ((f)->first >= 0 && (f)->first <= (f)->fed && (f)->first <= (f)->window.start && \
	(f)->window.start < (f)->window.end && (f)->window.end - (f)->window.start <= 2 * (f)->row_pairs && \
	(f)->window.end <= (f)->h + 1 && ((f)->done < (f)->out_h || (f)->window.start == (f)->h))
/* The result has other sides if it's turned. */
#define RESULT_W(f) ((f)->orientation >= 5 ? (f)->out_h : (f)->out_w)
#define RESULT_H(f) ((f)->orientation >= 5 ? (f)->out_w : (f)->out_h)
#define IN_RESULT(f, r) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && \
	(r).x <= RESULT_W(f) - (r).w && (r).y <= RESULT_H(f) - (r).h)
#define FILTER_CHANGES(f) (f)->fed, (f)->done, (f)->next, (f)->total, (f)->clear, (f)->first, (f)->window, (f)->changed; \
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
#define LANCZOS_BYTES(f) (AREA_BYTES(f) + TABLE_BYTES((f)->out_h, (f)->row_pairs) + 8 * KEPT_PIXELS(f))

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
/* The same for a picture that this replaces. Returns the smallest rectangle
 * with all differences. It is empty if there are none. */
Rect resize_update(Filter *f, const uint8_t *pixels, uint8_t *picture)
PROMISE(
	needs(FILTER(f) && PRODUCT(f->w, f->h) <= 1 << 26 && object(pixels, 4 * PRODUCT(f->w, f->h)) && FILTER_RESULT(f, picture))
	writes(whole(picture), f->update, FILTER_CHANGES(f))
	gives(FILTER_STATE(f) && IN_RESULT(f, returned))
);

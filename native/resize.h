/* Reduces pictures. Their rows can arrive in any number at a time. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "areas.h"
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "rect.h"
#include "repeats.h"
#include "strips.h"

enum Kernel {
	/* Reductions to a quarter or less take the average of small blocks first, see below. */
	KERNEL_LANCZOS,
	/* The average of the area below a new pixel. Positive weights do not
	 * create rings of extra colors around line art. */
	KERNEL_AREA,
	/* Like KERNEL_LANCZOS, but shorter, which takes less time. Hardly anybody sees a difference. */
	KERNEL_SHORT,
};
#define HAS_LOBES(kernel) ((kernel) == KERNEL_LANCZOS || (kernel) == KERNEL_SHORT)
static inline int
has_lobes(enum Kernel kernel)
{
	return HAS_LOBES(kernel);
}
/* The number of lobes for a kernel that has them */
static inline int
kernel_lobes(enum Kernel kernel)
PROMISE(writes() gives(returned == 2 || returned == 3))
{
	return kernel == KERNEL_SHORT ? 2 : 3;
}

typedef struct Filter {
	int w, h, out_w, out_h;
	int orientation, alpha;
	enum { WAY_COPY, WAY_HALF, WAY_AREA, WAY_LANCZOS } way;
	Areas x, y;
	int column_pairs;
	Pair *columns;             /* WAY_AREA: the same number for each new pixel */
	uint8_t *line;             /* a new row, before it is oriented */
	uint8_t *held;             /* WAY_HALF: the first row of an incomplete pair */
	int16_t *sums;             /* WAY_AREA: of rows */
	Strips *strips;            /* WAY_LANCZOS */
	RowRepeats *repeats;          /* WAY_AREA: to use columns of a new row again for the next one, or NULL */

	int fed;                   /* source rows */
	int done;                  /* new rows */
	int next;                  /* WAY_AREA: the next source row to use */
	int total;                 /* WAY_AREA: of the weights in the sums */
	int clear;                 /* WAY_AREA: if there are any pixels which are not opaque */
	int rounded;               /* WAY_AREA: if there are translucent ones. Then the sums depend on the weight of each row. */
	int wait, longer;          /* WAY_AREA: so many times, don't try if all are opaque. And how long the last wait was */
	int update;                /* note what differs from the old picture */
	/* The columns that an update needs, in the source and in new rows. Otherwise, these are all.
	 * They begin with whole groups of four pixels. WAY_LANCZOS always needs all. */
	Window above, below;
	/* If resize_rows() gets more than the source, see resize_part(): */
	int skip;                  /* so many rows still come before the first one */
	Rect changed;
	int left;                  /* and so many pixels in each row */
} Filter;

/* What the proofs have to know about a filter. Its buffers belong to it, and
 * stay the same until the end: */
#define FILTER_BUFFERS(f) (FILTER_BLOCKS(f) && FILTER_REPEATS(f) && ((f)->way == WAY_LANCZOS ? FILTER_STRIPS(f) : (f)->strips == NULL))
#define FILTER_BLOCKS(f) ( \
	(HAS_REPEATS(f) || OWNS((f)->way != WAY_COPY, (f)->line, STRIPS_LINE((f)->out_w))) && \
	OWNS((f)->way == WAY_HALF, (f)->held, 4 * (f)->w) && \
	((f)->way == WAY_AREA ? FILTER_COLUMNS(f) : (f)->columns == NULL) && \
	OWNS((f)->way == WAY_AREA, (f)->sums, AREA_ROW((f)->w, (f)->column_pairs)))
/* Only resize.c knows what is in `repeats`: two new rows, one of which is the line of the filter, in turns */
#ifdef INSIDE_RESIZE
#define HAS_REPEATS(f) ((f)->repeats != NULL)
#define FILTER_REPEATS(f) (!HAS_REPEATS(f) || ((f)->way == WAY_AREA && object((f)->repeats, sizeof(RowRepeats)) && (f)->repeats->w == (f)->w && \
	REPEATS_SIZES((f)->repeats) && REPEATS_BLOCKS((f)->repeats) && \
	object((f)->repeats->lines[0], STRIPS_LINE((f)->out_w)) && object((f)->repeats->lines[1], STRIPS_LINE((f)->out_w))))
/* The same when they are new. Only the second row is, too. */
#define NEW_REPEATS(f) (!HAS_REPEATS(f) || ((f)->way == WAY_AREA && object((f)->repeats, sizeof(RowRepeats)) && (f)->repeats->w == (f)->w && \
	REPEATS_SIZES((f)->repeats) && REPEATS_BLOCKS((f)->repeats) && \
	object((f)->repeats->lines[1], STRIPS_LINE((f)->out_w)) && points((f)->repeats->lines[0], (f)->line) && FILTER_COMPARED(f)))
/* Behind each of the promises that a row can be read: which one of them the line is */
#define FILTER_KEPT(f) (!HAS_REPEATS(f) || (!(f)->update && REPEATS_STATE((f)->repeats) && ((f)->repeats->current ? points((f)->line, (f)->repeats->lines[1]) : \
	points((f)->line, (f)->repeats->lines[0]))))
#define FILTER_COMPARED(f) (!HAS_REPEATS(f) || (FILTER_KEPT(f) && (f)->repeats->poor <= (f)->done && (f)->repeats->held <= (f)->fed && \
	((f)->done == (f)->out_h || (f)->repeats->next == (f)->fed)))
/* At a pause the old copy cannot count for the next group. Otherwise every byte is from the last row just fed. */
#define LAST_SOURCE(f, row_) (!HAS_REPEATS(f) || ((f)->repeats->pause ? (f)->repeats->held < (f)->fed : REPEATS_COPY((f)->repeats, (f)->fed, row_)))
#define REPEATS_FED(f, rows_, stride_, count_) \
	gives(!HAS_REPEATS(f) || (f)->fed == ((count_) < (f)->h - before((f)->fed) ? before((f)->fed) + (count_) : (f)->h)) \
	gives((f)->fed <= before((f)->fed) || LAST_SOURCE(f, (rows_) + BEFORE_LAST(stride_, (f)->fed - before((f)->fed))))
#define FILTER_REPEATS_CHANGE(f) ; HAS_REPEATS(f): (f)->above; HAS_REPEATS(f): (f)->below; REPEATS_CHANGE(f)
#define REPEATS_CHANGE(f) HAS_REPEATS(f): pointer((f)->line); HAS_REPEATS(f): FIELDS((f)->repeats, next, totals); HAS_REPEATS(f): FIELDS((f)->repeats, used, held); \
	HAS_REPEATS(f): pointer((f)->repeats->last); HAS_REPEATS(f): whole((f)->repeats->copies); HAS_REPEATS(f): whole((f)->repeats->all[0]); \
	HAS_REPEATS(f): whole((f)->repeats->lines[0]); HAS_REPEATS(f): whole((f)->repeats->lines[1])
#define REPEATS_OWNED(f) (!HAS_REPEATS(f) || (object((f)->repeats, sizeof(RowRepeats)) && REPEATS_CURRENT((f)->repeats) && OWNED((f)->repeats->copies) && \
	OWNED((f)->repeats->all[0]) && OWNED((f)->repeats->lines[!(f)->repeats->current])))
#define REPEATS_FREED(f) ; (f) != NULL && HAS_REPEATS(f): (f)->repeats, (f)->repeats->copies, (f)->repeats->all[0], (f)->repeats->lines[!(f)->repeats->current]
#else
#define HAS_REPEATS(f) 0
#define FILTER_REPEATS(f) 1
#define NEW_REPEATS(f) 1
#define FILTER_COMPARED(f) 1
#define REPEATS_FED(f, rows_, stride_, count_)
#define FILTER_REPEATS_CHANGE(f)
#define REPEATS_OWNED(f) 1
#define REPEATS_FREED(f)
#endif
#define OWNS(needed, p, size) ((needed) ? object(p, size) : (p) == NULL)
#define FILTER_OWNED(f) (FILTER_BLOCKS_OWNED(f) && ((f)->strips == NULL || STRIPS_OWNED((f)->strips)) && REPEATS_OWNED(f))
#define FILTER_BLOCKS_OWNED(f) (OWNED((f)->columns) && OWNED((f)->line) && OWNED((f)->held) && OWNED((f)->sums))
/* 16 bits per channel. All pairs of a new column can be read, and the first one can begin with the last sample. */
#define AREA_ROW(w, pairs) (8 * (PADDED(w) + 2 * (pairs)))
#define FILTER_COLUMNS(f) ((f)->column_pairs >= 1 && (f)->column_pairs <= MOST_PAIRS && PAIR_TABLE((f)->columns, (f)->out_w, (f)->column_pairs) && \
	PLACED((f)->columns, ALL_PAIRS((f)->out_w, (f)->column_pairs), (f)->w, 8))
#define FILTER_STRIPS(f) (STRIPS((f)->strips) && (f)->strips->w == (f)->w && (f)->strips->h == (f)->h && \
	(f)->strips->out_w == (f)->out_w && (f)->strips->out_h == (f)->out_h)

#define FILTER_SIDES(f) ((f)->out_w >= 1 && (f)->out_w <= (f)->w && (f)->out_w <= MOST_SAMPLES && (f)->w <= MOST_SOURCE && \
	(f)->out_h >= 1 && (f)->out_h <= (f)->h && (f)->out_h <= MOST_SAMPLES && (f)->h <= MOST_SOURCE && NOT_TOO_SMALL((f)->w, (f)->out_w) && NOT_TOO_SMALL((f)->h, (f)->out_h) && (f)->orientation >= 1 && (f)->orientation <= 8)
#define COLUMN_GROUPS(columns, w) ((columns).start >= 0 && (columns).start < (columns).end && (columns).end <= (w) && \
	(columns).start % 4 == 0 && ((columns).end % 4 == 0 || (columns).end == (w)))
/* So many pixels are in the rows that come. */
#define FILTER_ACROSS(f) ((f)->left + (f)->w)
#define FILTER_SIZES(f) (FILTER_SIDES(f) && (f)->left >= 0 && (f)->left <= MOST_SOURCE - (f)->w && (f)->way >= WAY_COPY && (f)->way <= WAY_LANCZOS && \
	((f)->way != WAY_COPY || ((f)->w == (f)->out_w && (f)->h == (f)->out_h)) && \
	((f)->way != WAY_HALF || ((f)->w == 2 * (f)->out_w && (f)->h == 2 * (f)->out_h)) && \
	((f)->way != WAY_AREA || (AREAS((f)->x) && AREAS((f)->y) && (f)->y.src == (f)->h && (f)->y.dst == (f)->out_h)))

/* The numbers change with each source row. Between two calls: */
#define FILTER_CHOICE(f) (COLUMN_GROUPS((f)->above, (f)->w) && COLUMN_GROUPS((f)->below, (f)->out_w))
#define FILTER_STATE(f) (FILTER_CHOICE(f) && (f)->skip >= 0 && (f)->fed >= 0 && (f)->fed <= (f)->h && (f)->done >= 0 && (f)->done <= (f)->out_h && \
	((f)->way != WAY_COPY || (f)->done == (f)->fed) && \
	((f)->way != WAY_HALF || (f)->done == (f)->fed / 2) && \
	((f)->way != WAY_AREA || (((f)->done == (f)->out_h || (f)->next == (f)->fed) && AREA_TOTAL(f) && WAITING(f))) && \
	((f)->way != WAY_LANCZOS || (STRIPS_STATE((f)->strips) && (f)->strips->fed == (f)->fed && (f)->strips->done == (f)->done)) && \
	IN_RESULT(f, (f)->changed) && FILTER_COMPARED(f))
#define WAITING(f) ((f)->wait >= 0 && (f)->wait <= 256 && (f)->longer >= 0 && (f)->longer <= 256)
#define AREA_TOTAL(f) ((f)->total >= 0 && (f)->total <= (f)->y.most)
/* The result has other sides if it's turned. */
#define RESULT_W(f) ((f)->orientation >= 5 ? (f)->out_h : (f)->out_w)
#define RESULT_H(f) ((f)->orientation >= 5 ? (f)->out_w : (f)->out_h)
#define IN_RESULT(f, r) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && \
	(r).x <= RESULT_W(f) - (r).w && (r).y <= RESULT_H(f) - (r).h)
#define FILTER_CHANGES(f) (f)->fed, (f)->done, (f)->next, (f)->total, (f)->clear, (f)->rounded, (f)->wait, (f)->longer, (f)->skip, (f)->changed; \
	IF_ANY((f)->line); IF_ANY((f)->held); IF_ANY((f)->sums); (f)->way == WAY_LANCZOS: STRIPS_CHANGES((f)->strips) FILTER_REPEATS_CHANGE(f)
/* The same for functions that can have none. A loop accepts only one place behind each condition. */
#define FILTER_PARTS(when, f) when && (f) != NULL: FIELDS(f, fed, changed); \
	when && (f) != NULL && (f)->line != NULL: whole((f)->line); when && (f) != NULL && (f)->held != NULL: whole((f)->held); \
	when && (f) != NULL && (f)->sums != NULL: whole((f)->sums); when && (f) != NULL && (f)->strips != NULL: STRIPS_NUMBERS((f)->strips)

#define FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_BUFFERS(f) && FILTER_STATE(f))
/* The picture for the result */
#define FILTER_RESULT(f, out) (PRODUCT((f)->out_w, (f)->out_h) <= 1 << 26 && object(out, 4 * PRODUCT((f)->out_w, (f)->out_h)))

/* The bytes of all blocks of a filter */
#define FILTER_BYTES(f) (sizeof(Filter) + FILTER_BLOCK_BYTES(f) + ((f)->way == WAY_LANCZOS ? STRIPS_BYTES((f)->strips) : 0))
#define FILTER_BLOCK_BYTES(f) (((f)->way == WAY_COPY ? 0 : STRIPS_LINE((f)->out_w)) + ((f)->way == WAY_HALF ? 4 * (f)->w : (f)->way == WAY_AREA ? AREA_BYTES(f) : 0))
#define AREA_BYTES(f) (TABLE_BYTES((f)->out_w, (f)->column_pairs) + AREA_ROW((f)->w, (f)->column_pairs))

/* In frees(): all blocks of a filter, if there is one */
#define FILTER_MEMORY(f) (f) != NULL: (f), (f)->columns, (f)->line, (f)->held, (f)->sums, (f)->strips REPEATS_FREED(f)

/* For a picture of w x h BGRA pixels. They must be opaque unless alpha is
 * set. The EXIF orientation applies to the result, so orientations of five
 * and more exchange its sides. The last column and row can be incomplete:
 * the padding is what they lack, in eighths of a pixel. Returns NULL if
 * resizable() in geometry.h is false, or if memory runs out. Proof: separate */
Filter *resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha,
	int pad_x, int pad_y, enum Kernel kernel)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || (FILTER(returned) && returned->w == w && returned->h == h &&
		returned->out_w == out_w && returned->out_h == out_h && returned->orientation == orientation))
	gives(returned == NULL || (returned->left == 0 && returned->skip == 0))
	gives(returned == NULL || (returned->fed == 0 && !returned->update && missing(returned->repeats)))
	gives(returned != NULL || heap_can_fail || !RESIZABLE(w, h, out_w, out_h, orientation, pad_x, pad_y))
	gives(returned == NULL || (heap_grew(FILTER_BYTES(returned)) && heap_peak(FILTER_BYTES(returned))))
);
/* For pictures whose rows often repeat the one above them in most columns: use these columns of the new rows again. The result is
 * the same. Returns 0 if memory runs out. */
int resize_repeats(Filter *f)
PROMISE(
	needs(FILTER(f) && f->fed == 0 && f->repeats == NULL && !f->update)
	writes(heap, pointer(f->repeats))
	gives(returned ? NEW_REPEATS(f) : missing(f->repeats))
	gives(returned || heap_can_fail)
);
/* The source of this new filter is only a part of a larger picture: it begins behind `left` pixels of each row, and below `top` rows. From now on,
 * resize_rows() gets all rows of that picture, and passes over everything outside of the part. */
static inline void
resize_part(Filter *f, int left, int top)
{
	f->left = left;
	f->skip = top;
}
void resize_free(Filter *f)
PROMISE(
	needs(f == NULL || (object(f, sizeof(Filter)) && FILTER_OWNED(f)))
	writes(heap)
	frees(FILTER_MEMORY(f))
);

/* Add the next rows, which are stride bytes apart. This finishes the rows of
 * out that depend on nothing below. Rows behind the last one don't count. */
void resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(FILTER(f) && SOURCE_ROWS(rows, stride, count, FILTER_ACROSS(f)) && FILTER_RESULT(f, out))
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
);
/* Reduce a whole picture, which has nothing else. The filter can be used again. */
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
	needs(FILTER(f) && f->repeats == NULL && PRODUCT(f->w, f->h) <= 1 << 26 && object(pixels, 4 * PRODUCT(f->w, f->h)) && FILTER_RESULT(f, picture))
	needs(IN_CANVAS(part, f->w, f->h))
	writes(whole(picture), f->update, f->above, f->below, FILTER_CHANGES(f))
	gives(FILTER_STATE(f) && IN_RESULT(f, returned))
);

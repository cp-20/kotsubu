/* Reduces the canvases of an animation, and finds what changed. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "marks.h"
#include "rect.h"
#include "slack.h"

typedef struct {
	int w, h, out_w, out_h;
	int half;
	int across;                /* the sum of the weights of the columns */
	/* Each new row and column has the same number of pairs. */
	int row_pairs, column_pairs;
	Pair *rows, *columns;
	int16_t *sums;             /* a row of source pixels, 16 bits per channel */
	uint16_t *marks;           /* of the new pixels, and one word more */
} Shrink;

/* What the proofs have to know about it. Its buffers belong to it. */
#define SHRINK(s) (SHRINK_TABLES(s) && SHRINK_MARKS(s))
#define SHRINK_TABLES(s) (object(s, sizeof(Shrink)) && SHRINK_SIZES(s) && \
	((s)->half ? (s)->rows == NULL && (s)->columns == NULL && (s)->sums == NULL : \
		SHRINK_ROWS(s) && SHRINK_COLUMNS(s) && SHRINK_SUMS(s)))
#define SHRINK_SIZES(s) ((s)->out_w >= 1 && (s)->out_w <= (s)->w && (s)->w <= MOST_SAMPLES && \
	(s)->out_h >= 1 && (s)->out_h <= (s)->h && (s)->h <= MOST_SAMPLES && \
	((s)->half ? (s)->w == 2 * (s)->out_w && (s)->h == 2 * (s)->out_h : (s)->across >= 1 && (s)->across <= 1 << 14))
#define SHRINK_ROWS(s) ((s)->row_pairs >= 1 && (s)->row_pairs <= MOST_PAIRS && PAIR_TABLE((s)->rows, (s)->out_h, (s)->row_pairs))
#define SHRINK_COLUMNS(s) ((s)->column_pairs >= 1 && (s)->column_pairs <= MOST_PAIRS && \
	PAIR_TABLE((s)->columns, (s)->out_w, (s)->column_pairs) && \
	PLACED((s)->columns, ALL_PAIRS((s)->out_w, (s)->column_pairs), (s)->w, 8))
#define SHRINK_WORDS(s) PRODUCT((s)->out_h, MARK_WORDS((s)->out_w))
#define SHRINK_MARKS(s) (SHRINK_WORDS(s) <= 1 << 23 && object((s)->marks, 2 * SHRINK_WORDS(s) + 2))
/* The last vectors of a row can pass its end. */
#define SHRINK_SUMS(s) object((s)->sums, 8 * (s)->w + 64)
#define SHRINK_OWNED(s) (OWNED((s)->rows) && OWNED((s)->columns) && OWNED((s)->sums) && OWNED((s)->marks))
/* The bytes of all its blocks */
#define SHRINK_BYTES(s) (sizeof(Shrink) + 2 * SHRINK_WORDS(s) + 2 + ((s)->half ? 0 : \
	TABLE_BYTES((s)->out_h, (s)->row_pairs) + TABLE_BYTES((s)->out_w, (s)->column_pairs) + 8 * (s)->w + 64))
/* The source has 4 bytes for each pixel, or one with indices of colors. Vectors also read 16 bytes behind it. */
#define SHRINK_SOURCE(s, src, indexed) (PRODUCT((s)->w, (s)->h) <= 1 << 26 && object(src, ((indexed) ? 1 : 4) * PRODUCT((s)->w, (s)->h) + 16))
/* The colors of the last source with indices. Reading them needs less time from a constant place. */
extern uint32_t shrink_palette[256];

/* For canvases with only opaque pixels and zeros, and 16 more bytes behind
 * them. Each new pixel is the average of the area below it. With grid, a
 * reduction of more than two uses only two samples in each direction. This
 * limits the number of new colors in line art. The same happens if there are
 * more rows for each new one than areas_fit() in areas.h allows. No side can
 * grow. Returns NULL if resizable() in geometry.h is false, or if memory runs
 * out. */
Shrink *shrink_new(int w, int h, int out_w, int out_h, int grid)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || (SHRINK(returned) && returned->w == w && returned->h == h && returned->out_w == out_w && returned->out_h == out_h))
	gives(returned != NULL || heap_can_fail || !REDUCES(w, h, out_w, out_h))
	gives(returned == NULL || (heap_grew(SHRINK_BYTES(returned)) && heap_peak(SHRINK_BYTES(returned))))
);
void shrink_free(Shrink *s)
PROMISE(
	needs(s == NULL || (object(s, sizeof(Shrink)) && SHRINK_OWNED(s)))
	writes(heap)
	frees(s != NULL: s, s->rows, s->columns, s->sums, s->marks)
);

/* In promises: outside of the rectangle, the new canvas is the same as the last one. Inside of it, the last one
 * gets the new pixel, which has a mark if it's another one. */
#if defined(CBMC) && defined(FOLLOWS_MARKS)
#define CANVAS_KEEPS(canvas, w, h, r) (!PIXEL_IN(((Rect) { 0, 0, w, h })) || PIXEL_IN(r) || PIXEL_OF(canvas, w) == last_pixel)
#define CHANGE_KNOWN(canvas, last, marks, w, h, r) (!PIXEL_IN(((Rect) { 0, 0, w, h })) || (PIXEL_OF(last, w) == PIXEL_OF(canvas, w) && \
	(PIXEL_OF(canvas, w) == last_pixel || (PIXEL_IN(r) && PIXEL_MARKED(marks, w)))))
#else
#define CANVAS_KEEPS(canvas, w, h, r) 1
#define CHANGE_KNOWN(canvas, last, marks, w, h, r) 1
#endif

/* Update canvas for the pixels of src which changed: only those with marks in
 * this rectangle. Returns the rectangle that is different now, which is empty
 * if there is no difference. s->marks has the marks in its rows. With 256
 * colors, src has a byte for each pixel, which is the index of its color. */
Rect shrink_update(const Shrink *s, const uint8_t *src, const uint32_t *colors, Rect changed, const uint16_t *marks, uint8_t *canvas)
PROMISE(
	needs(SHRINK(s) && IN_CANVAS(changed, s->w, s->h))
	needs(colors == NULL ? SHRINK_SOURCE(s, src, 0) : object(colors, 1024) && SHRINK_SOURCE(s, src, 1))
	needs(PRODUCT(s->h, MARK_WORDS(s->w)) <= 1 << 23 && object(marks, 2 * PRODUCT(s->h, MARK_WORDS(s->w))))
	needs(PRODUCT(s->out_w, s->out_h) <= 1 << 26 && object(canvas, 4 * PRODUCT(s->out_w, s->out_h)))
	needs(PIXEL_IS_OLD(canvas, s->out_w, s->out_h))
	writes(whole(canvas), whole(s->marks), whole(shrink_palette) MARK_VARIABLES; IF_ANY(s->sums))
	gives(IN_CANVAS(returned, s->out_w, s->out_h))
	gives(CHANGE_HAS_MARK(canvas, s->marks, s->out_w, s->out_h))
);
/* The same without marks for a source of the same size, with any alpha. Transparent pixels become zero. */
Rect copy_update(const uint8_t *src, int w, Rect changed, uint8_t *canvas)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && IN_CANVAS(changed, w, MOST_SAMPLES) && PRODUCT(changed.y + changed.h, w) <= 1 << 26)
	needs(object(src, 4 * PRODUCT(changed.y + changed.h, w)) && object(canvas, 4 * PRODUCT(changed.y + changed.h, w)))
	writes(whole(canvas))
	gives(IN_CANVAS(returned, w, changed.y + changed.h))
);
/* Mark in the rows of this rectangle, which has all changes, what differs from the last canvas. Then that is the same
 * as the new one. */
void mark_changes(const uint8_t *canvas, int w, int h, Rect changed, uint8_t *last, uint16_t *marks)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && IN_CANVAS(changed, w, h) && PRODUCT(h, w) <= 1 << 26)
	needs(object(canvas, 4 * PRODUCT(h, w)) && object(last, 4 * PRODUCT(h, w)))
	needs(PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(PIXEL_IS_OLD(last, w, h) && CANVAS_KEEPS(canvas, w, h, changed))
	writes(whole(last), whole(marks) MARK_VARIABLES)
	gives(CHANGE_KNOWN(canvas, last, marks, w, h, changed))
);
/* Update what is on the screen from a canvas with h rows, which has changed only in this rectangle, and
 * mark in its rows what changed on the screen. A change that nobody sees with this step of waves is left out.
 * Pixels with marks in `mixed` show a frame with losses. There, 2 × 2 pixels share a color, so all of them get marks if one changes.
 * And decoders mix it with those around it, so where a color changes visibly, all pixels of the eight groups around it get marks, too: with only some
 * of a group, right colors would be next to mixed ones. Without `mixed`, that can be any pixel.
 * Transparent pixels of the canvas have to be zero, as all functions here and those of GIF files leave them. Otherwise,
 * colors that nobody sees would count as changes.
 * Returns the smallest rectangle with all marks. `differs` has marks for at least the pixels of the canvas that
 * are not as they were at the last call, or is NULL. *clear gets 1 if some of the new pixels aren't opaque. */
Rect mark_update(const uint8_t *canvas, const uint16_t *differs, const uint16_t *mixed, int w, int h, Rect changed, int step, uint8_t *screen, uint16_t *marks, int *clear)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && IN_CANVAS(changed, w, h) && PRODUCT(h, w) <= 1 << 26 && step >= 0 && step <= 1000)
	needs(object(canvas, 4 * PRODUCT(h, w)) && object(screen, 4 * PRODUCT(h, w)))
	needs(PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(missing(differs) || object(differs, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(missing(mixed) || object(mixed, 2 * PRODUCT(h, MARK_WORDS(w))))
	needs(object(clear, sizeof(*clear)))
	writes(whole(screen), whole(marks), *clear MARK_VARIABLES)
	gives(IN_CANVAS(returned, w, h) && (*clear == 0 || *clear == 1))
);

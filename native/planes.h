/* Reduces brightness and colors separately. JPEG files store both like lossy
 * WebP files do, so nothing has to become RGB if a photo stays one. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"

/* A direction: the pixels of the picture before and after the reduction. The
 * plane has `samples` of the source for each `per` pixels, and `from` of them
 * in all. The last one can be partly behind the picture. */
typedef struct {
	int before, after, samples, per, from;
} Side;
#define SIDE(s) ((s).after >= 1 && (s).after <= MOST_SAMPLES && (s).before >= 1 && (s).before <= MOST_SAMPLES && \
	(s).samples >= 1 && (s).samples <= 64 && (s).per >= 1 && (s).per <= 64 && (s).from >= 1 && (s).from <= MOST_SAMPLES)
/* Colors can have half the size of the picture. */
#define NEW_SAMPLES(side, half) ((half) ? ((side).after + 1) / 2 : (side).after)

/* What the values of a result mean. The samples are those of JPEG files, which
 * use all values of a byte. With JPEG_RANGE nothing changes, so that is also for
 * lossy WebP files that become new ones. */
enum Range { JPEG_RANGE, WEBP_BRIGHTNESS, WEBP_COLORS };

/* One of the three planes */
typedef struct {
	int from, w, h;            /* source columns, new columns and rows before exchanging both */
	int half, flip, turn;      /* flip: the first row becomes the last one */
	enum Range range;
	int copy;                  /* no reduction */
	Lanczos down;
	Pair *rows;
	int row_pairs;
	int32_t *offsets;          /* for each new column, in bytes */
	int16_t *weights;          /* vectors for each new column */
	int vectors;
	int16_t *sums;             /* a new row with all source columns */
	uint8_t *lines;            /* turn: eight new rows, which will be columns */
	uint8_t *out;
	int stride;
	int done;                  /* new rows */
	Window window;             /* the source rows below the next new one */
} Plane;

/* What the proofs have to know about a plane. This stays the same: */
#define PLANE_SIZES(p) ((p)->from >= 1 && (p)->from <= MOST_SAMPLES && (p)->w >= 1 && (p)->w <= MOST_SAMPLES && \
	(p)->h >= 1 && (p)->h <= MOST_SAMPLES && AXIS((p)->down) && (p)->down.to == (p)->h && \
	(p)->row_pairs >= 0 && (p)->row_pairs <= MOST_PAIRS && (p)->vectors >= 0 && (p)->vectors <= MOST_PAIRS / 4 && \
	((p)->copy ? (p)->w == (p)->from && (p)->h == (p)->down.from : (p)->row_pairs >= 1 && (p)->vectors >= 1) && \
	(p)->stride >= ROUND_UP(PLANE_W(p), PLANE_BLOCK(p)) && (p)->stride <= 1 << 14)
#define ROUND_UP(n, multiple) (((n) + (multiple) - 1) & -(multiple))
#define PLANE_BLOCK(p) ((p)->half ? 8 : 16)
#define PLANE_W(p) ((p)->turn ? (p)->h : (p)->w)
#define PLANE_H(p) ((p)->turn ? (p)->w : (p)->h)
/* Its buffers belong to it. */
#define PLANE_BUFFERS(p) (((p)->turn ? PLANE_LINES(p) : (p)->lines == NULL) && \
	((p)->copy ? (p)->rows == NULL && (p)->offsets == NULL && (p)->weights == NULL && (p)->sums == NULL : \
		PAIR_TABLE((p)->rows, (p)->h, (p)->row_pairs) && PLANE_COLUMNS(p) && object((p)->sums, 2 * PLANE_SUMS(p))))
#define PLANE_LINES(p) object((p)->lines, 8 * ROUND_UP((p)->w, 8))
#define PLANE_SUMS(p) (ROUND_UP((p)->from, 16) + 8 * (p)->vectors)
#define PLANE_COLUMNS(p) (object((p)->offsets, 4 * ROUND_UP((p)->w, 8)) && \
	PLANE_VECTORS(p) >= 1 && PLANE_VECTORS(p) <= 1 << 23 && object((p)->weights, 16 * PLANE_VECTORS(p)) && \
	PLACED_BYTES((p)->offsets, ROUND_UP((p)->w, 8), (p)->from))
#define PLANE_VECTORS(p) PRODUCT(ROUND_UP((p)->w, 8), (p)->vectors)
/* The bytes of all its blocks */
#define PLANE_BYTES(p) (sizeof(Plane) + ((p)->turn ? 8 * ROUND_UP((p)->w, 8) : 0) + \
	((p)->copy ? 0 : TABLE_BYTES((p)->h, (p)->row_pairs) + COLUMN_BYTES(p)))
#define COLUMN_BYTES(p) (4 * ROUND_UP((p)->w, 8) + 16 * PLANE_VECTORS(p) + 2 * PLANE_SUMS(p))
/* Another table for the columns, which plane_new() frees again */
#define SPARE_BYTES(p) ((p)->copy ? 0 : (uint64_t) sizeof(Pair) * ALL_PAIRS((p)->w, 4 * (p)->vectors))
/* The offsets in bytes of all new columns are inside of a row. */
#define PLACED_BYTES(offsets, all, from) \
	(any_entry >= (all) || (uint32_t) (offsets)[any_entry] <= 2 * ((from) - 1))
/* Between two calls. The next new row needs all rows of the window. Behind
 * the last one, this is a row that never arrives. */
#define PLANE_STATE(p) ((p)->done >= 0 && (p)->done <= (p)->h && (p)->window.start >= 0 && \
	(p)->window.start < (p)->window.end && (p)->window.end - (p)->window.start <= PLANE_WINDOW(p) && \
	(p)->window.end <= (p)->down.from + 1 && ((p)->done < (p)->h || (p)->window.start == (p)->down.from) && \
	(!(p)->copy || (p)->window.start == (p)->done))
#define PLANE_WINDOW(p) ((p)->copy ? 1 : 2 * (p)->row_pairs)

#define PLANE(p) (object(p, sizeof(Plane)) && PLANE_SIZES(p) && PLANE_BUFFERS(p) && PLANE_STATE(p))
/* The result belongs to the caller, and consists of complete macroblocks. */
#define PLANE_OUT(p) (PRODUCT(ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), (p)->stride) <= 1 << 27 && \
	object((p)->out, PRODUCT(ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), (p)->stride)))
#define PLANE_OWNED(p) (OWNED((p)->rows) && OWNED((p)->offsets) && OWNED((p)->weights) && OWNED((p)->sums) && OWNED((p)->lines))

/* half: the result has a sample for 2 × 2 pixels. The EXIF orientation applies
 * to it. It goes to out, whose rows are stride bytes apart, and consists of
 * complete macroblocks of 16 × 16 pixels: what is behind the picture repeats
 * its edge. Returns NULL if memory runs out. */
Plane *plane_new(Side x, Side y, int orientation, int half, enum Range range, uint8_t *out, int stride)
PROMISE(
	needs(SIDE(x) && SIDE(y) && orientation >= 1 && orientation <= 8 && stride <= 1 << 14)
	needs(stride >= ROUND_UP(NEW_SAMPLES((orientation >= 5 ? y : x), half), half ? 8 : 16))
	writes(heap)
	gives(returned == NULL || (PLANE(returned) && returned->out == out && returned->stride == stride))
	gives(returned == NULL || (returned->turn == (orientation >= 5) && !returned->half == !half &&
		returned->w == NEW_SAMPLES(x, half) && returned->h == NEW_SAMPLES(y, half)))
	gives(returned == NULL || (returned->from == x.from && returned->down.from == y.from))
	gives(returned == NULL || (heap_grew(PLANE_BYTES(returned)) && heap_peak(PLANE_BYTES(returned) + SPARE_BYTES(returned))))
);
void plane_free(Plane *p)
PROMISE(
	needs(p == NULL || (object(p, sizeof(Plane)) && PLANE_OWNED(p)))
	writes(heap)
	frees(p != NULL: p, p->rows, p->offsets, p->weights, p->sums, p->lines)
);

/* The source rows that a new one needs, at most */
int plane_window(const Plane *p)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p))
	writes()
	gives(returned == PLANE_WINDOW(p) && returned >= 1 && returned <= 2 * MOST_PAIRS)
);
/* The first row that is still necessary */
int plane_next(const Plane *p)
PROMISE(
	needs(object(p, sizeof(Plane)))
	writes()
	gives(returned == p->window.start)
);
/* Finish what depends on rows before `end` only. rows starts with row
 * `first`. Up to 15 bytes behind each row are read, and one more row. After
 * this, less rows are necessary than plane_window() says. */
void plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end)
PROMISE(
	needs(PLANE(p) && PLANE_OUT(p) && first >= 0 && first <= p->window.start && first <= end && end <= p->down.from)
	needs(stride >= p->from + 15 && stride <= 1 << 16 && PRODUCT(end - first + 1, stride) <= 1 << 30)
	needs(object(rows, PRODUCT(end - first + 1, stride)))
	writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
	gives(PLANE_STATE(p) && end < p->window.end)
);

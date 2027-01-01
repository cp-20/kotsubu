/* Reduces brightness and colors separately. JPEG files store both like lossy
 * WebP files do, so nothing has to become RGB if a photo stays one. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "planned.h"

/* A direction: the pixels of the picture before and after the reduction. The
 * plane has `samples` of the source for each `per` pixels, and `from` of them
 * in all. The last one can be partly behind the picture. */
typedef struct {
	int before, after, samples, per, from;
} Side;
#define SIDE(s) ((s).after >= 1 && (s).after <= MOST_SAMPLES && (s).before >= 1 && (s).before <= MOST_SOURCE && \
	(s).samples >= 1 && (s).samples <= 64 && (s).per >= 1 && (s).per <= 64 && (s).from >= 1 && (s).from <= MOST_SOURCE)
/* Colors can have half the size of the picture. */
#define NEW_SAMPLES(side, half) ((half) ? ((side).after + 1) / 2 : (side).after)

/* What the values of a result mean. The samples are those of JPEG files, which
 * use all values of a byte. With JPEG_RANGE nothing changes, so that is also for
 * lossy WebP files that become new ones. FROM_...: the samples are those of a
 * lossy WebP file, which use fewer values, and the result is a JPEG file. */
enum Range { JPEG_RANGE, WEBP_BRIGHTNESS, WEBP_COLORS, FROM_BRIGHTNESS, FROM_COLORS };

/* The weights of two adjacent source samples, or rows, for each of two new ones */
typedef struct {
	int16_t weight[2][2];
} Two;

/* The weights for a direction. Two new samples which are next to each other in the result, from
 * an even one on, have the same source samples. */
typedef struct {
	int pairs;                 /* of source samples, for each two new ones */
	int single;                /* and for only one: a table that is gone */
	Window *windows;           /* the source samples */
	Two *weights;
} Twos;
/* The number of windows for n new rows, and for n new columns, of which eight are made at once */
#define ROW_TWOS(n) (((n) + 1) / 2)
#define COLUMN_TWOS(n) (ROUND_UP(n, 8) / 2)

/* One of the three planes */
typedef struct {
	Side x, y;
	int from, w, h;            /* source columns, new columns and rows before exchanging both */
	int lobes;                 /* of the kernel, see Lanczos */
	int half, mirror, flip, turn; /* mirror: the first column becomes the last one. flip: the same for rows */
	enum Range range;
	int copy;                  /* no reduction */
	Twos down, across;
	int16_t *sums;             /* four new rows with all source columns: a vector has two columns */
	uint8_t *lines;            /* copy and turn: eight rows, which will be columns */
	uint8_t *out;
	int stride;
	int done;                  /* new rows */
	Window window;             /* the source rows below the next new ones */
} Plane;
/* Where the next new row goes, before exchanging both */
#define NEXT_ROW(p) ((p)->flip ? (p)->h - 1 - (p)->done : (p)->done)

/* What the proofs have to know about a plane. This stays the same: */
#define PLANE_SIZES(p) ((p)->from >= 1 && (p)->from <= MOST_SOURCE && (p)->w >= 1 && (p)->w <= MOST_SAMPLES && \
	(p)->h >= 1 && (p)->h <= MOST_SAMPLES && (p)->y.from >= 1 && (p)->y.from <= MOST_SOURCE && \
	((p)->copy ? (p)->w == (p)->from && (p)->h == (p)->y.from : TWOS_SIZES((p)->down) && TWOS_SIZES((p)->across) && 2 * (p)->across.pairs <= (p)->from + 1) && \
	(p)->stride >= ROUND_UP(PLANE_W(p), PLANE_BLOCK(p)) && (p)->stride <= 1 << 14)
#define TWOS_SIZES(t) ((t).pairs >= 1 && (t).pairs <= MOST_PAIRS)
#define ROUND_UP(n, multiple) (((n) + (multiple) - 1) & -(multiple))
#define PLANE_BLOCK(p) ((p)->half ? 8 : 16)
#define PLANE_W(p) ((p)->turn ? (p)->h : (p)->w)
#define PLANE_H(p) ((p)->turn ? (p)->w : (p)->h)
/* Its buffers belong to it. */
#define PLANE_BUFFERS(p) (((p)->copy && (p)->turn ? PLANE_LINES(p) : (p)->lines == NULL) && \
	((p)->copy ? NO_TWOS((p)->down) && NO_TWOS((p)->across) && (p)->sums == NULL : \
		TWOS_TABLES((p)->down, ROW_TWOS((p)->h)) && TWOS_TABLES((p)->across, COLUMN_TWOS((p)->w)) && \
		STARTS_INSIDE((p)->across.windows, COLUMN_TWOS((p)->w), (p)->from) && \
		object((p)->sums, SUMS_BYTES(p))))
#define PLANE_LINES(p) object((p)->lines, 8 * ROUND_UP((p)->w, 8))
#define SUMS_BYTES(p) (8 * ROUND_UP((p)->from, 16) + 16 * (p)->across.pairs)
#define NO_TWOS(t) ((t).windows == NULL && (t).weights == NULL)
/* A table with so many windows */
#define TWOS_TABLES(t, all) (TWOS_SIZES(t) && PRODUCT(all, (t).pairs) >= 1 && PRODUCT(all, (t).pairs) <= 1 << 26 && \
	object((t).windows, sizeof(Window) * (all)) && object((t).weights, sizeof(Two) * PRODUCT(all, (t).pairs)))
/* All of these windows start inside of a row. */
#define STARTS_INSIDE(windows, all, from) (any_entry >= (all) || (uint32_t) (windows)[any_entry].start < (from))
/* The bytes of all its blocks */
#define PLANE_BYTES(p) (sizeof(Plane) + ((p)->copy && (p)->turn ? 8 * ROUND_UP((p)->w, 8) : 0) + \
	((p)->copy ? 0 : TWOS_BYTES((p)->down, ROW_TWOS((p)->h)) + TWOS_BYTES((p)->across, COLUMN_TWOS((p)->w)) + SUMS_BYTES(p)))
#define TWOS_BYTES(t, all) (sizeof(Window) * (all) + sizeof(Two) * PRODUCT(all, (t).pairs))
/* Other tables, which plane_new() frees again */
#define SPARE_BYTES(p) ((p)->copy ? 0 : ALONE_BYTES((p)->down, (p)->h) + ALONE_BYTES((p)->across, (p)->w))
#define ALONE_BYTES(t, n) ((uint64_t) sizeof(Pair) * ALL_PAIRS(n, (t).single))
/* Between two calls. The next new rows need all rows of the window. Behind
 * the last one, this is a row that never arrives. */
#define PLANE_STATE(p) ((p)->done >= 0 && (p)->done <= (p)->h && (p)->window.start >= 0 && \
	(p)->window.start < (p)->window.end && (p)->window.end - (p)->window.start <= PLANE_WINDOW(p) && \
	(p)->window.end <= (p)->y.from + 1 && ((p)->done < (p)->h ? (p)->window.end <= (p)->y.from : (p)->window.start == (p)->y.from) && \
	(!(p)->copy || (p)->window.start == (p)->done))
#define PLANE_WINDOW(p) ((p)->copy ? 1 : 2 * (p)->down.pairs)

#define PLANE(p) (object(p, sizeof(Plane)) && PLANE_SIZES(p) && PLANE_BUFFERS(p) && PLANE_STATE(p))
/* The result belongs to the caller, and consists of complete macroblocks. */
#define PLANE_OUT(p) (PRODUCT(ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), (p)->stride) <= 1 << 27 && \
	object((p)->out, PRODUCT(ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), (p)->stride)))
#define PLANE_OWNED(p) (OWNED((p)->down.windows) && OWNED((p)->down.weights) && OWNED((p)->across.windows) && \
	OWNED((p)->across.weights) && OWNED((p)->sums) && OWNED((p)->lines))

/* half: the result has a sample for 2 × 2 pixels. The EXIF orientation applies
 * to it. It goes to out, whose rows are stride bytes apart, and consists of
 * complete macroblocks of 16 × 16 pixels: what is behind the picture repeats
 * its edge. lobes: of the kernel, see Lanczos.
 * `like` can be another plane whose weights this one can copy if they are
 * the same, or NULL. Returns NULL if memory runs out. */
Plane *plane_new(Side x, Side y, int orientation, int half, enum Range range, int lobes, const Plane *like, uint8_t *out, int stride)
PROMISE(
	needs(SIDE(x) && SIDE(y) && orientation >= 1 && orientation <= 8 && stride <= 1 << 14 && (lobes == 2 || lobes == 3))
	needs(stride >= ROUND_UP(NEW_SAMPLES((orientation >= 5 ? y : x), half), half ? 8 : 16))
	needs(like == NULL || PLANE(like))
	writes(heap)
	gives(returned == NULL || (PLANE(returned) && returned->out == out && returned->stride == stride))
	gives(returned == NULL || (returned->turn == (orientation >= 5) && !returned->half == !half &&
		returned->w == NEW_SAMPLES(x, half) && returned->h == NEW_SAMPLES(y, half)))
	gives(returned == NULL || (returned->from == x.from && returned->y.from == y.from))
	gives(returned == NULL || (heap_grew(PLANE_BYTES(returned)) && heap_peak(PLANE_BYTES(returned) + SPARE_BYTES(returned))))
);
void plane_free(Plane *p)
PROMISE(
	needs(p == NULL || (object(p, sizeof(Plane)) && PLANE_OWNED(p)))
	writes(heap)
	frees(p != NULL: p, p->down.windows, p->down.weights, p->across.windows, p->across.weights, p->sums, p->lines)
);

/* The source rows that two new ones need, at most */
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
 * `first`. Up to 15 bytes behind each row are read, and one more row, whose bytes don't count. After
 * this, less rows are necessary than plane_window() says. */
void plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end)
PROMISE(
	needs(PLANE(p) && PLANE_OUT(p) && first >= 0 && first <= p->window.start && first <= end && end <= p->y.from)
	needs(stride >= p->from + 15 && stride <= 1 << 16 && PRODUCT(end - first + 1, stride) <= 1 << 30)
	needs(stride <= 1 << 15 || p->y.from <= MOST_SAMPLES)
	needs(object(rows, PRODUCT(end - first, stride) + p->from + 15))
	writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
	gives(PLANE_STATE(p) && end < p->window.end)
);

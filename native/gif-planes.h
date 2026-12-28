/* Reduces the canvases of an opaque animation. This goes to brightness
 * and colors at once, as lossy WebP files have them: a value for U and V
 * stands for 2 × 2 pixels. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "marks.h"
#include "rect.h"
#include "simd.h"
#include "slack.h"
#include "vp8/encoder.h"

enum {
	PLANES_BLOCK = 8,                 /* new pixels which are computed together, in two rows */
	BLOCK_UNITS = PLANES_BLOCK / 2,         /* of two new pixels, with one color */
	/* The rows below two new ones. More of them have the weight zero, see
	 * areas_fit(). */
	MOST_ROWS = 2 * (64 + 2) + 2,
	MOST_TERMS = 1 << 12,      /* 4 of 8192 samples for each of two new pixels */
	MOST_BLOCKS = MOST_SAMPLES / PLANES_BLOCK,
	MARKS_BEHIND = 7,          /* words, because spread_colors() goes through eight at a time */
	FOURS_APART = 2,           /* samples between the terms for the same four pixels */
};

/* The weights of up to four samples for each of two new pixels, all of which
 * are among eight samples that follow each other */
typedef struct {
	uint8_t pick[16];          /* the samples: four for the first pixel, then four for the second */
	int16_t weight[8];
	int at;                    /* the first one of the eight */
	int unused[3];
} Term;

/* Two source rows, and their weights for two new rows and their colors. The
 * vectors repeat the weights for all pixels. */
typedef struct {
	vec light[2][2];           /* for each new row, and each source row: for both parts of the
	                            * brightness, see video_color() */
	vec tint;                  /* for a color of one source row, and then of the other one */
	int row[2];
	int any[2];                /* does a new row need one of them? */
} RowPair;

/* All rows below two new ones */
typedef struct {
	int pairs;
	int odd;                   /* only the first row of the last pair counts */
	int light[2], tint;        /* the sums of their weights */
} Below;

typedef struct {
	int w, h, out_w, out_h;
	int copies;                /* there is no reduction */
	int blocks;                /* of a new row */
	int lines;                 /* two new rows each */
	int stride;                /* of the brightness, a multiple of 16 */
	/* What the caller allows, nothing at first, and the same for the last block of a row if only a
	 * part of it is in the picture */
	Slack slack, partial;
	/* The brightness has four times so many bytes. Then follow U and V. */
	uint32_t quarter;
	uint8_t *y;
	uint16_t *marks;
	/* Each line has a Below and room for row_pairs pairs. */
	Below *below;
	RowPair *rows;
	/* Each unit has `terms` terms. These need the samples in the span of a block. */
	Term *units;
	Window *spans;
	int row_pairs, terms;
	int by_four;               /* Two units after each other each have a part of the same four new pixels. */
	float across;              /* the sum of the weights of columns */
	int16_t *sums;             /* of columns: two rows of brightness, then U and V */
} Planes;

/* What the proofs have to know about it. Its buffers belong to it. */
#define PLANES_SIZES(p) ((p)->w >= 1 && (p)->w <= MOST_SAMPLES && (p)->h >= 1 && (p)->h <= MOST_SAMPLES && \
	(p)->out_w >= 1 && (p)->out_w <= (p)->w && (p)->out_h >= 1 && (p)->out_h <= (p)->h && \
	(!(p)->copies || ((p)->w == (p)->out_w && (p)->h == (p)->out_h)) && (p)->blocks == ((p)->out_w + PLANES_BLOCK - 1) / PLANES_BLOCK && \
	(p)->lines == ((p)->out_h + 1) / 2 && (p)->stride == 16 * MARK_WORDS((p)->out_w) && \
	(p)->quarter == PRODUCT((p)->lines, (p)->stride / 2) && (p)->quarter >= 1 && (p)->quarter <= 1 << 25)
#define PLANES_MARKS(p) PRODUCT(2 * (p)->lines, MARK_WORDS((p)->out_w))
#define PLANES_OF(p) (object(p, sizeof(Planes)) && PLANES_SIZES(p))
#define PLANES_OUT(p) (PLANES_MARKS(p) <= 1 << 23 && object((p)->y, 6 * (p)->quarter) && object((p)->marks, 2 * (PLANES_MARKS(p) + MARKS_BEHIND)))
#define PLANES_ROWS(p) ((p)->row_pairs >= 1 && (p)->row_pairs <= MOST_ROWS / 2 && PRODUCT((p)->lines, (p)->row_pairs) <= 1 << 23 && \
	object((p)->below, sizeof(Below) * (p)->lines) && object((p)->rows, sizeof(RowPair) * PRODUCT((p)->lines, (p)->row_pairs)))
#define ALL_TERMS(blocks, terms) PRODUCT(BLOCK_UNITS * (blocks), terms)
#define PLANES_UNITS(p) ((p)->terms >= 1 && (p)->terms <= MOST_TERMS && ALL_TERMS((p)->blocks, (p)->terms) <= 1 << 25 && \
	object((p)->units, sizeof(Term) * ALL_TERMS((p)->blocks, (p)->terms)) && \
	UNITS_PLACED((p)->units, ALL_TERMS((p)->blocks, (p)->terms), (p)->w))
#define PLANES_SPANS(p) object((p)->spans, sizeof(Window) * (p)->blocks)
/* Four rows, each with a block more */
#define PLANES_SUMS(p) object((p)->sums, 4 * sizeof(*(p)->sums) * ((p)->w + PLANES_BLOCK))
/* The samples of all terms are in a row, or in the block behind it. */
#define UNITS_PLACED(units, all, w) (any_entry >= (all) || (uint32_t) (units)[any_entry].at <= (w))
/* Without a reduction, there are no tables. */
#define PLANES_TABLES(p) \
	needs((p)->copies ? missing((p)->below) && missing((p)->rows) && missing((p)->units) && missing((p)->spans) && missing((p)->sums) : \
		PLANES_ROWS(p) && PLANES_SPANS(p) && PLANES_SUMS(p)) \
	needs((p)->copies || PLANES_UNITS(p))
#define PLANES_GIVES(p) gives((p) == NULL || PLANES_OF(p)) gives((p) == NULL || PLANES_OUT(p)) \
	gives((p) == NULL || ((p)->copies ? missing((p)->below) && missing((p)->rows) && missing((p)->units) && missing((p)->spans) && missing((p)->sums) : \
		PLANES_ROWS(p) && PLANES_SPANS(p) && PLANES_SUMS(p))) \
	gives((p) == NULL || (p)->copies || PLANES_UNITS(p))

/* A picture without a reduction can also use this. grid has the same meaning
 * as for shrink_new(). Returns NULL if the sizes are not possible, or if
 * memory runs out. */
Planes *planes_new(int w, int h, int out_w, int out_h, int grid)
PROMISE(
	needs(1)
	writes(heap)
	PLANES_GIVES(returned)
	gives(returned != NULL || heap_can_fail || !REDUCES(w, h, out_w, out_h))
	gives(returned == NULL || (returned->w == w && returned->h == h && returned->out_w == out_w && returned->out_h == out_h))
);
/* Leave out changes that are too small for this step. */
void planes_slack(Planes *p, int step)
PROMISE(needs(PLANES_OF(p) && step >= 0 && step <= 1000) writes(p->slack, p->partial));
void planes_free(Planes *p)
PROMISE(
	needs(p == NULL || (object(p, sizeof(Planes)) && OWNED(p->y) && OWNED(p->marks) && OWNED(p->below) && OWNED(p->rows) &&
		OWNED(p->units) && OWNED(p->spans) && OWNED(p->sums)))
	writes(heap)
	frees(p != NULL: p, p->y, p->marks, p->below, p->rows, p->units, p->spans, p->sums)
);
/* The colors of the last canvas with indices. Reading them needs less time
 * from a constant place. */
extern uint32_t planes_palette[256];
/* And the pairs of rows of the current line, if there are not more. That is so
 * for most reductions. */
enum { PLANES_FEW = 3 };
extern RowPair planes_pairs[PLANES_FEW];
#define PLANES_VARIABLES whole(planes_palette), whole(planes_pairs)

/* Update the planes for a canvas whose changed pixels have marks in this
 * rectangle, see GifFrame. It has an index for each pixel and a palette of
 * words, or no palette but the words themselves. 16 bytes behind it can be
 * read, or 32 behind words. Returns the rectangle to repaint. A pixel
 * takes color from four groups. Each pair of rows shares brightness marks. */
Rect planes_update(const Planes *p, const uint8_t *canvas, const uint32_t *palette, Rect changed, const uint16_t *marks)
PROMISE(
	needs(PLANES_OF(p))
	needs(PLANES_OUT(p))
	PLANES_TABLES(p)
	needs(PRODUCT(p->h, p->w) >= p->w && PRODUCT(p->h, p->w) <= 1 << 26)
	needs(palette == NULL ? object(canvas, 4 * PRODUCT(p->h, p->w) + 32) : object(palette, 1024) && object(canvas, PRODUCT(p->h, p->w) + 16))
	needs(IN_CANVAS(changed, p->w, p->h) && PRODUCT(p->h, MARK_WORDS(p->w)) <= 1 << 23 && object(marks, 2 * PRODUCT(p->h, MARK_WORDS(p->w))))
	writes(whole(p->y), whole(p->marks), PLANES_VARIABLES; IF_ANY(p->sums))
	gives(IN_CANVAS(returned, p->out_w, p->out_h))
);
/* After an update of everything: where the screen still shows other colors than those that are wanted, because nobody sees the difference, the
 * planes have what it shows. So later changes are compared with that. Both are opaque BGRA pixels of the new size. */
void planes_show(Planes *p, const uint32_t *shown, const uint32_t *wanted)
PROMISE(
	needs(PLANES_OF(p))
	needs(PLANES_OUT(p))
	needs(PRODUCT(p->out_h, p->out_w) <= 1 << 26 && object(shown, 4 * PRODUCT(p->out_h, p->out_w)) && object(wanted, 4 * PRODUCT(p->out_h, p->out_w)))
	writes(whole(p->y))
);
static inline Vp8Planes
planes_view(const Planes *p)
{
	const uint8_t *const u = p->y + 4 * p->quarter;
	return (Vp8Planes) { p->y, u, u + p->quarter, p->stride };
}

/* The marks of the last update, in the rows of its rectangle */
static inline const uint16_t *
planes_marks(const Planes *p)
{
	return p->marks;
}

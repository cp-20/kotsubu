/* What the frames of an animation count together. docs/api.md has the rule, and
 * native/proofs/Spec/Limits.lean its exact form. The headers of all frames are enough for it. */
#pragma once
#include "contracts.h"
#include "geometry.h"
#include "lines.h"
#include "marks.h"
#include "rect.h"

typedef struct {
	int w, h, out_w, out_h;      /* the canvas, and the result before it's turned */
	int pixels, results;         /* the sums so far, but no more than one above each limit */
	int gone;                    /* Is the last frame taken away before the next one is drawn? */
	Rect last;
} FrameSum;

/* In promises: a sum with any number of frames */
#define SUM_SIDES(s) ((s)->w >= 1 && (s)->w <= MOST_SAMPLES && (s)->h >= 1 && (s)->h <= MOST_SAMPLES && \
	(s)->out_w >= 1 && (s)->out_w <= MOST_SAMPLES && (s)->out_h >= 1 && (s)->out_h <= MOST_SAMPLES)
#define FRAME_SUM(s) (object(s, sizeof(FrameSum)) && SUM_RIGHT(s))
#define SUM_RIGHT(s) (SUM_SIDES(s) && (s)->pixels >= 0 && (s)->pixels <= MOST_FRAME_PIXELS + 1 && \
	(s)->results >= 0 && (s)->results <= MOST_FRAME_RESULTS + 1 && \
	(!(s)->pixels || (IN_CANVAS((s)->last, (s)->w, (s)->h) && (s)->last.w >= 1 && (s)->last.h >= 1)))

/* In promises: this is the last frame. */
#define FRAME_LAST(s, r, gone_) ((s).last.x == (r).x && (s).last.y == (r).y && (s).last.w == (r).w && (s).last.h == (r).h && (s).gone == (gone_))

/* In promises: two sums of the same frames, and one that has no frame yet */
#define SAME_SUM(a, b) ((a).w == (b).w && (a).h == (b).h && (a).out_w == (b).out_w && (a).out_h == (b).out_h && \
	(a).pixels == (b).pixels && (a).results == (b).results && FRAME_LAST(a, (b).last, (b).gone))
#define NO_FRAMES(s) (!(s)->pixels && !(s)->results)
#define SAME_PLACE(a, b) ((a).x == (b).x && (a).y == (b).y && (a).w == (b).w && (a).h == (b).h)

/* Add a frame. Its place is r, and gone says whether it's taken away before the next one is drawn. lean.mjs translates this
 * function, and native/proofs/Spec/FrameSums.lean proves that the sums are those of the definition. */
static inline void
count_frame(FrameSum *sum, Rect r, int gone)
PROMISE(
	needs(FRAME_SUM(sum) && IN_CANVAS(r, sum->w, sum->h) && r.w >= 1 && r.h >= 1)
	writes(sum->pixels, sum->results, sum->gone, sum->last)
	gives(SUM_RIGHT(sum) && sum->pixels >= 1 && FRAME_LAST(*sum, r, gone))
)
{
	const Rect part = !sum->pixels ? (Rect) { 0, 0, sum->w, sum->h } : sum->gone ? rect_join(sum->last, r) : r;
	/* All new pixels which are at least partly above the old ones */
	const Window x = samples_above(part.x, part.x + part.w, sum->w, sum->out_w);
	const Window y = samples_above(part.y, part.y + part.h, sum->h, sum->out_h);
	sum->pixels = count_pixels(sum->pixels, product(sum->h, sum->w), product(part.h, part.w), MOST_FRAME_PIXELS);
	sum->results = count_pixels(sum->results, product(sum->out_h, sum->out_w), product(y.end - y.start, x.end - x.start), MOST_FRAME_RESULTS);
	sum->last = r;
	sum->gone = gone;
}

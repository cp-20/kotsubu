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

static inline void
count_frame(FrameSum *s, Rect r, int gone)
PROMISE(
	needs(FRAME_SUM(s) && IN_CANVAS(r, s->w, s->h) && r.w >= 1 && r.h >= 1)
	writes(s->pixels, s->results, s->gone, s->last)
	gives(SUM_RIGHT(s) && s->pixels >= 1)
)
{
	const Rect part = !s->pixels ? (Rect) { 0, 0, s->w, s->h } : s->gone ? rect_join(s->last, r) : r;
	/* All new pixels which are at least partly above the old ones */
	const Window x = samples_above(part.x, part.x + part.w, s->w, s->out_w);
	const Window y = samples_above(part.y, part.y + part.h, s->h, s->out_h);
	s->pixels = count_pixels(s->pixels, product(s->h, s->w), product(part.h, part.w), MOST_FRAME_PIXELS);
	s->results = count_pixels(s->results, product(s->out_h, s->out_w), product(y.end - y.start, x.end - x.start), MOST_FRAME_RESULTS);
	s->last = r;
	s->gone = gone;
}

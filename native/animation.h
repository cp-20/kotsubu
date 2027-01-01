/* An animated WebP or PNG file, whose frames are drawn on the same canvas */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "frame-sum.h"
#include "geometry.h"
#include "lines.h"
#include "mark-words.h"
#include "profile.h"
#include "rect.h"
#include "webp-file.h"
#ifdef CBMC
#include "proofs/memory/apng-walk.h"
#endif

enum {
	KEPT = 5,
	/* A millisecond has this many ticks. Even if each time is rounded to a tick, a
	 * million of them add up to an error of no more than 1/32 ms. */
	TICKS = 1 << 24,
	/* The signature and the first chunk of a PNG file */
	APNG_START = 8 + 12 + 13,
};

typedef struct {
	const uint8_t *data;         /* the file, which has to stay where it is */
	size_t size;
	int is_png;
	int w, h, frames;
	unsigned plays;              /* 0 is for ever. */
	int orientation;
	/* The canvas can be only a part of the one in the file, see animation_part(): the sides of that, and where the part begins */
	int file_w, file_h, left, top;
	Profile profile;
	uint32_t *canvas;            /* after the last frame, in BGRA or RGBA */
	/* Marks for the pixels that changed with the last frame, see drawn.h, or NULL. With them, transparent pixels of the canvas are zero, and
	 * `faint` is set if a frame brought any that are neither opaque nor transparent. */
	uint16_t *marks;
	int faint;
	uint32_t *below;             /* what was below a frame of a PNG file that goes away, or NULL */
	int index;                   /* of the next frame */
	/* The private state: is the canvas RGBA, the area of the last frame, and
	 * what happens to it before the next one */
	int rgba, gone;
	Rect last;
	struct {
		WebpFile file;
		int alone;               /* There is nothing around the last frame. */
		int lossy;               /* Its pixels come from squares of 4 x 4 pixels that begin at its corner. */
		uint32_t again;          /* how many groups of codes the other frames may read again */
	} webp;
	struct {
		size_t kept[KEPT];       /* where some other chunks are, in front of all data */
		size_t front;            /* the size of these chunks */
		size_t at;               /* the next chunk */
		int64_t late;            /* the time shown so far is this much too short */
#ifdef CBMC
		/* Only for the proofs: the chunks in front of `at` */
		ApngWalk walk;
#endif
	} png;
} Animation;

/* In promises: an open animation. Its pointers stay the same until it is closed. */
#define ANIMATION(a) (object(a, sizeof(Animation)) && (a)->size <= 1 << 28 && object((a)->data, (a)->size) && \
	ANIMATION_CANVAS(a) && ANIMATION_BELOW(a) && ANIMATION_MARKS(a) && ANIMATION_STATE(a))
/* Vectors also read 16 bytes behind the canvas. */
#define ANIMATION_CANVAS(a) ((a)->w >= 1 && (a)->w <= 8192 && (a)->h >= 1 && (a)->h <= 8192 && PRODUCT((a)->h, (a)->w) <= 1 << 26 && \
	object((a)->canvas, 4 * PRODUCT((a)->h, (a)->w) + 16))
#define ANIMATION_BELOW(a) ((a)->below == NULL || object((a)->below, 4 * PRODUCT((a)->h, (a)->w)))
/* One more word than those of all rows */
#define ANIMATION_MARKS(a) ((a)->marks == NULL || (PRODUCT((a)->h, MARK_WORDS((a)->w)) <= 1 << 23 && object((a)->marks, 2 * PRODUCT((a)->h, MARK_WORDS((a)->w)) + 2)))
/* What drawing changes, behind everything else in writes() */
#define ANIMATION_DRAWN(a) whole((a)->canvas), (a)->faint; IF_ANY((a)->marks)
/* What is true between two frames, and what each of them changes */
#define ANIMATION_STATE(a) (ANIMATION_PLACE(a) && IN_CANVAS((a)->last, (a)->w, (a)->h) && (a)->index >= 0 && (a)->index <= (a)->frames && \
	((a)->is_png ? APNG_STATE(a) : WEBP_STATE(a)))
/* Where the canvas is in that of the file */
#define ANIMATION_PLACE(a) ((a)->file_w <= 8192 && (a)->left >= 0 && (a)->left <= (a)->file_w - (a)->w && (a)->file_h <= 8192 && (a)->top >= 0 && (a)->top <= (a)->file_h - (a)->h)
#define ANIMATION_WHOLE(a) ((a)->file_w == (a)->w && (a)->file_h == (a)->h && (a)->left == 0 && (a)->top == 0)
#define APNG_STATE(a) ((a)->size >= APNG_START && (a)->size <= MOST_FILE && (a)->png.at <= (a)->size && (a)->png.front <= (a)->size && \
	(a)->png.late >= -TICKS / 2 && (a)->png.late < TICKS / 2 && APNG_WALKED(a))
/* `at` is where the walk is. */
#define APNG_WALKED(a) ((a)->png.walk.ended || (a)->png.walk.at == (a)->png.at)
/* Nobody has read a frame yet. A PNG file is damaged if its chunks end in front of all image data. */
#define ANIMATION_NEW(a) ((a)->is_png ? APNG_NEW(a) : WEBP_NEW(a))
#define APNG_NEW(a) ((a)->png.walk.ended || !(a)->png.walk.frames)
#define WEBP_NEW(a) (FIRST_FRAME(&(a)->webp.file) && (a)->frames == (a)->webp.file.frames)
#define WEBP_STATE(a) (CHUNKS(&(a)->webp.file) && (a)->webp.file.end <= (a)->size && (a)->webp.file.w == (a)->file_w && (a)->webp.file.h == (a)->file_h)
#define ANIMATION_CHANGES(a) (a)->index, (a)->gone, (a)->last, (a)->webp, (a)->png.at, (a)->png.walk, (a)->png.late, ANIMATION_DRAWN(a); IF_ANY((a)->below)
/* What opening one gives, and what closing it needs */
#define ANIMATION_OPENED(a, file, length, order) \
	gives(points((a)->data, file) && (a)->size == (length)) \
	gives(returned ? missing((a)->canvas) : ANIMATION_CANVAS(a)) \
	gives(ANIMATION_BELOW(a) && missing((a)->marks)) \
	gives(returned || ((a)->index == 0 && (a)->rgba == (order) && ANIMATION_WHOLE(a))) \
	gives(returned || (ANIMATION_STATE(a) && ANIMATION_NEW(a))) \
	gives(PROFILE((a)->profile))
/* The only other reason for 413 */
#define CANVAS_TOO_LARGE(w, h, most) ((w) > 8192 || (h) > 8192 || (uint32_t) (w) * (uint32_t) (h) > (uint32_t) (most))
#define ANIMATION_BLOCKS(a) (ANY_BLOCK((a)->canvas) && ANY_BLOCK((a)->below) && ANY_BLOCK((a)->marks) && PROFILE((a)->profile))

/* From now on, the canvas of this new animation is only that part of the one in the file. */
static inline void
animation_part(Animation *a, Rect part)
{
	a->left = part.x;
	a->top = part.y;
	a->w = part.w;
	a->h = part.h;
}
/* Where a part of the canvas in the file is on this one: nothing of it, if that's empty */
static inline Rect
on_canvas(const Animation *a, Rect r)
{
	return rect_inside((Rect) { r.x - a->left, r.y - a->top, r.w, r.h }, a->w, a->h);
}

/* These return 0 or a status. Call animation_close() in any case. The profile is a copy
 * that belongs to the animation. */
int webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
PROMISE(
	needs(object(a, sizeof(Animation)) && size <= 1 << 28 && object(data, size))
	writes(*a, heap)
	ANIMATION_OPENED(a, data, size, rgba)
	gives(returned != 413 || heap_can_fail || CANVAS_TOO_LARGE(a->w, a->h, MOST_CANVAS))
);
int apng_open(Animation *a, const uint8_t *data, size_t size, int rgba)
PROMISE(
	needs(object(a, sizeof(Animation)) && size <= 1 << 28 && object(data, size))
	writes(*a, heap)
	ANIMATION_OPENED(a, data, size, rgba)
);
/* Draw the next frame. duration is in ms. */
int webp_next(Animation *a, int *duration)
PROMISE(
	needs(ANIMATION(a) && !a->is_png && object(duration, sizeof(int)))
	/* Without marks, a frame can only be blended with others if it becomes RGBA. */
	needs(a->marks || a->index == 0)
	writes(a->index, a->last, a->gone, a->webp, *duration, heap, ANIMATION_DRAWN(a))
	gives(ANIMATION_STATE(a))
);
int apng_next(Animation *a, int *duration)
PROMISE(
	needs(ANIMATION(a) && a->is_png && object(duration, sizeof(int)))
	writes(a->index, a->last, a->gone, a->png.at, a->png.walk, a->png.late, *duration, heap, ANIMATION_DRAWN(a); IF_ANY(a->below))
	gives(ANIMATION_STATE(a))
);
/* Add all frames to a sum, as far as the file has headers for them. The proofs show that each frame counts once, with the
 * place and the end that the file says. The rest is proven in Lean, see proofs/Spec/WebpCounted.lean and ApngCounted.lean. */
void webp_count(const Animation *a, FrameSum *sum)
PROMISE(
	needs(ANIMATION(a) && !a->is_png && FRAME_SUM(sum) && sum->w == a->file_w && sum->h == a->file_h)
	needs(ANIMATION_NEW(a) && NO_FRAMES(sum))
	writes(sum->pixels, sum->results, sum->gone, sum->last)
	gives(SUM_RIGHT(sum))
);
void apng_count(const Animation *a, FrameSum *sum)
PROMISE(
	needs(ANIMATION(a) && a->is_png && FRAME_SUM(sum) && sum->w == a->file_w && sum->h == a->file_h)
	needs(ANIMATION_NEW(a) && NO_FRAMES(sum))
	writes(sum->pixels, sum->results, sum->gone, sum->last)
	gives(SUM_RIGHT(sum))
);
static inline void
animation_close(Animation *a)
PROMISE(
	needs(object(a, sizeof(Animation)) && ANIMATION_BLOCKS(a))
	writes(*a, heap)
	frees(a->canvas, a->below, a->marks, a->profile.bytes)
)
{
	profile_free(&a->profile);
	free(a->canvas);
	free(a->below);
	free(a->marks);
	*a = (Animation) { 0 };
}

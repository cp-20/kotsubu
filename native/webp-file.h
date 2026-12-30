/* The chunks of WebP files: https://www.rfc-editor.org/rfc/rfc9649#section-2.
 * Each has a name, the size of its data and the data. The flags in the extended
 * header say what else is there. Only the one for animations counts. The others
 * are often wrong, and only repeat which chunks there are. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "rect.h"
#ifdef CBMC
#include "proofs/memory/webp-walk.h"
#include "proofs/memory/webp-accepted.h"
#endif

/* The data of a chunk in the file. `at` is 0 if there is no such chunk. */
typedef struct {
	uint32_t at, size;
} Span;

/* A still picture, or one in a frame of an animation */
typedef struct {
	Span data, alpha;
	int lossless;
	int w, h;
	int translucent;             /* Only a hint if it's lossless */
} WebpPicture;

typedef struct {
	int w, h;                    /* of the canvas */
	int frames;                  /* 0 for a still picture */
	WebpPicture still;
	Span profile, exif;         /* the first ones */
	unsigned plays;              /* 0 is for ever. */
	uint32_t next, end;          /* the chunks from the next frame on */
#ifdef CBMC
	/* Only for the proofs: the chunks in front of `next`, and how many frames there are in all chunks */
	WebpWalk walk;
	uint32_t all;
#endif
} WebpFile;

typedef struct {
	Rect place;
	int duration;                /* in ms */
	int blend, gone;             /* Is it drawn over the canvas? Is it only there until the next one? */
	WebpPicture picture;
#ifdef CBMC
	/* An exhausted walk, a short or invalid header or a rectangle beyond the canvas. */
	int refused;
#endif
} WebpFrame;

/* What a proof has to know about them */
#define INSIDE(p, length) ((p).at <= (length) && (p).size <= (length) - (p).at)
#define PICTURE(p, length) (INSIDE((p).data, length) && INSIDE((p).alpha, length) && (p).data.size >= 5 && \
	(p).w >= 1 && (p).w <= 1 << 14 && (p).h >= 1 && (p).h <= 1 << 14)
#define CHUNKS(f) ((f)->end <= 1 << 28 && (f)->next <= (f)->end && INSIDE((f)->profile, (f)->end) && INSIDE((f)->exif, (f)->end) && \
	(f)->w >= 1 && (f)->w <= 1 << 24 && (f)->h >= 1 && (f)->h <= 1 << 24 && (f)->frames >= 0 && ((f)->frames || PICTURE((f)->still, (f)->end)) && CHUNKS_WALKED(f))
/* `next` is where the walk is. */
#define CHUNKS_WALKED(f) ((f)->walk.end == (f)->end && ((f)->walk.ended || (f)->walk.at == (f)->next))
/* From the frame found by the walk through delivery to the caller. */
#define ANMF_AT(f, d) ((d) + (f)->walk.frame)
#define ANMF_PLAY(f, d, time, gone) ((f)->walk.frame <= (f)->end && (f)->end - (f)->walk.frame >= 24 && \
	(time) == (int) WEBP_THREE(ANMF_AT(f, d), 20) && (gone) == ANMF_AT(f, d)[23] % 2)
#define ANMF_BLEND(f, d) (ANMF_AT(f, d)[23] / 2 % 2 == 0)
/* The next frame is the first one. */
#define FIRST_FRAME(f) (!(f)->walk.ended && !(f)->walk.frames && (f)->all == (uint32_t) (f)->frames)

/* Look for the chunks in a file. This and the next one return 0, or 422 if the
 * file is damaged. */
int webp_file(WebpFile *f, const uint8_t *data, size_t size)
PROMISE(
	needs(size <= 1 << 28 && object(data, size) && object(f, sizeof(*f)))
	writes(*f)
	gives(returned || (CHUNKS(f) && f->end <= size && (f->frames || (f->still.w == f->w && f->still.h == f->h))))
	gives(returned || !f->frames || FIRST_FRAME(f))
);

/* Look for the next frame of an animation. */
int webp_frame(WebpFile *f, const uint8_t *data, WebpFrame *frame)
PROMISE(
	needs(object(f, sizeof(*f)) && CHUNKS(f) && object(data, f->end) && object(frame, sizeof(*frame)))
	writes(f->next, f->walk, *frame)
	gives(f->next <= f->end && CHUNKS_WALKED(f))
	gives(!returned || frame->refused)
	/* It is the next one of the walk. */
	gives(returned || before(f->walk.ended) || (!f->walk.ended && f->walk.frames == before(f->walk.frames) + 1))
	gives(returned || (frame->duration >= 0 && frame->duration <= 0xffffff && frame->gone >= 0 && frame->gone <= 1))
	gives(returned || f->walk.ended || (ANMF_PLAY(f, data, frame->duration, frame->gone) && frame->blend == ANMF_BLEND(f, data)))
	gives(returned || (PICTURE(frame->picture, f->end) && frame->place.x >= 0 && frame->place.y >= 0 && \
		frame->place.w >= 1 && frame->place.w <= f->w - frame->place.x && frame->place.h >= 1 && frame->place.h <= f->h - frame->place.y))
	gives(returned || (frame->picture.w == frame->place.w && frame->picture.h == frame->place.h))
);

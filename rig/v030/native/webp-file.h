/* The chunks of WebP files: https://www.rfc-editor.org/rfc/rfc9649#section-2.
 * Each has a name, the size of its data and the data. The flags in the extended
 * header say what else is there. Only the one for animations counts. The others
 * are often wrong, and only repeat which chunks there are. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "rect.h"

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
	uint32_t background;
	uint32_t next, end;          /* the chunks from the next frame on */
} WebpFile;

typedef struct {
	Rect place;
	int duration;                /* in ms */
	int blend, gone;             /* Is it drawn over the canvas? Is it only there until the next one? */
	WebpPicture picture;
} WebpFrame;

/* What a proof has to know about them */
#define INSIDE(p, length) ((p).at <= (length) && (p).size <= (length) - (p).at)
#define PICTURE(p, length) (INSIDE((p).data, length) && INSIDE((p).alpha, length) && (p).data.size >= 5 && \
	(p).w >= 1 && (p).w <= 1 << 14 && (p).h >= 1 && (p).h <= 1 << 14)
#define CHUNKS(f) ((f)->end <= 1 << 28 && (f)->next <= (f)->end && INSIDE((f)->profile, (f)->end) && INSIDE((f)->exif, (f)->end) && \
	(f)->w >= 1 && (f)->w <= 1 << 24 && (f)->h >= 1 && (f)->h <= 1 << 24 && (f)->frames >= 0 && ((f)->frames || PICTURE((f)->still, (f)->end)))

/* Look for the chunks in a file. This and the next one return 0, or 422 if the
 * file is damaged. */
int webp_file(WebpFile *f, const uint8_t *data, size_t size)
PROMISE(
	needs(size <= 1 << 28 && object(data, size) && object(f, sizeof(*f)))
	writes(*f)
	gives(returned || (CHUNKS(f) && f->end <= size && (f->frames || (f->still.w == f->w && f->still.h == f->h))))
);

/* Look for the next frame of an animation. */
int webp_frame(WebpFile *f, const uint8_t *data, WebpFrame *frame)
PROMISE(
	needs(object(f, sizeof(*f)) && CHUNKS(f) && object(data, f->end) && object(frame, sizeof(*frame)))
	writes(f->next, *frame)
	gives(f->next <= f->end)
	gives(returned || (PICTURE(frame->picture, f->end) && frame->place.x >= 0 && frame->place.y >= 0 && \
		frame->place.w >= 1 && frame->place.w <= f->w - frame->place.x && frame->place.h >= 1 && frame->place.h <= f->h - frame->place.y))
	gives(returned || (frame->picture.w == frame->place.w && frame->picture.h == frame->place.h))
);

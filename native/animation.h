/* An animated WebP or PNG file, whose frames are drawn on the same canvas */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <webp/mux_types.h>
#include "rect.h"
#include "webp-file.h"

enum { KEPT = 5 };

typedef struct {
	const uint8_t *data;         /* the file, which has to stay where it is */
	size_t size;
	int w, h, frames;
	unsigned plays;              /* 0 is for ever. */
	uint32_t background;
	int orientation;
	WebPData profile;
	uint32_t *canvas;            /* after the last frame, in BGRA or RGBA */
	int index;                   /* of the next frame */
	/* The private state: is the canvas RGBA, the area of the last frame, and
	 * what happens to it before the next one */
	int rgba, gone;
	Rect last;
	union {
		struct {
			WebpFile file;
			int alone;           /* There is nothing around the last frame. */
		} webp;
		struct {
			size_t kept[KEPT];   /* where some other chunks are, in front of all data */
			size_t front;        /* the size of these chunks */
			size_t at;           /* the next chunk */
			uint32_t number;     /* of the next frame control or data */
			uint32_t *before;    /* what was below a frame that goes away, or NULL */
			int64_t late;        /* the time shown so far is this much too short */
		} png;
	};
} Animation;

/* These return 0 or a status. Close the animation in any case. The profile
 * is a copy that belongs to it. */
int webp_open(Animation *a, const uint8_t *data, size_t size, int rgba);
int apng_open(Animation *a, const uint8_t *data, size_t size, int rgba);
/* Draw the next frame. duration is in ms. */
int webp_next(Animation *a, int *duration);
int apng_next(Animation *a, int *duration);
void webp_close(Animation *a);
void apng_close(Animation *a);

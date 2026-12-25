/* Draws the frames of animated WebP files on a canvas. */
#include <stdlib.h>
#include <string.h>
#include "animation.h"
#include "codec.h"
#include "over.h"
#include "webp-reader.h"

/* In promises: the canvas, and a rectangle on it */
#define CANVAS(a) ((a)->w >= 1 && (a)->w <= MOST_SAMPLES && (a)->h >= 1 && (a)->h <= MOST_SAMPLES && PRODUCT((a)->h, (a)->w) <= 1 << 26 && \
	object((a)->canvas, sizeof(uint32_t) * PRODUCT((a)->h, (a)->w)))
#define ON_CANVAS(a, r) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && (r).x <= (a)->w - (r).w && (r).y <= (a)->h - (r).h)
#define ANIMATION(a) (object(a, sizeof(Animation)) && (a)->size <= 1 << 28 && object((a)->data, (a)->size) && CANVAS(a) && ON_CANVAS(a, (a)->last) && \
	CHUNKS(&(a)->webp.file) && (a)->webp.file.end <= (a)->size && (a)->webp.file.w == (a)->w && (a)->webp.file.h == (a)->h && \
	(a)->index >= 0 && (a)->index <= (a)->frames)

int
webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
PROMISE(
	needs(object(a, sizeof(*a)) && size <= 1 << 28 && object(data, size))
	writes(*a, heap)
	gives(returned || (a->size == size && CANVAS(a) && ON_CANVAS(a, a->last) && a->index == 0 && a->frames >= 0))
	gives(returned || (points(a->data, data) && CHUNKS(&a->webp.file) && a->webp.file.end <= size && a->webp.file.w == a->w && a->webp.file.h == a->h))
)
{
	*a = (Animation) { .data = data, .size = size, .orientation = 1, .rgba = rgba };
	WebpFile *const f = &a->webp.file;
	if (webp_file(f, data, size) || !f->frames)
		return 422;
	a->w = f->w;
	a->h = f->h;
	a->frames = f->frames;
	a->plays = f->plays;
	a->background = f->background;
	if (!acceptable(a->w, a->h, MOST_CANVAS))
		return 413;
	if (f->exif.at)
		a->orientation = exif_orientation(data + f->exif.at, f->exif.size);
	if (f->profile.at) {
		Image found = { 0 };
		const int status = save_profile(&found, data + f->profile.at, f->profile.size);
		a->profile = found.profile;
		if (status)
			return status;
	}
	a->canvas = calloc(product(a->h, a->w), 4);
	return a->canvas ? 0 : 413;
}

void
webp_close(Animation *a)
PROMISE(
	needs(object(a, sizeof(*a)) && OWNED(a->canvas) && OWNED(a->profile.bytes))
	writes(*a, heap)
	frees(a->canvas, a->profile.bytes)
)
{
	profile_free(&a->profile);
	free(a->canvas);
	*a = (Animation) { 0 };
}

/* Draw a row of a frame. There is nothing to blend with from one column to another,
 * where the last frame disappeared. */
static void
draw_row(uint32_t *out, const uint32_t *in, int w, int blend, int from, int end, int rgba)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(out, sizeof(*out) * w) && object(in, sizeof(*in) * w))
	writes(bytes(out, sizeof(*out) * w))
)
{
	uint32_t all = ~0u;
	for (int x = 0; x < w; x++)
	COUNTS(x, w, all)
		all &= in[x];
	blend = blend && all >> 24 != 255;
	for (int x = 0; x < w; x++)
	COUNTS(x, w, bytes(out, sizeof(*out) * w))
	{
		uint32_t p = in[x];
		if (rgba)
			p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
		out[x] = blend && p >> 24 != 255 && (x < from || x >= end) ? over(p, out[x]) : p;
	}
}

/* Draw rows of a frame whose place on the canvas is r, from its row y on. */
static void
draw_rows(const Animation *a, Rect r, int blend, const uint8_t *rows, int stride, int y, int count)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ON_CANVAS(a, a->last) && ON_CANVAS(a, r) && r.w >= 1)
	needs(count >= 1 && count <= WEBP_MOST_ROWS && y >= 0 && y <= r.h - count && stride >= 4 * r.w && stride <= 1 << 16)
	needs(object(rows, PRODUCT(count, stride)))
	writes(whole(a->canvas))
)
{
	const Rect last = a->last;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(a->canvas))
	{
		const int line = r.y + y + i, clear = a->gone && line >= last.y && line < last.y + last.h;
		const int from = clear ? last.x - r.x : 0, end = clear ? from + last.w : 0;
		uint32_t *const out = a->canvas + line_start(line, a->h, a->w) + r.x;
		draw_row(out, (const uint32_t *) (rows + line_start(i, count, stride)), r.w, blend, from, end, a->rgba);
	}
}

/* Draw a frame. The result is 0, 413 or 422. */
static int
draw_webp(const Animation *a, const WebpFrame *f, int blend)
PROMISE(
	needs(ANIMATION(a) && object(f, sizeof(*f)) && PICTURE(f->picture, a->size))
	needs(ON_CANVAS(a, f->place) && f->picture.w == f->place.w && f->picture.h == f->place.h)
	writes(whole(a->canvas), heap)
)
{
	WebpReader r;
	const int status = webp_start(&r, a->data, a->size, &f->picture);
	if (status)
		return status;
	while (r.open && r.y < r.h)
	LOOP(
		writes(whole(a->canvas), WEBP_CHANGES(&r))
		keeps(!r.open || WEBP_OPEN(&r))
		lessens(r.open ? r.h + 1 - r.y : 0)
	)
	{
		const int y = r.y;
		int count;
		const uint8_t *const rows = webp_rows(&r, &count);
		if (rows)
			draw_rows(a, f->place, blend, rows, r.stride, y, count);
	}
	webp_finish(&r);
	return r.open ? 0 : 422;
}

/* The last frame disappears. */
static void
clear_place(Animation *a)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ON_CANVAS(a, a->last))
	writes(whole(a->canvas))
)
{
	const Rect last = a->last;
	for (int y = 0; y < last.h; y++)
	COUNTS(y, last.h, whole(a->canvas))
		memset(a->canvas + line_start(last.y + y, a->h, a->w) + last.x, 0, 4 * last.w);
}

int
webp_next(Animation *a, int *duration)
PROMISE(
	needs(ANIMATION(a) && object(duration, sizeof(int)))
	writes(a->index, a->last, a->gone, a->webp, *duration, whole(a->canvas), heap)
	gives(a->index >= 0 && a->index <= a->frames && ON_CANVAS(a, a->last) && CHUNKS(&a->webp.file) && a->webp.file.end <= a->size)
	gives(a->webp.file.w == a->w && a->webp.file.h == a->h)
)
{
	WebpFrame f;
	if (a->index >= a->frames || webp_frame(&a->webp.file, a->data, &f))
		return 422;
	*duration = f.duration;
	const Rect r = f.place, last = a->last;
	const int full = r.w == a->w && r.h == a->h;
	if (a->gone)
		clear_place(a);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && ((!f.picture.lossless && !f.picture.translucent) || !f.blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	const int status = draw_webp(a, &f, f.blend && !alone);
	a->index++;
	a->last = r;
	a->gone = f.gone;
	a->webp.alone = alone;
	return status;
}

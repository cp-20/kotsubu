/* Draws the frames of animated WebP files on a canvas. */
#include <stdlib.h>
#include <string.h>
#include "animation.h"
#include "simd.h"
#include "codec.h"
#include "drawn.h"
#include "planned.h"
#include "webp-reader.h"

/* In promises: the canvas, and a rectangle on it */
#define CANVAS(a) ANIMATION_CANVAS(a)
#define ON_CANVAS(a, r) IN_CANVAS(r, (a)->w, (a)->h)

int
webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
{
	*a = (Animation) { .data = data, .size = size, .orientation = 1, .rgba = rgba };
	WebpFile *const f = &a->webp.file;
	if (webp_file(f, data, size) || !f->frames)
		return 422;
	a->w = a->file_w = f->w;
	a->h = a->file_h = f->h;
	a->frames = f->frames;
	a->plays = f->plays;
	if (!acceptable(a->w, a->h, MOST_CANVAS))
		return 413;
	a->webp.again = most_again(product(a->h, a->w), a->frames < MOST_FRAMES ? a->frames : MOST_FRAMES);
	if (f->exif.at)
		a->orientation = exif_orientation(data + f->exif.at, f->exif.size);
	if (f->profile.at) {
		Image found = { 0 };
		const int status = save_profile(&found, data + f->profile.at, f->profile.size);
		a->profile = found.profile;
		if (status)
			return status;
	}
	/* Others read a few pixels behind the last one. */
	a->canvas = calloc(planned_each(product(a->h, a->w) + 4, 4, PLAN_GIF_CANVAS(product(a->h, a->w))));
	return a->canvas ? 0 : 413;
}

/* Draw rows of a frame whose place on the canvas is r, from its row y on. */
static void
draw_rows(Animation *a, Rect r, int blend, const uint8_t *rows, int stride, int y, int count)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ANIMATION_MARKS(a) && ON_CANVAS(a, a->last) && ON_CANVAS(a, r) && r.w >= 1)
	needs(a->marks || !blend)
	needs(count >= 1 && count <= WEBP_MOST_ROWS && y >= 0 && y <= r.h - count && (stride == 0 || stride >= 4 * r.w) && stride <= 1 << 16)
	needs(object(rows, stride ? PRODUCT(count, stride) : 4 * r.w))
	writes(ANIMATION_DRAWN(a))
)
{
	for (int i = 0; i < count; i++)
	COUNTS(i, count, ANIMATION_DRAWN(a))
	{
		stays_there(i);
		const int line = r.y + y + i;
		uint32_t *const out = a->canvas + line_start(line, a->h, a->w) + r.x;
		const uint32_t *const in = (const uint32_t *) (rows + line_start(i, count, stride));
		if (a->marks)
			a->faint |= draw_changes(a->rgba, out, in, r.w, blend, marks_of(a, line), r.x);
		else
			/* The first frame of a file inside of an SVG file. There is nothing below it. */
			memcpy(out, in, 4 * r.w);
	}
}

/* Draw a frame. The result is 0, 413 or 422. */
static int
draw_webp(Animation *a, const WebpFrame *f, int blend)
PROMISE(
	needs(ANIMATION(a) && !a->is_png && object(f, sizeof(*f)) && PICTURE(f->picture, a->size))
	needs(a->marks || !blend)
	needs(ON_CANVAS(a, f->place) && f->picture.w == f->place.w && f->picture.h == f->place.h)
	writes(a->webp.again, heap, ANIMATION_DRAWN(a))
)
{
	const Rect place = on_canvas(a, f->place);
	if (rect_empty(place))
		return 0;
	/* The rows of the frame that are there */
	const int first = place.y + a->top - f->place.y, below = first + place.h;
	WebpReader r;
	const int status = webp_start(&r, a->data, a->size, &f->picture, &a->webp.again);
	if (status)
		return status;
	while (r.open && r.y < below)
	LOOP(
		writes(whole(a->canvas), a->faint, WEBP_CHANGES(&r); IF_ANY(a->marks))
		keeps(!r.open || WEBP_OPEN(&r))
		lessens(r.open ? r.h + 1 - r.y : 0)
	)
	{
		const int y = r.y;
		int count;
		const uint8_t *const rows = webp_rows(&r, &count);
		/* Those that are on the canvas, which can be only a part of the one in the file */
		const int above = larger(0, place.y - f->place.y + a->top - y), end = y + count < below ? y + count : below;
		if (rows && y + above < end)
			draw_rows(a, place, blend, rows + (size_t) above * r.step + 4 * (place.x + a->left - f->place.x), r.step, y + above - first, end - y - above);
	}
	webp_finish(&r);
	return r.open ? 0 : 422;
}

/* The last frame disappears. */
static void
clear_place(Animation *a)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ANIMATION_MARKS(a) && a->marks && ON_CANVAS(a, a->last))
	writes(ANIMATION_DRAWN(a))
)
{
	const Rect last = a->last;
	for (int y = 0; y < last.h; y++)
	COUNTS(y, last.h, ANIMATION_DRAWN(a))
		clear_pixels(a, last.y + y, last.x, last.w);
}

int
webp_next(Animation *a, int *duration)
{
	WebpFrame f;
	if (a->index >= a->frames || webp_frame(&a->webp.file, a->data, &f))
		return 422;
	*duration = f.duration;
	const Rect r = on_canvas(a, f.place), last = a->last;
	const int full = r.w == a->w && r.h == a->h;
	if (a->marks)
		clear_marks(a, a->gone ? rect_join(last, r) : r);
	if (a->gone && a->marks)
		clear_place(a);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && ((!f.picture.lossless && !f.picture.translucent) || !f.blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	const int status = draw_webp(a, &f, f.blend && !alone);
	a->index++;
	a->last = r;
	a->gone = f.gone;
	a->webp.alone = alone;
	a->webp.lossy = !f.picture.lossless && !(r.x + a->left - f.place.x & 3) && !(r.y + a->top - f.place.y & 3);
	return status;
}

#ifdef CBMC
/* count_frame() for the frame that comes next in this file */
static void
count_webp(FrameSum *s, Rect r, int gone, const FrameSum *counted, int images, const WebpFile *f, const WebpFrame *frame)
{
	__CPROVER_assert(f->walk.frames == (uint32_t) images + 1, "each frame counts once");
	__CPROVER_assert(SAME_SUM(*s, *counted), "nobody else has changed the sum");
	__CPROVER_assert(SAME_PLACE(r, frame->place) && gone == frame->gone, "it counts with its own place and end");
	count_frame(s, r, gone);
}
#define count_frame(s, r, gone) (count_webp(s, r, gone, &counted, images, &file, &f), counted = *(s), images++)
#endif

void
webp_count(const Animation *a, FrameSum *sum)
{
	WebpFile file = a->webp.file;
	WebpFrame f;
	/* The sum after the frames so far, and how many they are */
	only_proof(FrameSum counted = *sum;)
	only_proof(int images = 0;)
	for (int i = 0; i < a->frames && i < MOST_FRAMES; i++)
	LOOP(
		writes(i, f, file.next, file.walk, sum->pixels, sum->results, sum->gone, sum->last, counted, images)
		keeps(i >= 0 && i <= MOST_FRAMES && i <= a->frames && SUM_RIGHT(sum) && file.next <= file.end)
		keeps(CHUNKS_WALKED(&file) && !file.walk.ended && file.walk.frames == (uint32_t) i && images == i && SAME_SUM(*sum, counted))
		lessens(MOST_FRAMES - i)
	)
	{
		if (webp_frame(&file, a->data, &f))
			return;
		count_frame(sum, f.place, f.gone);
	}
	only_proof(__CPROVER_assert((uint32_t) images == file.all || images == MOST_FRAMES, "all frames count");)
}

/* Draws the frames of animated WebP files on a canvas. */
#include <stdlib.h>
#include <string.h>
#include "animation.h"
#include "simd.h"
#include "codec.h"
#include "drawn.h"
#include "over.h"
#include "planned.h"
#include "webp-reader.h"
#ifdef CBMC
#include "proofs/memory/webp-alone.h"
#endif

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
	a->w = f->w;
	a->h = f->h;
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

#ifdef CBMC
#define memcpy(dst, src, n_) ({ \
	__CPROVER_assert(!rgba && !blend && (dst) == out && (src) == in && (n_) == 4 * w, "copy a complete WebP row"); \
	memcpy(dst, src, n_); \
})
#define over(top_, base_) (__CPROVER_assert((top_) == converted && (base_) == earlier, \
	"mix the WebP sample over its own earlier color"), ++mixed, result = over(top_, base_))
#endif

/* Draw a row of a frame without marks. Only frames that become RGBA are blended here. There is
 * nothing to blend with from one column to another, where the last frame disappeared. */
static void
draw_row(uint32_t *out, const uint32_t *in, int w, int blend, int from, int end, int rgba)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(out, sizeof(*out) * w) && object(in, sizeof(*in) * w) && (rgba || !blend))
	writes(bytes(out, sizeof(*out) * w))
)
{
	/* The first frame of a file inside of an SVG file. There is nothing below it. */
	if (!rgba) {
		memcpy(out, in, 4 * w);
		return;
	}
	only_proof(int written = 0;)
	for (int x = 0; x < w; x++)
	LOOP(writes(x, written, bytes(out, sizeof(*out) * w)) keeps(x >= 0 && x <= w && written == x) lessens(w - x))
	{
		const uint32_t p = (in[x] & 0xff00ff00) | (in[x] >> 16 & 255) | (in[x] & 255) << 16;
		only_proof(
			const uint32_t original = in[written], earlier = out[written];
			const uint32_t converted = (original & 0xff00ff00) + (original % 256) * 65536 + (original / 65536) % 256;
			__CPROVER_assert(p == converted, "the WebP row exchanges red and blue once");
			uint32_t result = 0;
			int mixed = 0;
		)
		out[x] = blend && p >> 24 != 255 && (x < from || x >= end) ? over(p, out[x]) : p;
		only_proof(
			__CPROVER_assert(mixed == (blend && converted < 0xff000000 && !(from <= written && written < end)) &&
				out[written] == (mixed ? result : converted), "use the WebP mixture outside a cleared interval");
			written++;
		)
	}
	only_proof(__CPROVER_assert(written == w, "every WebP sample of the row was used");)
}
#ifdef CBMC
#undef over
#undef memcpy
#endif

#ifdef CBMC
/* A strip has exactly count rows, including when one decoded row is
 * reused with stride zero. Each marked or plain call takes one of them. */
#define WEBP_TARGET(dst, src, width_, mix_) ((dst) == a->canvas + PRODUCT(r.y + y + visited, a->w) + r.x && \
	(src) == (const uint32_t *) (rows + PRODUCT(visited, stride)) && (width_) == r.w && (mix_) == blend)
#define draw_marked(dst, src, width_, mix_, marks_, column_) ({ \
	uint16_t *const words_ = (marks_); \
	__CPROVER_assert(WEBP_TARGET(dst, src, width_, mix_) && (column_) == r.x && \
		words_ == a->marks + PRODUCT(r.y + y + visited, MARK_WORDS(a->w)), "the marked WebP row keeps its place and blend"); \
	visited++; \
	draw_marked(dst, src, width_, mix_, words_, column_); \
})
#define draw_row(dst, src, width_, mix_, from_, end_, rgba_) ({ \
	const int cleared_ = a->gone && r.y + y + visited >= a->last.y && r.y + y + visited < a->last.y + a->last.h; \
	__CPROVER_assert(WEBP_TARGET(dst, src, width_, mix_) && (rgba_) == a->rgba, "the unmarked WebP row keeps its place and channel order"); \
	__CPROVER_assert((from_) == (cleared_ ? a->last.x - r.x : 0) && (end_) == (cleared_ ? a->last.x + a->last.w - r.x : 0), \
		"only the cleared interval of the last frame is skipped"); \
	visited++; \
	draw_row(dst, src, width_, mix_, from_, end_, rgba_); \
})
#endif

/* Draw rows of a frame whose place on the canvas is r, from its row y on. */
static void
draw_rows(Animation *a, Rect r, int blend, const uint8_t *rows, int stride, int y, int count)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ANIMATION_MARKS(a) && ON_CANVAS(a, a->last) && ON_CANVAS(a, r) && r.w >= 1)
	needs(a->marks || a->rgba || !blend)
	needs(count >= 1 && count <= WEBP_MOST_ROWS && y >= 0 && y <= r.h - count && (stride == 0 || stride >= 4 * r.w) && stride <= 1 << 16)
	needs(object(rows, stride ? PRODUCT(count, stride) : 4 * r.w))
	writes(ANIMATION_DRAWN(a))
)
{
	const Rect last = a->last;
	only_proof(int visited = 0;)
	for (int i = 0; i < count; i++)
	LOOP(writes(i, visited, ANIMATION_DRAWN(a)) keeps(i >= 0 && i <= count && visited == i) lessens(count - i))
	{
		stays_there(i);
		const int line = r.y + y + i, clear = a->gone && line >= last.y && line < last.y + last.h;
		const int from = clear ? last.x - r.x : 0, end = clear ? from + last.w : 0;
		uint32_t *const out = a->canvas + line_start(line, a->h, a->w) + r.x;
		const uint32_t *const in = (const uint32_t *) (rows + line_start(i, count, stride));
		if (a->marks)
			a->faint |= draw_marked(out, in, r.w, blend, marks_of(a, line), r.x);
		else
			draw_row(out, in, r.w, blend, from, end, a->rgba);
	}
	only_proof(__CPROVER_assert(visited == count, "every row of this WebP strip was painted");)
}

#ifdef CBMC
#undef draw_marked
#undef draw_row
#define draw_rows(a_, rect_, mix_, rows_, step_, start_, count_) ({ \
	__CPROVER_assert((a_) == a && SAME_PLACE(rect_, f->place) && (mix_) == requested && (rows_) == rows && \
		(step_) == r.step && (start_) == delivered && (count_) == count, "the returned WebP strip goes to the next rows"); \
	delivered += count; \
	draw_rows(a_, rect_, mix_, rows_, step_, start_, count_); \
})
#endif

/* Draw a frame. The result is 0, 413 or 422. */
static int
draw_webp(Animation *a, const WebpFrame *f, int blend only_proof(, int requested))
PROMISE(
	needs(ANIMATION(a) && !a->is_png && object(f, sizeof(*f)) && PICTURE(f->picture, a->size))
	needs(a->marks || a->rgba || !blend)
	needs(blend == requested)
	needs(ON_CANVAS(a, f->place) && f->picture.w == f->place.w && f->picture.h == f->place.h)
	writes(a->webp.again, heap, ANIMATION_DRAWN(a))
)
{
	WebpReader r;
	const int status = webp_start(&r, a->data, a->size, &f->picture, &a->webp.again);
	if (status)
		return status;
	only_proof(int delivered = 0;)
	while (r.open && r.y < r.h)
	LOOP(
		writes(delivered, whole(a->canvas), a->faint, WEBP_CHANGES(&r); IF_ANY(a->marks))
		keeps(!r.open || (WEBP_OPEN(&r) && delivered == r.y))
		lessens(r.open ? r.h + 1 - r.y : 0)
	)
	{
		const int y = r.y;
		int count;
		const uint8_t *const rows = webp_rows(&r, &count);
		if (rows)
			draw_rows(a, f->place, blend, rows, r.step, y, count);
	}
	only_proof(__CPROVER_assert(!r.open || delivered == f->place.h, "a complete WebP frame has all its rows");)
	webp_finish(&r);
	return r.open ? 0 : 422;
}

#ifdef CBMC
#undef draw_rows
#define clear_pixels(a_, y_, x_, w_) ({ \
	__CPROVER_assert((a_) == a && (y_) == a->last.y + done && (x_) == a->last.x && (w_) == a->last.w, \
		"the complete earlier WebP rectangle is cleared one row at a time"); \
	done++; \
	clear_pixels(a_, y_, x_, w_); \
})
#endif

/* The last frame disappears. */
static void
clear_place(Animation *a)
PROMISE(
	needs(object(a, sizeof(*a)) && CANVAS(a) && ANIMATION_MARKS(a) && ON_CANVAS(a, a->last))
	writes(ANIMATION_DRAWN(a))
)
{
	const Rect last = a->last;
	only_proof(int done = 0;)
	for (int y = 0; y < last.h; y++)
	LOOP(writes(y, done, ANIMATION_DRAWN(a)) keeps(y >= 0 && y <= last.h && done == y) lessens(last.h - y))
		clear_pixels(a, last.y + y, last.x, last.w);
	only_proof(__CPROVER_assert(done == a->last.h, "all earlier WebP rows were cleared");)
}
#ifdef CBMC
#undef clear_pixels
#endif

#ifdef CBMC
#define clear_place(a) (clear_place(a), cleared = 1)
#endif

int
webp_next(Animation *a, int *duration)
{
	WebpFrame f;
	if (a->index >= a->frames || webp_frame(&a->webp.file, a->data, &f))
		return 422;
	*duration = f.duration;
	/* Follow the decision independently, starting with the rectangle and
	 * flags that webp_frame() returned, before anything can be cleared. */
	only_proof(int cleared = 0;)
	only_proof(const int only = WEBP_ONLY(a->index, a->gone, a->webp.alone,
		a->last.w == a->w && a->last.h == a->h, f.place.w == a->w && f.place.h == a->h,
		f.blend, !(f.picture.lossless || f.picture.translucent));)
	const Rect r = f.place, last = a->last;
	const int full = r.w == a->w && r.h == a->h;
	if (a->marks)
		clear_marks(a, a->gone ? rect_join(last, r) : r);
	if (a->gone)
		clear_place(a);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && ((!f.picture.lossless && !f.picture.translucent) || !f.blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	only_proof(__CPROVER_assert(cleared == !!a->gone, "clear the preceding rectangle exactly on disposal");)
	const int status = draw_webp(a, &f, f.blend && !alone only_proof(, WEBP_MIX(f.blend, only)));
	a->index++;
	a->last = r;
	a->gone = f.gone;
	a->webp.alone = alone;
	a->webp.lossy = !f.picture.lossless;
	only_proof(__CPROVER_assert(a->webp.alone == only && SAME_PLACE(a->last, f.place), "the next decision remembers the frame just drawn");)
	return status;
}

#ifdef CBMC
#undef clear_place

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

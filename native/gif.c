/* Decode one composited GIF canvas at a time. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "gif-planes.h"
#include "shrink.h"
/* For the promises in codec.h */
#ifdef CBMC
static _Bool progress_ready;
#endif
#define PALETTE_VARIABLES , PLANES_VARIABLES, whole(shrink_palette) SCAN_VARIABLES, refusals, progress_ready
#define GIF_REFUSES(img, status) REFUSES(status)
#include "bytes.h"
#include "contracts.h"

/* What the proofs compare a scan with. The compiler sees nothing of it. */
#ifdef CBMC
#include "proofs/memory/gif.h"
#include "frame-sum.h"
/* The images in the sum of a scan, and what it was after the last one: see count_image() */
static struct {
	FrameSum sum;
	uint32_t images;
} counted;
#define SCAN_VARIABLES , whole(&walk), whole(&counted)
/* Bits for who has refused a file with 413: the scan, or something in another file. scan_gif() promises why the scan
 * does. The movie has no such promise yet. */
enum { SCAN_REFUSES = 1, MOVIE_REFUSES = 2 };
static int refusals;
/* In promises: a status is only 413 if a request for memory has failed, or if somebody has refused the file during
 * this call. */
#define REFUSES(status) ((status) != 413 ? refusals == before(refusals) : heap_can_fail || refusals != 0)
#define refused(who, when) ((void) (refusals |= (when) ? (who) : 0))
#else
#define refused(who, when) ((void) 0)
#define walk_file(data, size) ((void) 0)
#define walk_scan(data, size) ((void) 0)
#define walk_scan_block(data, size) ((void) 0)
#define count_begins(img, s) ((void) 0)
#define count_image(sum, place, gone, data, size) count_frame(sum, place, gone)
#define walk_end_image(data, size) ((void) 0)
#define walk_end_extension(label, data, size) ((void) 0)
#define walk_part(data, size) ((void) 0)
#endif

#include "codec.h"
#include <emscripten/emscripten.h>
#include "frame-sum.h"
#include "gif-reader.h"
#include "planned.h"
#include "webp.h"

/* The reader never sees an incomplete frame. */
typedef struct {
	size_t pos, start;         /* of the current block */
	unsigned count;            /* complete frames */
	unsigned plays;
	int restores;              /* Does the canvas from before a frame come back? */
	int block, trailer;
	int gone;                  /* what happens to the next frame: GIF_STAYS, GIF_CLEARS or GIF_RESTORES */
	Rect cleared;              /* what the last frame leaves transparent, or nothing */
	int stays;                 /* Has a frame stayed? Before that, there is nothing to restore. */
	int uncovers;              /* Does the current frame leave some of it transparent, */
	int transparent;           /* or a complete one? Then planes would only be a first try, see gif_uncovers(). */
	unsigned own;              /* the first frame behind another one that has a palette, or 0 */
	FrameSum sum;
} GifScan;

/* In promises: the file of a picture, and where a scan can be in it. That can be
 * behind its end, if the file is damaged. */
#define GIF_FILE(img) ((img)->len <= GIF_LARGEST && object((img)->src, (img)->len))
#define SCAN(s) ((s)->pos <= GIF_LARGEST + 2048 && (s)->count <= MOST_FRAMES && (!(s)->block || (s)->start < (s)->pos) && \
	((s)->block != 0x2c || (s)->count < MOST_FRAMES) && (!(s)->pos || SUM_RIGHT(&(s)->sum)) && IN_CANVAS((s)->cleared, MOST_SAMPLES, MOST_SAMPLES))
/* The scan is where the walk through the file is, and knows the same, unless the file is damaged. */
#define SCAN_LOST (walk.status == WALK_DAMAGED)
#define SCAN_KNOWS(s) (SCAN_LOST || (walk.scans && walk.images == (s)->count && walk.plays == (s)->plays))
#define SCAN_STANDS(s) (SCAN_KNOWS(s) && (SCAN_LOST || (walk.at == (s)->pos && \
	((s)->block ? walk.status == ((s)->block == 0x2c ? WALK_IMAGE : WALK_EXTENSION) && walk.from == (s)->start : walk.status == WALK_BLOCK))))
#define SCAN_ENDED(s) (SCAN_KNOWS(s) && (SCAN_LOST || walk.status == WALK_ENDED))
/* It only stops where a valid file never ends, */
#define SCAN_SHORT(img, s) ((s)->pos >= (img)->len || (!(s)->block && ((img)->src[(s)->pos] == 0x21 ? (s)->pos + 1 == (img)->len : \
	(img)->src[(s)->pos] == 0x2c && (img)->len - (s)->pos < 10)))
/* and only refuses a file that is damaged or has no image. The last case is an image that sticks out of the screen. */
#define SCAN_FAILS(img, s) (SCAN_LOST || ((s)->trailer ? walk.images == 0 : walk.status == WALK_BLOCK && WALK_AT((img)->src, (img)->len, walk.at) == 0x2c && \
	(WALK_TWO((img)->src, (img)->len, walk.at + 1) + WALK_TWO((img)->src, (img)->len, walk.at + 5) > (uint32_t) (img)->source_w || \
	WALK_TWO((img)->src, (img)->len, walk.at + 3) + WALK_TWO((img)->src, (img)->len, walk.at + 7) > (uint32_t) (img)->source_h)))
/* The reasons for 413 besides the size: so many frames, or all of them together. The last one is the image behind the
 * complete frames. The sums have it already. docs/api.md has the same numbers. */
#define FRAMES_TOO_MANY(s) ((s)->count >= MOST_FRAMES || (s)->sum.pixels > MOST_FRAME_PIXELS || (s)->sum.results > MOST_FRAME_RESULTS)
/* The sum has exactly the images that the walk has seen, each one with the place and the end that the file says. Lean proves
 * the rest: Counted in proofs/Spec/GifCounted.lean. */
#define SCAN_COUNTED(s, more) (SCAN_LOST || (SAME_SUM((s)->sum, counted.sum) && counted.images == walk.images + (more)))
/* The scan and the walk also know the same about what happens to the next frame. In front of the data of an extension,
 * the scan hasn't read yet what this one says about it. */
#define SCAN_GONE(img, s) (SCAN_LOST || (!(s)->block || (s)->block == 0x2c ? !(s)->gone == (walk.control.after == AFTER_KEEP) : (s)->pos == (s)->start + 2 && \
	SCAN_ENDS((img)->src, (img)->len, (s)->start + 1, (s)->gone)))
#define SCAN_ENDS(f, size, i, gone_) ((walk.control.after == AFTER_KEEP) == (WALK_AT(f, size, i) == 0xf9 ? \
	GIF_METHOD(WALK_AT(f, size, (i) + 2)) == GIF_STAYS : WALK_AT(f, size, i) < 0x80 || !(gone_)) && \
	(WALK_AT(f, size, i) != 0xf9 || WALK_AT(f, size, (i) + 1) != 0))
#define SCAN_COUNTS(img, s) (SCAN_COUNTED(s, (s)->block == 0x2c) && SCAN_GONE(img, s))
/* Between two blocks, or parts of one */
#define SCANNED(s) ((s)->pos == 0 ? !(s)->block && !(s)->count && !(s)->trailer : (s)->trailer ? SCAN_ENDED(s) : SCAN_STANDS(s))

/* No side of the result is longer than that of the canvas, so all of the reductions are possible. */
#define SOURCE(img) ((img)->source_w >= 1 && (img)->source_w <= MOST_SAMPLES && (img)->source_h >= 1 && (img)->source_h <= MOST_SAMPLES && SIDES(img) && \
	CANVAS_REDUCES((img)->source_w, (img)->source_h, (img)->width, (img)->height))
/* After its start, a scan counts for the canvas of this picture. */
#define SCAN_OF(img, s) (SOURCE(img) && (s)->sum.w == (img)->source_w && (s)->sum.h == (img)->source_h)

#ifdef CBMC
/* The images in the sum, and what it was after the last one. Nobody else changes these variables. */
static void
count_begins(const Image *img, const FrameSum *s)
{
	__CPROVER_assert(s->w == img->source_w && s->h == img->source_h && s->out_w == img->width && s->out_h == img->height, "these are the canvas and the result");
	__CPROVER_assert(!s->pixels && !s->results, "there is no image yet");
	counted.sum = *s;
	counted.images = 0;
}

/* count_frame() for the image that comes next in this file */
static void
count_image(FrameSum *s, Rect r, int gone, const uint8_t *data, size_t size)
{
	const uint32_t images = counted.images;
	__CPROVER_assert(SCAN_LOST || (walk.status == WALK_BLOCK && WALK_AT(data, size, walk.at) == 0x2c && images == walk.images), "each image counts once");
	__CPROVER_assert(SCAN_LOST || SAME_SUM(*s, counted.sum), "nobody else has changed the sum");
	__CPROVER_assert(SCAN_LOST || gif_says_counts(data, size, r.x, r.y, r.w, r.h, gone), "the file says this about it");
	count_frame(s, r, gone);
	counted.sum = *s;
	counted.images = images + 1;
}
#endif

/* A complete extension can say how often the animation plays. */
static void
scan_plays(const uint8_t *data, size_t size, GifScan *s)
PROMISE(
	needs(size <= GIF_LARGEST && object(data, size) && object(s, sizeof(GifScan)) && s->start < size)
	needs(WALK_FILE(data, size))
	needs(SCAN_LOST || (walk.plays == s->plays && walk.from == s->start && walk.status == WALK_EXTENSION && walk.at < size && !data[walk.at]))
	writes(s->plays, walk.plays, walk.status, walk.at, walk.images)
	gives(SCAN_LOST || (walk.plays == s->plays && walk.status == WALK_BLOCK && walk.at == before(walk.at) + 1 && walk.images == before(walk.images)))
	gives(before(walk.status) != WALK_DAMAGED || SCAN_LOST)
)
{
	const uint8_t *const label = data + s->start + 1;
	const size_t rest = size - s->start - 1;
	const int plays = gif_plays(label, rest);
	if (plays >= 0)
		s->plays = plays;
	walk_end_extension(label, data, size);
}

/* The reader does the same with its canvas, in draw_next_frame(). An image without pixels only takes its time, so it stays. */
static void
follow_canvas(GifScan *s, Rect r)
PROMISE(
	needs(object(s, sizeof(GifScan)) && IN_CANVAS(r, MOST_SAMPLES, MOST_SAMPLES) && IN_CANVAS(s->cleared, MOST_SAMPLES, MOST_SAMPLES))
	writes(s->cleared, s->stays, s->uncovers)
	gives(IN_CANVAS(s->cleared, MOST_SAMPLES, MOST_SAMPLES))
)
{
	const Rect none = { 0 }, frame = rect_empty(r) ? none : r;
	const int method = rect_empty(r) ? GIF_STAYS : s->gone;
	s->uncovers = gif_uncovers(frame, method == GIF_RESTORES, s->cleared);
	s->cleared = method == GIF_CLEARS || (method == GIF_RESTORES && !s->stays) ? frame : none;
	s->stays |= method == GIF_STAYS;
}

/* Go on behind the data of the current block. Returns 0 if it isn't complete. */
static int
scan_data(const Image *img, GifScan *s)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(s, sizeof(GifScan)) && SCAN(s))
	needs(s->block && s->pos < img->len && SCAN_STANDS(s) && SCAN_COUNTS(img, s) && WALK_FILE(img->src, img->len))
	writes(*s SCAN_VARIABLES)
	gives(WALK_FILE(img->src, img->len))
	gives(SCAN(s) && s->pos > before(s->pos) && s->trailer == before(s->trailer) && SCAN_STANDS(s))
	gives(s->sum.w == before(s->sum.w) && s->sum.h == before(s->sum.h))
	gives(returned ? !s->block && SCAN_COUNTS(img, s) : s->pos >= img->len)
)
{
	const uint8_t *const p = img->src;
	const size_t n = img->len;
	size_t i = s->pos;
	while (i < n && p[i])
	LOOP(
		writes(i, walk.status, walk.at, walk.images)
		keeps((i == entered(i) || i > entered(i) + 1) && i <= n + 255 && walk.status == entered(walk.status))
		keeps(SCAN_LOST || (walk.at == i && walk.images == entered(walk.images) && walk.plays == entered(walk.plays)))
		lessens(n + 256 - i)
	)
	{
		walk_part(p, n);
		i += p[i] + 1;
	}
	s->pos = i;
	if (i >= n)
		return 0;
	if (s->block == 0x2c) {
		s->count++;
		s->transparent |= s->uncovers;
		walk_end_image(p, n);
	}
	else {
		scan_plays(p, n, s);
		const int disposal = gif_disposal(p + s->start + 1, i - s->start - 1);
		s->restores |= disposal == GIF_RESTORES;
		if (disposal != GIF_SAYS_NOTHING)
			s->gone = disposal;
	}
	s->pos++;
	s->block = 0;
	return 1;
}

/* Read what precedes the data of the next block. Returns an HTTP status, 0, or
 * -1 if there is more behind it. */
static int
scan_header(const Image *img, GifScan *s)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(s, sizeof(GifScan)) && SCAN(s))
	needs(!s->block && !s->trailer && s->pos >= 1 && s->pos < img->len && SCAN_OF(img, s) && SCAN_STANDS(s) && SCAN_COUNTS(img, s) && WALK_FILE(img->src, img->len))
	writes(*s SCAN_VARIABLES)
	gives(WALK_FILE(img->src, img->len))
	gives(SCAN(s) && SCAN_OF(img, s) && returned >= -1 && s->count == before(s->count) && s->pos >= before(s->pos))
	gives(s->trailer ? returned != -1 && SCAN_ENDED(s) : SCAN_STANDS(s))
	gives(returned != -1 || (s->block && s->pos > before(s->pos)))
	gives(returned == -1 ? SCAN_COUNTS(img, s) : SCAN_COUNTED(s, returned == 413))
	gives(returned != 0 || s->trailer || SCAN_SHORT(img, s))
	gives(returned <= 0 || (returned == 413 ? !s->trailer && FRAMES_TOO_MANY(s) : SCAN_FAILS(img, s)))
)
{
	const uint8_t *const p = img->src;
	const size_t n = img->len;
	size_t i = s->pos;
	switch (p[i++]) {
	case 0x21: /* extension */
		if (i == n)
			return 0;
		i++;
		break;
	case 0x2c: { /* image descriptor */
		if (n - i < 9)
			return 0;
		const Rect r = { little16(p + i), little16(p + i + 2), little16(p + i + 4), little16(p + i + 6) };
		if (r.x + r.w > s->sum.w || r.y + r.h > s->sum.h)
			return 422;
		if (p[i + 8] & 128 && s->count && !s->own)
			s->own = s->count;
		/* An image without pixels only takes its time. It counts like one pixel. */
		if (rect_empty(r))
			count_image(&s->sum, ((Rect) { 0, 0, 1, 1 }), 0, p, n);
		else
			count_image(&s->sum, r, s->gone != GIF_STAYS, p, n);
		follow_canvas(s, r);
		s->gone = 0;
		if (!acceptable_frames(s->count + 1, s->sum.pixels, s->sum.results))
			return 413;
		if (p[i + 8] & 128)
			i += 6u << (p[i + 8] & 7);
		i += 10; /* descriptor and LZW code size */
		break;
	}
	default:
		/* The trailer is 0x3b. Browsers also stop at any other byte,
		 * and show the frames in front of it. A file without a frame
		 * can be valid, but there is nothing to show. */
		s->trailer = 1;
		walk_scan_block(p, n);
		return s->count ? 0 : p[i - 1] == 0x3b ? 415 : 422;
	}
	walk_scan_block(p, n);
	s->block = p[s->pos];
	s->start = s->pos;
	s->pos = i;
	return -1;
}

static int
scan_gif(Image *img, GifScan *s)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(s, sizeof(GifScan)) && SCAN(s))
	needs(SCANNED(s) && s->pos == 0 && !s->gone && UPRIGHT(img))
	writes(*s, img->source_w, img->source_h, img->width, img->height, img->resized SCAN_VARIABLES ALSO(progress_ready))
	gives(SCAN(s) && (returned || (SCAN_OF(img, s) && s->pos != 0)))
	gives(SCANNED(s) && (s->pos == 0 || SCAN_OF(img, s)) && WALK_FILE(img->src, img->len))
	gives(returned || (img->source_w == (int) WALK_TWO(img->src, img->len, 6) && img->source_h == (int) WALK_TWO(img->src, img->len, 8)))
	gives(returned || s->trailer || SCAN_SHORT(img, s))
	gives(returned != 413 || (s->pos == 0 ? SIZE_TOO_LARGE(img, (int) WALK_TWO(img->src, img->len, 6), (int) WALK_TWO(img->src, img->len, 8), MOST_PIXELS) :
		FRAMES_TOO_MANY(s)))
	gives(returned == 0 || returned == 413 || img->len < 13 || SCAN_FAILS(img, s) ||
		WALK_TWO(img->src, img->len, 6) == 0 || WALK_TWO(img->src, img->len, 8) == 0)
)
{
	const uint8_t *const p = img->src;
	const size_t n = img->len;
	walk_file(p, n);
	if (n < 13)
		return 422;
	const int status = dimensions(img, little16(p + 6), little16(p + 8));
	if (status)
		return status;
	s->pos = 13;
	s->plays = 1;
	s->sum = (FrameSum) { .w = img->source_w, .h = img->source_h, .out_w = img->width, .out_h = img->height };
	walk_scan(p, n);
	count_begins(img, &s->sum);
	if (p[10] & 128)
		s->pos += 6u << (p[10] & 7);
	while (s->pos < n && !s->trailer)
	LOOP(
		writes(*s SCAN_VARIABLES)
		keeps(SCAN(s) && s->pos > 0 && SCAN_OF(img, s) && SCANNED(s) && WALK_FILE(p, n))
		keeps(s->trailer || SCAN_COUNTS(img, s))
		lessens(2 * (GIF_LARGEST + 4096 - s->pos) + !s->block)
	)
	{
		if (!s->block) {
			const int ended = scan_header(img, s);
			if (ended >= 0)
				return ended;
			continue;
		}
		if (!scan_data(img, s))
			return 0;
	}
	return 0;
}

/* An animation. Its canvas becomes a frame of the movie as it is, through one
 * of the reductions, or as the frame of the picture. */
typedef struct {
	GifScan scan;
	Gif *gif;
	unsigned index;            /* of the next frame */
	Shrink *shrink;
	unsigned asks;             /* So many frames decide whether the others become planes. 0: none do. */
	int video;                 /* are there planes instead of it? All frames are opaque. */
	Planes *planes;
	int pixels;                /* don't try this */
	uint8_t *frame;            /* what `shrink` makes of the canvas */
	int begun;                 /* is there a movie? */
	Movie *movie;
} GifProgress;

/* In promises: what is true between two frames. say is needs or gives. */
#define SHRINK_THEN(s, w_, h_, img) (SHRINK(s) && (s)->w == (w_) && (s)->h == (h_) && (s)->out_w == (img)->width && (s)->out_h == (img)->height)
#define SHRUNK(frame, img) (SIDES(img) && RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) <= 1 << 26 && object(frame, 4 * RESULT_PIXELS(img)))
#define PLANES_THEN(p, w_, h_, img) (PLANES_OF(p) && (p)->w == (w_) && (p)->h == (h_) && (p)->out_w == (img)->width && (p)->out_h == (img)->height)
#define PLANES_REST(say, p) say((p) == NULL || PLANES_OUT(p)) \
	say((p) == NULL || ((p)->copies ? missing((p)->below) && missing((p)->rows) && missing((p)->units) && missing((p)->spans) && missing((p)->sums) : \
		PLANES_ROWS(p) && PLANES_SPANS(p) && PLANES_SUMS(p))) \
	say((p) == NULL || (p)->copies || PLANES_UNITS(p))
#define GIF_THEN(say, g) say((g) == NULL || GIF_STATE(g)) \
	say((g) == NULL || growing((g)->line, (g)->reserved, 4 * (g)->width)) \
	say((g) == NULL || growing((g)->marks, (g)->reserved, 2 * GIF_WORDS_OF(g) + 16)) \
	say((g) == NULL || growing((g)->canvas, (g)->canvas_room, (g)->canvas_room)) \
	say((g) == NULL || growing((g)->saved, (g)->saved_room, (g)->saved_room))
#define PROGRESS(say, img, d) \
	say(missing((d)->gif) || (GIF((d)->gif) && (d)->gif->width == (img)->source_w && (d)->gif->height == (img)->source_h)) GIF_THEN(say, (d)->gif) \
	say(missing((d)->shrink) || SHRINK_THEN((d)->shrink, (img)->source_w, (img)->source_h, img)) \
	say((d)->shrink != NULL ? SHRUNK((d)->frame, img) : ANY_BLOCK((d)->frame)) \
	say((d)->video ? PLANES_THEN((d)->planes, (img)->source_w, (img)->source_h, img) : missing((d)->planes)) PLANES_REST(say, (d)->planes) \
	say((d)->begun ? MOVIE((d)->movie) : missing((d)->movie)) \
	say(SCAN(&(d)->scan) && SCANNED(&(d)->scan) && ((d)->scan.pos == 0 ? (d)->gif == NULL : SCAN_OF(img, &(d)->scan))) \
	say((d)->gif != NULL || ((d)->index == 0 && (d)->shrink == NULL && !(d)->video && !(d)->begun)) \
	say((d)->index == 0 || (d)->gif->canvas_room) \
	say((d)->gif == NULL || (d)->gif->pixels != GIF_SHARED || ((d)->pixels && !(img)->careful && !SAME_SIZE(img))) \
	say(!(d)->video || ((d)->shrink == NULL && !(d)->pixels)) \
	say(!(d)->begun || (d)->video || (d)->shrink != NULL || SAME_SIZE(img) || (!(d)->pixels && (d)->gif->kind != GIF_COLORS))
/* The last line has nothing for the other size only if change_to_planes() has failed. */
#define SAME_SIZE(img) ((img)->width == (img)->part.w && (img)->height == (img)->part.h)

/* A conversion has just one GifProgress. At the start and after each step, check_progress()
 * proves all of PROGRESS. A step gets those same conditions and has to prove them again,
 * including on failure. The loop only passes this fact from one step to the next. */
#define AND_PROGRESS(x) && (x)
#ifdef CLOSED_TABLES
#define NEXT_PROGRESS(img, d) needs(CLOSED(progress_ready, 1 PROGRESS(AND_PROGRESS, img, d))) gives(progress_ready)
#define INSIDE_PROGRESS(...)
#else
#define NEXT_PROGRESS(img, d) PROGRESS(needs, img, d) gives(progress_ready)
#define INSIDE_PROGRESS(...) __VA_ARGS__
#endif

static inline void
open_progress(const Image *img, GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	PROGRESS(needs, img, d)
	writes(progress_ready)
	gives(!progress_ready)
)
{
	(void) img, (void) d;
	only_proof(progress_ready = 0;)
}

static inline void
check_progress(const Image *img, const GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	PROGRESS(needs, img, d)
	writes(progress_ready)
	gives(progress_ready)
)
{
	(void) img, (void) d;
	only_proof(progress_ready = 1;)
}

#define RELEASE_SHRINK(d) frees((d)->frame; (d)->shrink != NULL: (d)->shrink, (d)->shrink->rows, (d)->shrink->columns, (d)->shrink->sums, (d)->shrink->marks)

/* Free everything except for the scan. Then the frames can be read again, with pixels. */
static void
close_gif(const Image *img, GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	NEXT_PROGRESS(img, d)
	writes(*d, heap SCAN_VARIABLES, progress_ready ALSO(pointer(d->movie)))
	INSIDE_PROGRESS(
		writes(IF_ANY(d->movie))
		frees(d->movie; d->gif != NULL: d->gif, d->gif->indices, d->gif->line, d->gif->marks, d->gif->canvas, d->gif->saved)
		frees(d->planes != NULL: d->planes, d->planes->y, d->planes->marks, d->planes->below, d->planes->rows, d->planes->units, d->planes->spans, d->planes->sums)
		RELEASE_SHRINK(d)
	)
	gives(d->scan.pos == before(d->scan.pos) && d->pixels && missing(d->movie))
)
{
	open_progress(img, d);
	gif_free(d->gif);
	shrink_free(d->shrink);
	free(d->frame);
	if (d->video && !d->planes->copies) {
		(void) product(d->planes->lines, d->planes->row_pairs);
		(void) product(BLOCK_UNITS * d->planes->blocks, d->planes->terms);
	}
	planes_free(d->planes);
	movie_free(d->movie);
	*d = (GifProgress) { .scan = d->scan, .pixels = 1 };
	check_progress(img, d);
}

/* The reader of a file whose canvas has only the part that stays */
static Gif *
canvas_for(const Image *img, GifPixels pixels)
{
	Gif *const g = gif_new(img->src, img->len, img->part.w, img->part.h, pixels);
	if (g && img->cut && !gif_part(g, img->source_w, img->source_h, img->part.x, img->part.y)) {
		gif_free(g);
		return NULL;
	}
	return g;
}

/* In promises: what a new frame changes */
#define READS_FRAME(d) (d)->index, pointer((d)->gif), pointer((d)->shrink), pointer((d)->frame), pointer((d)->planes), pointer((d)->movie), heap SCAN_VARIABLES, progress_ready
#define NEW_FRAME(img, d) (d)->pixels, (d)->video, (d)->begun, pointer((img)->frame), READS_FRAME(d) PALETTE_VARIABLES

/* Each step for a new frame begins like the last one ended. */
#define NEEDS_PIXELS(img, d) (!(img)->careful || (d)->pixels)
#define PROGRESS_NEEDS(img, d) needs(object(img, sizeof(Image)) && SOURCE(img) && (img)->frame == NULL && object(d, sizeof(GifProgress)) && (d)->scan.pos != 0 && NEEDS_PIXELS(img, d)) NEXT_PROGRESS(img, d)

static int
read_next(const Image *img, GifProgress *d, GifFrame *frame)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(GIF_FILE(img) && object(frame, sizeof(GifFrame)) && d->index < d->scan.count)
	writes(READS_FRAME(d), *frame)
	INSIDE_PROGRESS(
		writes(d->gif != NULL: whole(d->gif), whole(d->gif->indices); d->gif && d->gif->line: whole(d->gif->line); d->gif && d->gif->marks: whole(d->gif->marks))
		writes(d->gif && d->gif->canvas: whole(d->gif->canvas); d->gif && d->gif->saved: whole(d->gif->saved))
		frees(d->gif != NULL: d->gif->canvas, d->gif->saved)
	)
	gives(returned || (d->index == before(d->index) + 1 && IN_CANVAS(frame->changed, img->source_w, img->source_h)))
	gives(returned != 413 || heap_can_fail)
)
{
	const int w = img->part.w, h = img->part.h;
	int status = 0;
	open_progress(img, d);
	if (!d->gif) {
		(void) product(h, w);
		/* A reduction only looks up the colors that it needs. Without one, the canvas is the result. A careful attempt
		 * has no memory for another canvas later. */
		const int indices = !img->careful && (img->width != w || img->height != h);
		d->gif = canvas_for(img, !d->pixels ? GIF_VIDEO : indices ? GIF_SHARED : GIF_BGRA);
		status = !d->gif ? 413 : img->careful ? gif_reserve(d->gif, d->scan.restores) : 0;
	}
	if (!status)
		status = gif_read(d->gif, img->src, img->len, frame);
	d->index += !status;
	check_progress(img, d);
	return status;
}

/* The first frame decides what all of them need. */
static int
begin_movie(Image *img, GifProgress *d, const Settings *config)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(object(config, sizeof(Settings)) && d->index > 0 && !d->begun)
	writes(READS_FRAME(d), pointer(img->frame), d->video, d->begun)
	gives(d->index == before(d->index) && (returned || d->begun) && missing(img->frame))
	gives(returned != 413 || heap_can_fail)
)
{
	const int w = img->part.w, h = img->part.h;
	int status = 0;
	open_progress(img, d);
	const Gif *const g = d->gif;
	if (g->kind != GIF_COLORS && !d->pixels && !d->shrink && !d->video) {
		d->planes = planes_new(w, h, img->width, img->height);
		d->video = d->planes != NULL;
		status = d->video ? 0 : 413;
	}
	else if (!d->video && !d->shrink && (img->width != w || img->height != h)) {
		Shrink *const s = shrink_new(w, h, img->width, img->height);
		if (!s || new_frame(img)) {
			shrink_free(s);
			status = 413;
		}
		else {
			d->shrink = s;
			d->frame = img->frame;
		}
		img->frame = NULL;
	}
	if (!status) {
		d->movie = movie_new(img, config);
		d->begun = d->movie != NULL;
		status = d->begun ? 0 : 413;
	}
	check_progress(img, d);
	return status;
}

/* The size of planes in the form of webp.h: facts for the proofs */
/* Proof: products */
static inline void
twice_as_product(int lines, int half)
PROMISE(
	needs(lines >= 0 && lines <= MOST_SAMPLES && half >= 0 && half <= MOST_SAMPLES)
	writes()
	gives(PRODUCT(2 * lines, 2 * half) == 4 * PRODUCT(lines, half))
)
{
	(void) lines, (void) half;
}

static void
view_facts(const Planes *p)
PROMISE(
	needs(PLANES_OF(p))
	writes()
	gives(PRODUCT(p->out_h - 1, p->stride) <= 1 << 26 && PRODUCT(p->out_h - 1, p->stride) + p->out_w <= 4 * p->quarter)
	gives(PRODUCT(PLANE_ROWS(p->out_h), p->stride / 2) + ((p->out_w + 1) >> 1) <= p->quarter)
	gives(PRODUCT(p->out_h, MARK_WORDS(p->out_w)) <= PLANES_MARKS(p) && PLANES_MARKS(p) <= 1 << 23)
)
{
	const int lines = p->lines, half = p->stride / 2, words = MARK_WORDS(p->out_w);
	twice_as_product(lines, half);
	(void) product(p->out_h - 1, p->stride);
	inside(p->out_h - 1, 1, 2 * lines, p->stride);
	(void) product(1, p->stride);
	inside(lines - 1, 1, lines, half);
	(void) product(1, half);
	inside(0, p->out_h, 2 * lines, words);
	(void) product(2 * lines, words);
}

#define ADDS_FRAME(img, d, frame) \
	PROGRESS_NEEDS(img, d) \
	needs(object(frame, sizeof(GifFrame)) && IN_CANVAS((frame)->changed, (img)->source_w, (img)->source_h) && (d)->index > 0 && (d)->index <= (d)->scan.count && (d)->begun)

static int
send_planes(const Image *img, GifProgress *d, const GifFrame *frame)
PROMISE(
	ADDS_FRAME(img, d, frame)
	needs(d->video)
	writes(READS_FRAME(d) PALETTE_VARIABLES)
	INSIDE_PROGRESS(writes(whole(d->movie), whole(d->planes->y), whole(d->planes->marks), d->planes->slack, d->planes->partial; IF_ANY(d->planes->sums)))
	gives(d->index == before(d->index))
	gives(REFUSES(returned))
)
{
	open_progress(img, d);
	const Gif *const g = d->gif;
	view_facts(d->planes);
	(void) product(g->height, g->width);
	/* The first frame can change the quality. */
	planes_slack(d->planes, movie_step(d->movie));
	const Rect changed = planes_update(d->planes, g->canvas, g->kind == GIF_INDICES ? g->words : NULL, frame->changed, g->marks);
	const Vp8Planes canvas = planes_view(d->planes);
	const int status = movie_add_planes(d->movie, img, frame->delay * 10, changed, &canvas, planes_marks(d->planes));
	refused(MOVIE_REFUSES, status == 413);
	check_progress(img, d);
	return status;
}

static int
send_pixels(Image *img, GifProgress *d, const GifFrame *frame)
PROMISE(
	ADDS_FRAME(img, d, frame)
	needs(!d->video)
	writes(READS_FRAME(d), pointer(img->frame), whole(shrink_palette), refusals)
	INSIDE_PROGRESS(writes(whole(d->movie); d->shrink != NULL: whole(d->frame), whole(d->shrink->marks); d->shrink && d->shrink->sums: whole(d->shrink->sums)))
	gives(d->index == before(d->index) && missing(img->frame))
	gives(REFUSES(returned))
)
{
	const unsigned duration = frame->delay * 10;
	const int words = MARK_WORDS(img->part.w);
	int status = 500;
	open_progress(img, d);
	const Gif *const g = d->gif;
	exchanged(img->part.w, img->part.h);
	if (d->shrink) {
		const Rect changed = shrink_update(d->shrink, g->canvas, g->kind == GIF_INDICES ? g->words : NULL, frame->changed, g->marks, d->frame);
		img->frame = d->frame;
		status = movie_add(d->movie, img, duration, changed, d->shrink->marks, (Rect) { 0 });
		refused(MOVIE_REFUSES, status == 413);
	}
	/* Only a canvas for planes or a reduction can have another kind. */
	else if (g->kind == GIF_COLORS) {
		inside(0, frame->changed.y + frame->changed.h, img->part.h, words);
		const Rect changed = marked_rect(g->marks, words, frame->changed);
		/* Without a reduction, the result is the canvas itself. */
		img->frame = g->canvas;
		status = movie_add(d->movie, img, duration, changed, g->marks, (Rect) { 0 });
		refused(MOVIE_REFUSES, status == 413);
	}
	img->frame = NULL;
	check_progress(img, d);
	return status;
}

/* Marks for all pixels, or NULL */
static uint16_t *
all_marked(int w, int h)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	writes(heap)
	gives(returned == NULL ? heap_can_fail : object(returned, 2 * PRODUCT(h, MARK_WORDS(w)) + 16))
)
{
	const int words = MARK_WORDS(w), all = product(h, words);
	uint16_t *const marks = malloc(planned_first(2 * all + 16));
	if (!marks)
		return NULL;
	WIDE_LOOP
	for (int i = 1; i <= all; i++)
	COUNTS(i, all + 1, whole(marks))
		marks[i - 1] = i % words ? 0xffff : (2u << ((w - 1) & 15)) - 1;
	return marks;
}

/* Go on with planes. The movie already has the frames before. */
static int
change_to_planes(Image *img, GifProgress *d)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(d->index > 0 && d->begun)
	writes(NEW_FRAME(img, d))
	INSIDE_PROGRESS(writes(whole(d->gif), whole(d->movie)) RELEASE_SHRINK(d))
	gives(d->index == before(d->index) && d->begun && missing(img->frame) && NEEDS_PIXELS(img, d))
	gives(refusals == before(refusals) && (returned != 413 || heap_can_fail))
)
{
	const int w = img->part.w, h = img->part.h;
	uint16_t *marks = NULL;
	open_progress(img, d);
	int status = gif_to_video(d->gif) ? 0 : 500;
	if (!status) {
		shrink_free(d->shrink);
		d->shrink = NULL;
		d->pixels = 0;
		d->planes = planes_new(w, h, img->width, img->height);
		d->video = d->planes != NULL;
		/* All of the canvas is new for them, and not only what the last frame has changed. */
		marks = all_marked(w, h);
		status = d->planes && marks ? 0 : 413;
	}
	if (!status) {
		(void) product(h, w);
		exchanged(img->width, img->height);
		planes_slack(d->planes, movie_step(d->movie));
		(void) planes_update(d->planes, d->gif->canvas, d->gif->words, (Rect) { 0, 0, w, h }, marks);
		const uint32_t *const shown = movie_screen(d->movie, img);
		if (shown)
			planes_show(d->planes, shown, (const uint32_t *) d->frame);
		free(d->frame);
		d->frame = NULL;
	}
	free(marks);
	check_progress(img, d);
	return status;
}

/* Do planes take about as few bytes for the frames so far? To know that, these have to be in the file, so this only asks if there can
 * be planes. */
static int
ask_movie(const Image *img, GifProgress *d, int *losses)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(object(losses, sizeof(int)) && d->index > 0 && d->begun)
	writes(READS_FRAME(d), *losses, refusals)
	INSIDE_PROGRESS(writes(whole(d->movie)))
	gives(d->index == before(d->index))
	gives(REFUSES(returned))
)
{
	open_progress(img, d);
	const int status = d->gif->kind == GIF_INDICES ? movie_losses(d->movie, losses) : 0;
	refused(MOVIE_REFUSES, status == 413);
	check_progress(img, d);
	return status;
}

/* Add all frames. Proof: closed-tables */
static int
add_frames(Image *img, GifProgress *d, const Settings *config)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(GIF_FILE(img) && object(config, sizeof(Settings)))
	writes(NEW_FRAME(img, d))
	gives(missing(img->frame))
	gives(REFUSES(returned))
)
{
	while (d->index < d->scan.count)
	LOOP(writes(NEW_FRAME(img, d)) keeps(progress_ready && img->frame == NULL && NEEDS_PIXELS(img, d) && refusals == entered(refusals)) lessens(d->scan.count - d->index))
	{
		GifFrame frame;
		int status = read_next(img, d, &frame);
		if (!status && !d->begun)
			status = begin_movie(img, d, config);
		if (!status)
			status = d->video ? send_planes(img, d, &frame) : send_pixels(img, d, &frame);
		int losses = 0;
		if (!status && d->index == d->asks && d->index < d->scan.count)
			status = ask_movie(img, d, &losses);
		if (!status && losses)
			status = change_to_planes(img, d);
		if (status)
			return status;
	}
	return 0;
}

static int
finish_gif(Image *img, GifProgress *d, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)) && object(out, sizeof(Output)))
	NEXT_PROGRESS(img, d)
	writes(img->frames, pointer(d->gif), pointer(d->shrink), pointer(d->frame), pointer(d->planes), pointer(d->movie), *out, heap SCAN_VARIABLES, refusals, progress_ready)
	INSIDE_PROGRESS(writes(IF_ANY(d->movie)))
	gives(REFUSES(returned))
)
{
	open_progress(img, d);
	const int status = d->begun ? movie_finish(d->movie, d->scan.plays, out) : 422;
	if (!status)
		img->frames = movie_frames(d->movie);
	refused(MOVIE_REFUSES, status == 413);
	check_progress(img, d);
	return status;
}

/* The entries of the table that all frames share, or as many as possible if there is none. Many programs fill it up with the same
 * color to a power of two. Only one of these counts. */
static int
shared_colors(const Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img))
	writes()
	gives(returned >= 1 && returned <= GIF_PALETTE)
)
{
	const uint8_t *const file = img->src;
	if (img->len < 13 || !(file[10] & 128))
		return GIF_PALETTE;
	int n = 2 << (file[10] & 7);
	if (img->len < 13 + 3 * (size_t) n)
		return GIF_PALETTE;
	while (n > 1 && !memcmp(file + 13 + 3 * (n - 1), file + 13 + 3 * (n - 2), 3))
	LOOP(writes(n) keeps(n >= 1 && n <= GIF_PALETTE && 13 + 3 * (size_t) n <= img->len) lessens(n))
		n--;
	return n;
}

/* How the canvas becomes frames. Planes take less time, but only pixels can become frames without losses, which keep thin colored
 * lines. So the third way begins with pixels, and goes on with planes if the first frames are about as small like that. */
enum { AS_PLANES, AS_PIXELS, AS_FIRST };
/* From FINE_QUALITY on, frames without losses are often as small as others. From this quality on, colors that are mixed with those next to
 * them are easy to see. */
enum { FINE_FRAMES = 95 };

static int
choose_way(const Image *img, const Settings *config)
{
	/* A careful attempt has no memory for planes. */
	if (img->careful || img->target == PNG_OUT || config->lossless || config->colors == COLORS_FINE)
		return AS_PIXELS;
	if (config->exactness == LOSSLESS_NEVER)
		return AS_PLANES;
	const int resized = img->width != img->part.w || img->height != img->part.h, simple = resized && config->colors == COLORS_SIMPLE;
	/* 16 or 64 colors, one for transparent pixels, and one that fills the table up. With so few, frames without losses are often
	 * much smaller, but a reduction mixes them. */
	const int few = shared_colors(img) <= (resized ? 18 : 66);
	if (few && !simple)
		return AS_PIXELS;
	if (!few && config->quality < FINE_QUALITY)
		return AS_PLANES;
	return simple || (resized && config->quality < FINE_FRAMES) ? AS_FIRST : AS_PIXELS;
}

/* How many frames decide. Some recordings have a photo first, and then parts that are much smaller without losses, so the first one
 * alone says too little. But the first frame with another palette turns the canvas into colors, and that can't become planes any more. */
static unsigned
frames_to_ask(const GifScan *s, const Settings *config)
{
	enum { FRAMES = 4 };
	return config->colors == COLORS_SIMPLE ? 1 : s->own && s->own < FRAMES ? s->own : FRAMES;
}

/* ---- Stills ---- */

/* The pixels of the only frame */
static void
draw_still(const Gif *g, uint8_t *frame)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && object(frame, 4 * PRODUCT(g->height, g->width)))
	writes(whole(frame))
)
{
	for (int y = 0; y < g->height; y++)
	COUNTS(y, g->height, whole(frame))
		gif_row(g, y, frame + 4 * line_start(y, g->height, g->width));
}

/* The same for a filter, which gets so many rows at once */
enum { ROWS = 16 };
static void
filter_still(const Gif *g, Filter *f, uint8_t *rows, uint8_t *frame)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && object(rows, 4 * PRODUCT(ROWS, g->width)))
	needs(FILTER(f) && FILTER_ACROSS(f) <= g->width && FILTER_RESULT(f, frame))
	writes(whole(rows), whole(frame), FILTER_CHANGES(f))
)
{
	const int w = g->width, h = g->height;
	int y = 0;
	(void) product(ROWS, w);
	while (y < h)
	LOOP(
		writes(y, whole(rows), whole(frame), FILTER_CHANGES(f))
		keeps(y >= 0 && y <= h)
		keeps(FILTER_STATE(f))
		lessens(h - y)
	)
	{
		const int count = h - y < ROWS ? h - y : ROWS;
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(rows))
			gif_row(g, y + i, rows + 4 * line_start(i, ROWS, w));
		inside(0, count, ROWS, w);
		(void) picture_size(w, count);
		resize_rows(f, rows, 4 * w, count, frame);
		y += count;
	}
}

/* The only frame, to img->frame */
static int
still_frame(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && SOURCE(img) && UPRIGHT(img) && img->frame == NULL && img->filter == NULL && img->scratch == NULL)
	writes(img->kernel, img->width, img->height, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap ALSO(progress_ready))
	gives(returned != 413 || heap_can_fail)
	gives(ANY_FILTER(img->filter))
	gives(img->scratch == NULL || object(img->scratch, 1))
	gives(returned ? img->frame == NULL || object(img->frame, 1) : FRAME(img))
)
{
	const int w = img->part.w, h = img->part.h;
	(void) product(h, w);
	Gif *const g = canvas_for(img, GIF_BGRA);
	if (!g)
		return 413;
	int status = gif_read_rows(g, img->src, img->len);
	if (!status && gif_colors(g) <= 32)
		img->kernel = KERNEL_AREA;
	if (!status) {
		/* The canvas is only that part already. */
		img->cut = 0;
		status = prepare(img, w, h, 1, 1);
	}
	if (!status && img->filter && !(img->scratch = malloc(planned(4 * product(ROWS, w), PLAN_GIF_ROWS(ROWS, w)))))
		status = 413;
	exchanged(w, h);
	if (!status && img->filter)
		filter_still(g, img->filter, img->scratch, img->frame);
	else if (!status)
		draw_still(g, img->frame);
	gif_free(g);
	return status;
}

/* ---- For the other files ---- */

/* A complete file. */
static int
open_gif(Image *img, GifScan *scan)
{
	int status = scan_gif(img, scan);
	refused(SCAN_REFUSES, status == 413);
	return status || scan->trailer ? status : 422;
}

/* A pull decoder for writers in other modules. It makes frames smaller where it draws them, and only the part that changed. After a
 * failure, the first word for the caller is the status. */
typedef struct {
	const uint8_t *src;
	size_t len;
	Gif *gif;
	unsigned index;
	/* Without a reduction, the canvas is the result, and both of these are NULL. */
	Shrink *shrink;
	uint8_t *frame;
} GifSource;

/* In promises: src/engine/sequence.mjs keeps the file until gif_close(). */
#define GIF_ORDER(s) ((s)->gif->rgba && ((s)->shrink ? (s)->gif->pixels == GIF_SHARED || (s)->gif->pixels == GIF_BGRA : \
	(s)->gif->pixels == GIF_RGBA && (s)->gif->kind == GIF_COLORS))
#define GIF_SMALLER(s) ((s)->shrink == NULL ? (s)->frame == NULL : SHRINK((s)->shrink) && (s)->shrink->w == (s)->gif->width && (s)->shrink->h == (s)->gif->height && \
	PRODUCT((s)->shrink->out_w, (s)->shrink->out_h) <= 1 << 26 && object((s)->frame, 4 * PRODUCT((s)->shrink->out_w, (s)->shrink->out_h)))

EMSCRIPTEN_KEEPALIVE
void
gif_close(GifSource *s)
PROMISE(
	needs(s == NULL || (object(s, sizeof(GifSource)) && (s->gif == NULL || object(s->gif, sizeof(Gif))) && ANY_BLOCK(s->frame)))
	needs(s == NULL || s->gif == NULL || (OWNED(s->gif->indices) && OWNED(s->gif->line) && OWNED(s->gif->marks) && OWNED(s->gif->canvas) && OWNED(s->gif->saved)))
	needs(s == NULL || s->shrink == NULL || (object(s->shrink, sizeof(Shrink)) && SHRINK_OWNED(s->shrink)))
	writes(heap)
	frees(s != NULL: s, s->frame; s != NULL && s->gif != NULL: s->gif, s->gif->indices, s->gif->line, s->gif->marks, s->gif->canvas, s->gif->saved)
	frees(s != NULL && s->shrink != NULL: s->shrink, s->shrink->rows, s->shrink->columns, s->shrink->sums, s->shrink->marks)
)
{
	if (!s)
		return;
	gif_free(s->gif);
	shrink_free(s->shrink);
	free(s->frame);
	free(s);
}

/* The words for the caller: the sides of the canvas, how many frames there are, how often they play, the sides of the
 * result, and what all frames count together before and after resizing, see frame-sum.h */
enum { GIF_META = 8 };

/* `restores`: one of the frames may restore an earlier canvas. If that isn't known yet, the memory for it comes later. */
static GifSource *
new_source(Image *img, int restores)
{
	GifSource *s = calloc(1, planned_constant(sizeof(*s), PLAN_SEQUENCE));
	if (!s)
		return NULL;
	const int w = img->part.w, h = img->part.h, smaller = img->width != w || img->height != h;
	(void) product(h, w);
	*s = (GifSource) { .src = img->src, .len = img->len, .gif = canvas_for(img, smaller ? GIF_SHARED_RGBA : GIF_RGBA) };
	int fits = s->gif != NULL;
	if (fits && smaller) {
		img->animated = 1;
		s->shrink = shrink_new(w, h, img->width, img->height);
		fits = s->shrink && !new_frame(img);
		s->frame = img->frame;
	}
	/* All that a frame can need is there from the start. */
	else if (fits)
		fits = !gif_reserve(s->gif, restores);
	if (!fits) {
		gif_close(s);
		return NULL;
	}
	return s;
}

EMSCRIPTEN_KEEPALIVE
GifSource *
gif_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
PROMISE(
	needs(len <= 1 << 30 && object(src, len) && object(meta, GIF_META * sizeof(uint32_t)))
	writes(bytes(meta, GIF_META * sizeof(uint32_t)), heap SCAN_VARIABLES, refusals)
	gives(returned != NULL || REFUSES(meta[0]))
	gives(returned == NULL || (object(returned, sizeof(GifSource)) && returned->src == src && returned->len == len && !returned->index))
	gives(returned == NULL || (GIF(returned->gif) && GIF_STATE(returned->gif) && GIF_SMALLER(returned)))
	/* Until the first frame, a canvas for a reduction isn't there. */
	gives(returned == NULL || (returned->shrink ? returned->gif->pixels == GIF_SHARED && returned->gif->rgba : GIF_ORDER(returned)))
)
{
	Image img = { .src = src, .len = len, .bound_w = BOUND_IN(x), .bound_h = BOUND_IN(y), .place_x = POINT_IN(x), .place_y = POINT_IN(y) };
	GifScan scan = { 0 };
	if ((meta[0] = open_gif(&img, &scan)))
		return NULL;
	meta[0] = 413;
	GifSource *const s = new_source(&img, scan.restores);
	if (!s)
		return NULL;
	meta[0] = img.part.w;
	meta[1] = img.part.h;
	meta[2] = scan.count;
	meta[3] = scan.plays;
	meta[4] = img.width;
	meta[5] = img.height;
	meta[6] = scan.sum.pixels;
	meta[7] = scan.sum.results;
	return s;
}

/* Returns the next frame as RGBA pixels with the size of the result, or NULL. They stay until the next call. The frames can only be
 * read in their order. The words for the caller are the time, or the status after a failure, and between which rows the pixels can differ
 * from those of the last frame. */
EMSCRIPTEN_KEEPALIVE
const uint8_t *
gif_next(GifSource *s, unsigned index, uint32_t *meta)
PROMISE(
	needs(object(s, sizeof(GifSource)) && s->len <= 1 << 30 && object(s->src, s->len) && object(meta, 3 * sizeof(*meta)))
	GIF_NEEDS(s->gif)
	needs(GIF_SMALLER(s) && GIF_ORDER(s))
	writes(s->index, bytes(meta, 3 * sizeof(*meta)), whole(s->gif), whole(s->gif->indices), heap GIF_VARIABLES, whole(shrink_palette))
	writes(IF_ANY(s->gif->line); IF_ANY(s->gif->marks); IF_ANY(s->gif->canvas); IF_ANY(s->gif->saved); IF_ANY(s->frame))
	writes(s->shrink != NULL: whole(s->shrink->marks); s->shrink != NULL && s->shrink->sums != NULL: whole(s->shrink->sums))
	frees(s->gif->canvas, s->gif->saved)
	gives(GIF_ORDER(s))
	gives(returned == NULL || returned == (s->shrink ? s->frame : s->gif->canvas))
	gives(returned != NULL || meta[0] != 413 || heap_can_fail)
	GIF_GIVES(s->gif)
)
{
	GifFrame frame;
	Gif *const g = s->gif;
	if ((meta[0] = index != s->index ? 500 : gif_read(g, s->src, s->len, &frame)))
		return NULL;
	meta[0] = frame.delay * 10;
	s->index++;
	exchanged(g->width, g->height);
	(void) product(g->height, MARK_WORDS(g->width));
	const int words = MARK_WORDS(g->width);
	inside(0, frame.changed.y + frame.changed.h, g->height, words);
	/* The reduction only replaces what changed. */
	const Rect r = s->shrink ? shrink_update(s->shrink, g->canvas, g->kind == GIF_INDICES ? g->words : NULL, frame.changed, g->marks, s->frame)
		: marked_rect(g->marks, words, frame.changed);
	meta[1] = r.y;
	meta[2] = r.y + r.h;
	return s->shrink ? s->frame : g->canvas;
}

int
read_first_frame(Image *img)
{
	GifScan scan = { 0 };
	int status = open_gif(img, &scan);
	if (!status)
		status = still_frame(img);
	return status;
}

/* Proof: closed-tables */
int
convert_gif(Image *img, const Settings *config, Output *out)
{
	GifScan scan = { 0 };
	int status = open_gif(img, &scan);
	if (status)
		return status;
	img->frames = scan.count;
	img->animated = img->frames > 1;
	if (!img->animated)
		return still_frame(img);
	if (img->target != WEBP_OUT && img->target != PNG_OUT)
		return 409;
	const int way = scan.transparent ? AS_PIXELS : choose_way(img, config);
	GifProgress d = { .scan = scan, .pixels = way != AS_PLANES, .asks = way == AS_FIRST ? frames_to_ask(&scan, config) : 0 };
	only_proof(progress_ready = 0;)
	check_progress(img, &d);
	status = add_frames(img, &d, config);
	if (status == GIF_OTHER && !d.pixels) {
		/* A later frame has holes where the last one was cleared. Only its pixels tell that. */
		close_gif(img, &d);
		status = add_frames(img, &d, config);
	}
	if (!status)
		status = finish_gif(img, &d, out);
	close_gif(img, &d);
	return status;
}

/* ---- While the file arrives ---- */

/* An animation that isn't complete yet. Each frame that is there becomes a part of the result at once. What convert_gif() knows from a look at the
 * whole file is a guess here, and a frame that proves it wrong makes the work begin again. So the result has the same bytes. The Image has the
 * file so far. src/engine/arriving-gif.mjs calls these functions. */
typedef struct {
	Image img;
	Settings config;
	GifProgress d;
	GifSource *source;           /* for a writer in another module, which asks for each frame */
	size_t room;                 /* of the file */
	int status;                  /* Why only a look at the whole file can tell the result */
	int begun;
	/* For the caller, in this order */
	Output out;
	unsigned frames;
} GifArrival;

/* A GIF file with these options. Its bytes come later. */
static Image
image_of(int w, int h, int x, int y, int both, int ways)
{
	const int target = FORMAT_IN(ways);
	return (Image) { .type = 'G', .bound_w = w, .bound_h = h, .place_x = x, .place_y = y, .frames = 1, .target = target,
		.kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS, .lossless = target == WEBP_OUT && wants_lossless(QUALITY_IN(both), LOSSLESS_IN(ways)) };
}

EMSCRIPTEN_KEEPALIVE
GifArrival *
gif_arrives(int x, int y, int both, int ways)
{
	GifArrival *const a = calloc(1, sizeof(*a));
	if (!a)
		return NULL;
	a->img = image_of(BOUND_IN(x), BOUND_IN(y), POINT_IN(x), POINT_IN(y), both, ways);
	a->status = configuration(&a->config, both, ways, a->img.lossless);
	return a;
}

/* Where the next bytes go, at least so many, or NULL */
EMSCRIPTEN_KEEPALIVE
uint8_t *
gif_room(GifArrival *a, size_t more)
{
	Image *const img = &a->img;
	if (a->room - img->len < more) {
		const size_t room = img->len + more > a->room + a->room / 2 ? img->len + more : a->room + a->room / 2;
		uint8_t *const file = realloc(img->src, room);
		if (!file)
			return NULL;
		img->src = file;
		a->room = room;
	}
	return img->src + img->len;
}

/* Read on where the scan ended. This gives what scan_gif() would for the file so far. */
static int
scan_on(Image *img, GifScan *s)
{
	if (!s->pos)
		return img->len < 13 ? 0 : scan_gif(img, s);
	while (s->pos < img->len && !s->trailer) {
		if (s->block) {
			if (!scan_data(img, s))
				return 0;
			continue;
		}
		const int ended = scan_header(img, s);
		if (ended >= 0)
			return ended;
	}
	return 0;
}

/* Add the frames that are there. Returns an HTTP status, or 0. */
static int
frames_arrived(GifArrival *a)
{
	Image *const img = &a->img;
	GifProgress *const d = &a->d;
	const GifScan *const s = &d->scan;
	if (!a->begun) {
		const int way = s->transparent ? AS_PIXELS : choose_way(img, &a->config);
		/* These decide once they have seen that there is one more frame. */
		if (s->count < (way == AS_FIRST && !s->trailer ? 5 : 2))
			return 0;
		img->animated = 1;
		d->pixels = way != AS_PLANES;
		d->asks = way == AS_FIRST ? frames_to_ask(s, &a->config) : 0;
		a->begun = 1;
	}
	int status = s->transparent && !d->pixels ? GIF_OTHER : 0;
	if (s->transparent)
		d->asks = 0;
	if (!status)
		status = add_frames(img, d, &a->config);
	if (status == GIF_OTHER && !d->pixels) {
		close_gif(img, d);
		status = add_frames(img, d, &a->config);
	}
	return status;
}

/* So many more bytes are there. Returns who reads the frames for a writer in another module. The words for the caller are the status, then how
 * many frames are complete, what they count together before and after resizing, whether the file has ended, how often the animation plays, the
 * sides of the canvas and those of the result. */
EMSCRIPTEN_KEEPALIVE
GifSource *
gif_arrived(GifArrival *a, size_t size, uint32_t *meta)
{
	Image *const img = &a->img;
	GifScan *const s = &a->d.scan;
	img->len += size;
	if (!a->status)
		a->status = scan_on(img, s);
	if (!a->status && s->count > 1) {
		if (img->target != AVIF_OUT)
			a->status = frames_arrived(a);
		else if (a->source || (a->source = new_source(img, s->restores))) {
			a->source->src = img->src;
			a->source->len = img->len;
		}
		else
			a->status = 413;
	}
	const uint32_t words[] = { a->status, s->count, s->sum.pixels, s->sum.results, s->trailer, s->plays, img->part.w, img->part.h, img->width, img->height };
	memcpy(meta, words, sizeof(words));
	return a->source;
}

/* All bytes are there. Returns the file, or NULL if only a look at the whole source can tell the result. */
EMSCRIPTEN_KEEPALIVE
const Output *
gif_finish(GifArrival *a)
{
	if (a->status || !a->begun || !a->d.scan.trailer || a->d.index != a->d.scan.count)
		return NULL;
	if (finish_gif(&a->img, &a->d, &a->out))
		return NULL;
	a->frames = a->img.frames;
	return &a->out;
}

/* Begin again with the same bytes, but other options */
EMSCRIPTEN_KEEPALIVE
void
gif_turns(GifArrival *a, int both, int ways)
{
	const Image old = a->img;
	gif_close(a->source);
	a->source = NULL;
	close_gif(&old, &a->d);
	a->begun = 0;
	a->img = image_of(old.bound_w, old.bound_h, old.place_x, old.place_y, both, ways);
	a->img.src = old.src;
	a->img.len = old.len;
	a->status = configuration(&a->config, both, ways, a->img.lossless);
	a->d = (GifProgress) { 0 };
}

EMSCRIPTEN_KEEPALIVE
void
gif_arrival_free(GifArrival *a)
{
	gif_close(a->source);
	a->img.frame = NULL;
	close_gif(&a->img, &a->d);
	output_clear(&a->out);
	free(a->img.src);
	free(a);
}

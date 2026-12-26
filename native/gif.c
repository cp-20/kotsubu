/* Decode one composited GIF canvas at a time. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "gif-planes.h"
/* For the promises in codec.h */
#define PALETTE_VARIABLES , PLANES_VARIABLES SCAN_VARIABLES
#include "bytes.h"
#include "contracts.h"

/* What the proofs compare a scan with. The compiler sees nothing of it. */
#ifdef CBMC
#include "proofs/memory/gif.h"
#define SCAN_VARIABLES , whole(&walk)
#else
#define walk_file(data, size) ((void) 0)
#define walk_scan(data, size) ((void) 0)
#define walk_block(data, size) ((void) 0)
#define walk_end_image(data, size) ((void) 0)
#define walk_end_extension(label, data, size) ((void) 0)
#define walk_part(data, size) ((void) 0)
#endif

#include "codec.h"
#include <emscripten/emscripten.h>
#include "complete/flow.h"
#include "frame-sum.h"
#include "gif-reader.h"
#include "shrink.h"
#include "webp.h"

/* The reader never sees an incomplete frame. */
typedef struct {
	size_t pos, start;         /* of the current block */
	unsigned count;            /* complete frames */
	unsigned plays;
	int restores;              /* Does the canvas from before a frame come back? */
	int block, trailer;
	int pictures;              /* Does every frame count as a whole, for an AVIF file? */
	int gone;                  /* what happens to the next frame */
	FrameSum sum;
} GifScan;

/* In promises: the file of a picture, and where a scan can be in it. The file
 * grows, so nothing is said about its end. */
#define GIF_FILE(img) ((img)->len <= GIF_LARGEST && object((img)->src, (img)->len))
#define SCAN(s) ((s)->pos <= GIF_LARGEST + 2048 && (s)->count <= MOST_FRAMES && (!(s)->block || (s)->start < (s)->pos) && \
	((s)->block != 0x2c || (s)->count < MOST_FRAMES) && (!(s)->pos || SUM_RIGHT(&(s)->sum)))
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
/* Between two calls */
#define SCANNED(s) ((s)->pos == 0 ? !(s)->block && !(s)->count && !(s)->trailer : (s)->trailer ? SCAN_ENDED(s) : SCAN_STANDS(s))

#define SOURCE(img) ((img)->source_w >= 1 && (img)->source_w <= MOST_SAMPLES && (img)->source_h >= 1 && (img)->source_h <= MOST_SAMPLES && SIDES(img))
/* After its start, a scan counts for the canvas of this picture. */
#define SCAN_OF(img, s) (SOURCE(img) && (s)->sum.w == (img)->source_w && (s)->sum.h == (img)->source_h)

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

/* Go on behind the data of the current block. Returns 0 if it isn't complete. */
static int
scan_data(const Image *img, GifScan *s)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(s, sizeof(GifScan)) && SCAN(s))
	needs(s->block && s->pos < img->len && SCAN_STANDS(s) && WALK_FILE(img->src, img->len))
	writes(*s SCAN_VARIABLES)
	gives(WALK_FILE(img->src, img->len))
	gives(SCAN(s) && s->pos > before(s->pos) && s->trailer == before(s->trailer) && SCAN_STANDS(s))
	gives(s->sum.w == before(s->sum.w) && s->sum.h == before(s->sum.h))
	gives(returned ? !s->block : s->pos >= img->len)
)
{
	const uint8_t *const p = img->src;
	const size_t n = img->len;
	size_t i = s->pos;
	while (i < n && p[i])
	LOOP(
		writes(i, walk.status, walk.at, walk.images)
		keeps(i >= entered(i) && i <= n + 255 && walk.status == entered(walk.status))
		keeps(SCAN_LOST || (walk.at == i && walk.images == entered(walk.images) && walk.plays == entered(walk.plays)))
		lessens(n + 256 - i)
	)
	{
		walk_part(p, n);
		i += p[i] + 1;
	}
	/* A block without an end is read again from its last part. */
	s->pos = i;
	if (i >= n)
		return 0;
	if (s->block == 0x2c) {
		s->count++;
		walk_end_image(p, n);
	}
	else {
		scan_plays(p, n, s);
		const int disposal = gif_disposal(p + s->start + 1, i - s->start - 1);
		s->restores |= disposal == GIF_RESTORES;
		if (disposal != GIF_SAYS_NOTHING)
			s->gone = disposal != GIF_STAYS;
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
	needs(!s->block && !s->trailer && s->pos >= 1 && s->pos < img->len && SCAN_OF(img, s) && SCAN_STANDS(s) && WALK_FILE(img->src, img->len))
	writes(*s SCAN_VARIABLES)
	gives(WALK_FILE(img->src, img->len))
	gives(SCAN(s) && SCAN_OF(img, s) && returned >= -1 && s->count == before(s->count) && s->pos >= before(s->pos))
	gives(s->trailer ? returned != -1 && SCAN_ENDED(s) : SCAN_STANDS(s))
	gives(returned != -1 || (s->block && s->pos > before(s->pos)))
	gives(returned != 0 || s->trailer || SCAN_SHORT(img, s))
	gives(returned <= 0 || returned == 413 || SCAN_FAILS(img, s))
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
		/* An image without pixels only takes its time. It counts like one pixel. */
		if (rect_empty(r))
			count_frame(&s->sum, (Rect) { 0, 0, 1, 1 }, 0);
		else
			count_frame(&s->sum, r, s->gone);
		s->gone = 0;
		if (s->pictures ? !acceptable_pictures(s->count + 1, s->sum.w, s->sum.h, img->width, img->height) :
				!acceptable_frames(s->count + 1, s->sum.pixels, s->sum.results))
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
		walk_block(p, n);
		return s->count ? 0 : p[i - 1] == 0x3b ? 415 : 422;
	}
	walk_block(p, n);
	s->block = p[s->pos];
	s->start = s->pos;
	s->pos = i;
	return -1;
}

static int
scan_gif(Image *img, GifScan *s)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(s, sizeof(GifScan)) && SCAN(s))
	needs(SCANNED(s) && (s->pos == 0 || SCAN_OF(img, s)))
	writes(*s, img->source_w, img->source_h, img->width, img->height, img->resized SCAN_VARIABLES)
	gives(SCAN(s) && (returned || (SCAN_OF(img, s) && s->pos != 0)))
	gives(SCANNED(s) && (s->pos == 0 || SCAN_OF(img, s)) && WALK_FILE(img->src, img->len))
	gives(returned || before(s->pos) || img->transpose || (img->source_w == (int) WALK_TWO(img->src, img->len, 6) && img->source_h == (int) WALK_TWO(img->src, img->len, 8)))
	gives(returned || s->trailer || SCAN_SHORT(img, s))
	gives(returned == 0 || returned == 413 || img->len < 13 || SCAN_FAILS(img, s) ||
		(before(s->pos) == 0 && (WALK_TWO(img->src, img->len, 6) == 0 || WALK_TWO(img->src, img->len, 8) == 0)))
	gives(before(s->pos) == 0 || (s->pos != 0 && img->source_w == before(img->source_w) && img->source_h == before(img->source_h) &&
		img->width == before(img->width) && img->height == before(img->height)))
)
{
	const uint8_t *const p = img->src;
	const size_t n = img->len;
	walk_file(p, n);
	if (n < 13)
		return 422;
	if (!s->pos) {
		const int status = dimensions(img, little16(p + 6), little16(p + 8));
		if (status)
			return status;
		s->pos = 13;
		s->plays = 1;
		s->sum = (FrameSum) { .w = img->source_w, .h = img->source_h, .out_w = img->width, .out_h = img->height };
		walk_scan(p, n);
		if (p[10] & 128)
			s->pos += 6u << (p[10] & 7);
	}
	while (s->pos < n && !s->trailer)
	LOOP(
		writes(*s SCAN_VARIABLES)
		keeps(SCAN(s) && s->pos > 0 && SCAN_OF(img, s) && SCANNED(s) && WALK_FILE(p, n))
		lessens(2 * (GIF_LARGEST + 4096 - s->pos) + !s->block)
	)
	{
		if (!s->block) {
			const int status = scan_header(img, s);
			if (status >= 0)
				return status;
			continue;
		}
		if (!scan_data(img, s))
			return 0;
	}
	return 0;
}

/* Choose once from the composited first frame. Every output format must
 * resize the same input with the same kernel throughout the animation. */
enum { RUNS = 40 };
static enum Kernel
gif_kernel(const uint8_t *canvas, size_t pixels)
PROMISE(needs(pixels <= 1 << 26 && object(canvas, 4 * pixels)) writes())
{
	return has_runs(canvas, pixels, RUNS) ? KERNEL_GRID : KERNEL_AREA;
}

/* The same for a canvas of indices */
static int
indices_have_runs(const Gif *g)
PROMISE(
	needs(GIF(g) && g->kind == GIF_INDICES && object(g->canvas, g->count))
	writes()
	gives(returned == 0 || returned == 1)
)
{
	unsigned matches = 0;
	for (unsigned i = 0; g->count > 1 && i < RUN_PLACES; i++)
	LOOP(writes(i, matches) keeps(i <= RUN_PLACES && matches <= i) lessens(RUN_PLACES - i))
	{
		const uint8_t *const at = g->canvas + run_place(g->count, i);
		matches += g->known[at[0]] == g->known[at[1]];
	}
	return matches * 100 >= RUNS * RUN_PLACES;
}

/* An animation. Its canvas becomes a frame of the movie as it is, through one
 * of the reductions, or as the frame of the picture. */
typedef struct {
	GifScan scan;
	Gif *gif;
	unsigned index;            /* of the next frame */
	Shrink *shrink;
	int video;                 /* are there planes instead of it? All frames are opaque. */
	Planes *planes;
	int pixels;                /* don't try this */
	uint8_t *frame;            /* what `shrink` makes of the canvas */
	int begun;                 /* is there a movie? */
	Movie *movie;
} GifProgress;
#ifdef CBMC
const size_t gif_decoder_bytes = sizeof(GifProgress);
#endif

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
	say((d)->shrink != NULL ? SHRUNK((d)->frame, img) : missing((d)->frame)) \
	say((d)->video ? PLANES_THEN((d)->planes, (img)->source_w, (img)->source_h, img) : missing((d)->planes)) PLANES_REST(say, (d)->planes) \
	say((d)->begun ? MOVIE((d)->movie) : missing((d)->movie)) \
	say(SCAN(&(d)->scan) && SCANNED(&(d)->scan) && ((d)->scan.pos == 0 ? (d)->gif == NULL : SCAN_OF(img, &(d)->scan))) \
	say((d)->gif != NULL || ((d)->index == 0 && (d)->shrink == NULL && !(d)->video && !(d)->begun)) \
	say((d)->index == 0 || (d)->gif->canvas_room) \
	say(!(d)->video || (d)->shrink == NULL) \
	say(!(d)->begun || (d)->video || (d)->shrink != NULL || ((img)->width == (img)->source_w && (img)->height == (img)->source_h))

/* Loops and other callers can't say all of this. The functions that work on an
 * animation have two parts. First, this one tells the proof what the last call
 * has left behind. In the end, check_progress() proves the same again. Between
 * them, others only read the numbers.
 * Proof: trusted */
static inline void
open_progress(const Image *img, GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	writes(pointer(d->gif), pointer(d->shrink), pointer(d->frame), pointer(d->planes), pointer(d->movie) SCAN_VARIABLES)
	PROGRESS(gives, img, d)
)
{
	(void) img, (void) d;
}

static inline void
check_progress(const Image *img, const GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	PROGRESS(needs, img, d)
	writes()
)
{
	(void) img, (void) d;
}

/* Free everything except for the scan. Then the frames can be read again, with pixels. */
static void
close_gif(const Image *img, GifProgress *d)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)))
	writes(*d, heap SCAN_VARIABLES)
	gives(d->scan.pos == before(d->scan.pos) && d->pixels)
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

/* In promises: what a new frame changes */
#define READS_FRAME(d) (d)->index, pointer((d)->gif), pointer((d)->shrink), pointer((d)->frame), pointer((d)->planes), pointer((d)->movie), heap SCAN_VARIABLES
#define NEW_FRAME(img, d) (d)->video, (d)->begun, pointer((img)->frame), READS_FRAME(d) PALETTE_VARIABLES

/* Each step for a new frame begins like the last one ended. */
#define NEEDS_PIXELS(img, d) (!(img)->careful || (d)->pixels)
#define PROGRESS_NEEDS(img, d) needs(object(img, sizeof(Image)) && SOURCE(img) && (img)->frame == NULL && object(d, sizeof(GifProgress)) && (d)->scan.pos != 0 && NEEDS_PIXELS(img, d))

static int
read_next(const Image *img, GifProgress *d, GifFrame *frame)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(GIF_FILE(img) && object(frame, sizeof(GifFrame)) && d->index < d->scan.count)
	writes(READS_FRAME(d), *frame)
	gives(returned || (d->index == before(d->index) + 1 && IN_CANVAS(frame->changed, img->source_w, img->source_h)))
)
{
	const int w = img->source_w, h = img->source_h;
	int status = 0;
	open_progress(img, d);
	if (!d->gif) {
		(void) product(h, w);
		d->gif = gif_new(img->src, img->len, w, h, d->pixels ? GIF_BGRA : GIF_VIDEO);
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
)
{
	const int w = img->source_w, h = img->source_h;
	int status = 0;
	open_progress(img, d);
	const Gif *const g = d->gif;
	if (g->kind != GIF_COLORS && !d->shrink && !d->video) {
		d->planes = planes_new(w, h, img->width, img->height,
			g->kind == GIF_INDICES ? indices_have_runs(g) : gif_kernel(g->canvas, g->count) == KERNEL_GRID);
		d->video = d->planes != NULL;
		if (d->video)
			planes_slack(d->planes, vp8_step(config->quality));
		status = d->video ? 0 : 413;
	}
	else if (!d->video && !d->shrink && (img->width != w || img->height != h)) {
		Shrink *const s = shrink_new(w, h, img->width, img->height, gif_kernel(g->canvas, g->count) == KERNEL_GRID);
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
		d->movie = movie_new(img, config, 0);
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

/* left is the number of frames from this one to the end, or zero. */
#define ADDS_FRAME(img, d, frame) \
	PROGRESS_NEEDS(img, d) \
	needs(object(frame, sizeof(GifFrame)) && IN_CANVAS((frame)->changed, (img)->source_w, (img)->source_h) && (d)->index > 0 && (d)->begun)

static int
send_planes(const Image *img, GifProgress *d, const GifFrame *frame, unsigned left)
PROMISE(
	ADDS_FRAME(img, d, frame)
	needs(d->video)
	writes(READS_FRAME(d) PALETTE_VARIABLES)
	gives(d->index == before(d->index))
)
{
	open_progress(img, d);
	const Gif *const g = d->gif;
	view_facts(d->planes);
	(void) product(g->height, g->width);
	const Rect changed = planes_update(d->planes, g->canvas, g->kind == GIF_INDICES ? g->words : NULL, frame->changed, g->marks);
	const Vp8Planes canvas = planes_view(d->planes);
	const int status = movie_add_planes(d->movie, img, frame->delay * 10, changed, &canvas, planes_marks(d->planes), left);
	check_progress(img, d);
	return status;
}

static int
send_pixels(Image *img, GifProgress *d, const GifFrame *frame, unsigned left)
PROMISE(
	ADDS_FRAME(img, d, frame)
	needs(!d->video)
	writes(READS_FRAME(d), pointer(img->frame))
	gives(d->index == before(d->index) && missing(img->frame))
)
{
	const unsigned duration = frame->delay * 10;
	const int words = MARK_WORDS(img->source_w);
	int status = 500;
	open_progress(img, d);
	const Gif *const g = d->gif;
	exchanged(img->source_w, img->source_h);
	/* Only a canvas for planes can have another kind. */
	if (g->kind != GIF_COLORS)
		;
	else if (d->shrink) {
		const Rect changed = shrink_update(d->shrink, g->canvas, frame->changed, g->marks, d->frame);
		img->frame = d->frame;
		status = movie_add(d->movie, img, duration, changed, d->shrink->marks, left, (Rect) { 0 });
	}
	else {
		inside(0, frame->changed.y + frame->changed.h, img->source_h, words);
		const Rect changed = marked_rect(g->marks, words, frame->changed);
		/* Without a reduction, the result is the canvas itself. */
		img->frame = g->canvas;
		status = movie_add(d->movie, img, duration, changed, g->marks, left, (Rect) { 0 });
	}
	img->frame = NULL;
	check_progress(img, d);
	return status;
}

/* Add all complete frames. all is the number of frames in the file, or zero
 * if it is not known yet. */
static int
add_frames(Image *img, GifProgress *d, const Settings *config, unsigned all)
PROMISE(
	PROGRESS_NEEDS(img, d)
	needs(GIF_FILE(img) && object(config, sizeof(Settings)))
	writes(NEW_FRAME(img, d))
	gives(missing(img->frame))
)
{
	while (d->index < d->scan.count)
	LOOP(writes(NEW_FRAME(img, d)) keeps(img->frame == NULL) lessens(d->scan.count - d->index))
	{
		const unsigned left = all ? all - d->index : 0;
		GifFrame frame;
		int status = read_next(img, d, &frame);
		if (!status && !d->begun)
			status = begin_movie(img, d, config);
		if (!status)
			status = d->video ? send_planes(img, d, &frame, left) : send_pixels(img, d, &frame, left);
		if (status)
			return status;
	}
	return 0;
}

static int
finish_gif(const Image *img, GifProgress *d, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && object(d, sizeof(GifProgress)) && object(out, sizeof(Output)))
	writes(pointer(d->gif), pointer(d->shrink), pointer(d->frame), pointer(d->planes), pointer(d->movie), *out, heap SCAN_VARIABLES)
)
{
	open_progress(img, d);
	const int status = d->begun ? movie_finish(d->movie, d->scan.plays, out) : 422;
	check_progress(img, d);
	return status;
}

/* Whether frames can be lossless, or have to be possible with little memory */
static int
needs_pixels(const Image *img, const Settings *config)
{
	return img->careful || img->target == PNG_OUT || config->lossless || config->quality >= 90;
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
	needs(FILTER(f) && f->w == g->width && FILTER_RESULT(f, frame))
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
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && SOURCE(img) && img->frame == NULL && img->filter == NULL && img->scratch == NULL)
	writes(img->kernel, img->width, img->height, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap)
	gives(ANY_FILTER(img->filter))
	gives(img->scratch == NULL || object(img->scratch, 1))
	gives(returned ? img->frame == NULL || object(img->frame, 1) : FRAME(img))
)
{
	const int w = img->source_w, h = img->source_h;
	(void) product(h, w);
	Gif *const g = gif_new(img->src, img->len, w, h, GIF_BGRA);
	if (!g)
		return 413;
	int status = gif_read_rows(g, img->src, img->len);
	if (!status && gif_colors(g) <= 32)
		img->kernel = KERNEL_AREA;
	if (!status)
		status = prepare(img, w, h, 1, 1);
	if (!status && img->filter && !(img->scratch = malloc(4 * product(ROWS, w))))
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

void
drop_gif(Flow *f)
{
	close_gif(&f->image, f->gif);
	free(f->gif);
	f->gif = NULL;
}

/* Look for the frames that are complete by now. */
static int
find_frames(Image *img, GifProgress *d, const Settings *config)
PROMISE(
	needs(object(img, sizeof(Image)) && GIF_FILE(img) && object(d, sizeof(GifProgress)) && object(config, sizeof(Settings)))
	writes(d->scan, d->pixels, READS_FRAME(d), img->source_w, img->source_h, img->width, img->height, img->resized)
	gives(returned || (SOURCE(img) && d->scan.pos != 0 && NEEDS_PIXELS(img, d)))
)
{
	open_progress(img, d);
	const int status = scan_gif(img, &d->scan);
	d->pixels = needs_pixels(img, config);
	check_progress(img, d);
	return status;
}

int
push_gif(Flow *f)
{
	Image *img = &f->image;
	if (!f->gif) {
		if (!(f->gif = calloc(1, sizeof(GifProgress))))
			return 413;
		check_progress(img, f->gif);
	}
	GifProgress *const d = f->gif;
	int status = find_frames(img, d, &f->config);
	if (status)
		return status;
	/* Large compositing canvases belong on the synchronous path. The
	 * first frame's resize kernel depends on whether frame two exists. */
	if (img->source_w * img->source_h > (1 << 20))
		return 415;
	const unsigned count = d->scan.count;
	if (!d->scan.trailer && (count < 2 || count == d->index))
		return 0;
	img->frames = count;
	img->animated = count > 1;
	if (img->animated) {
		/* Total length and frame count are unknown until EOF. Never
		 * prune based on a Content-Length hint or a partial prefix. */
		status = add_frames(img, d, &f->config, 0);
		if (!status && d->scan.trailer)
			status = finish_gif(img, d, &f->movie);
	}
	else
		status = still_frame(img);
	f->rows = count;
	f->ready = d->scan.trailer && !status;
	return status;
}

/* A complete file. */
static int
open_gif(Image *img, GifScan *scan)
{
	int status = scan_gif(img, scan);
	return status || scan->trailer ? status : 422;
}

/* A pull decoder for writers other than WebP. The current canvas remains
 * owned by the decoder and is invalidated by the next read. After a failure,
 * the first word for the caller is the status. */
typedef struct {
	const uint8_t *src;
	size_t len;
	Gif *gif;
	unsigned index;
} GifSource;

/* In promises: src/engine/sequence.mjs keeps the file until gif_close(). */
#define HAS_COLORS(g) ((g)->pixels == GIF_RGBA && (g)->kind == GIF_COLORS)

EMSCRIPTEN_KEEPALIVE
GifSource *
gif_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
PROMISE(
	needs(len <= 1 << 30 && object(src, len) && object(meta, 4 * sizeof(uint32_t)))
	writes(bytes(meta, 4 * sizeof(uint32_t)), heap SCAN_VARIABLES)
	gives(returned == NULL || (object(returned, sizeof(GifSource)) && returned->src == src && returned->len == len && !returned->index))
	gives(returned == NULL || (GIF(returned->gif) && GIF_STATE(returned->gif) && HAS_COLORS(returned->gif)))
)
{
	Image img = { .src = src, .len = len, .bound_w = x, .bound_h = y };
	GifScan scan = { .pictures = 1 };
	if ((meta[0] = open_gif(&img, &scan)))
		return NULL;
	meta[0] = 413;
	GifSource *s = malloc(sizeof(*s));
	if (!s)
		return NULL;
	(void) product(img.source_h, img.source_w);
	*s = (GifSource) { src, len, gif_new(src, len, img.source_w, img.source_h, GIF_RGBA), 0 };
	if (!s->gif || gif_reserve(s->gif, scan.restores)) {
		gif_free(s->gif);
		free(s);
		return NULL;
	}
	meta[0] = img.source_w;
	meta[1] = img.source_h;
	meta[2] = scan.count;
	meta[3] = scan.plays;
	return s;
}

/* The frames can only be read in their order. */
EMSCRIPTEN_KEEPALIVE
const uint8_t *
gif_next(GifSource *s, unsigned index, uint32_t *time)
PROMISE(
	needs(object(s, sizeof(GifSource)) && s->len <= 1 << 30 && object(s->src, s->len) && object(time, 2 * sizeof(uint32_t)))
	GIF_NEEDS(s->gif)
	needs(HAS_COLORS(s->gif))
	writes(s->index, bytes(time, 2 * sizeof(uint32_t)), whole(s->gif), whole(s->gif->indices), heap GIF_VARIABLES)
	writes(IF_ANY(s->gif->line); IF_ANY(s->gif->marks); IF_ANY(s->gif->canvas); IF_ANY(s->gif->saved))
	frees(s->gif->canvas, s->gif->saved)
	gives(HAS_COLORS(s->gif))
	gives(returned == NULL || returned == s->gif->canvas)
	GIF_GIVES(s->gif)
)
{
	GifFrame frame;
	if ((time[0] = index != s->index ? 500 : gif_read(s->gif, s->src, s->len, &frame)))
		return NULL;
	time[0] = frame.delay * 10;
	if (!s->index++)
		time[1] = gif_kernel(s->gif->canvas, s->gif->count);
	return s->gif->canvas;
}

EMSCRIPTEN_KEEPALIVE
void
gif_close(GifSource *s)
PROMISE(
	needs(s == NULL || (object(s, sizeof(GifSource)) && object(s->gif, sizeof(Gif))))
	needs(s == NULL || (OWNED(s->gif->indices) && OWNED(s->gif->line) && OWNED(s->gif->marks) && OWNED(s->gif->canvas) && OWNED(s->gif->saved)))
	writes(heap)
	frees(s != NULL: s, s->gif, s->gif->indices, s->gif->line, s->gif->marks, s->gif->canvas, s->gif->saved)
)
{
	if (s)
		gif_free(s->gif);
	free(s);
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
	GifProgress d = { .scan = scan, .pixels = needs_pixels(img, config) };
	check_progress(img, &d);
	status = add_frames(img, &d, config, scan.count);
	if (status == GIF_OTHER && !d.pixels) {
		/* A later frame has transparent pixels. */
		close_gif(img, &d);
		status = add_frames(img, &d, config, scan.count);
	}
	if (!status)
		status = finish_gif(img, &d, out);
	close_gif(img, &d);
	return status;
}

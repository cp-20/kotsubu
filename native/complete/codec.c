/* Entry points of the module that both bundles share. The AVIF and HEIC codecs
 * are modules of their own.
 *
 * JavaScript has nothing but blocks from malloc() and handles from here. Blocks have the
 * size that it passes, and it uses a handle only until the function that frees it. All else
 * is checked here, so calls can come in any order, also after a failure. */

#ifdef CBMC
#include "../proofs/memory/save-profile.h"
#endif
#include "../animation.h"
#include "../areas.h"
#include "../bytes.h"
#include "../careful.h"
#include "../codec.h"
#include "../jpeg-reader.h"
#include "../jpeg-writer.h"
#include "../planned.h"
#include "../png-reader.h"
#include "../png-writer.h"
#include "../shrink.h"
#include "../svg/picture.h"
#include "../svg/svg.h"
#include "../webp.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>
#include <string.h>

/* ---- Results ---- */

/* The last conversion, until free_output() */
typedef struct {
	int status;
	int w, h, source_w, source_h, frames, general;
	Output out;
	/* Only for SVG files: the cleaned file, and whether it is the same as the
	 * source */
	char *vector;
	size_t length;
	int safe;
} Result;
_Static_assert(sizeof(Result) == 52, "Update core.mjs when changing the wasm32 result ABI");
static Result last;

/* One conversion owns the result until free_output(). No failed
 * attempt has any pieces to hand to the next caller. */
#define NO_OUTPUT(o) (!(o)->first && !(o)->last && !(o)->size)
#define CURRENT_RESULT (!last.status || NO_OUTPUT(&last.out))

EMSCRIPTEN_KEEPALIVE
void
free_output(void)
PROMISE(
	needs(ANY_BLOCK(last.vector))
	writes(last.out, pointer(last.vector), heap)
	frees(last.vector)
	gives(missing(last.vector) && NO_OUTPUT(&last.out))
)
{
	output_clear(&last.out);
	free(last.vector);
	last.vector = NULL;
}

#ifdef CBMC
#define profile_is_srgb(...) CHECK_PROFILE(__VA_ARGS__)
#endif
int
save_profile(Image *img, const uint8_t *p, size_t n)
{
	only_proof(begin_profile_check();)
	/* Only RGB profiles describe the decoded BGRA frame. Never attach
	 * a gray or CMYK profile to an RGB result. Bound opaque metadata.
	 * The count at byte 128 is followed by 12 bytes for each tag (ICC.1, 7.3). */
	if (n < 132 || n > MOST_PROFILE || big32(p + 16) != 0x52474220 || /* "RGB " */
		big32(p + 36) != 0x61637370 || /* "acsp" */ big32(p) != n || (p[8] > 3 && n & 3) ||
		big32(p + 128) > (n - 132) / 12 || img->profile.size)
		return 0;
	/* Everybody shows a picture without a profile like this. */
	if (profile_is_srgb(p, n))
		return 0;
	uint8_t *const copy = malloc(planned(n, PLAN_PROFILE));
	if (!copy)
		return 413;
	img->profile = (Profile) { memcpy(copy, p, n), n };
	return 0;
}
#ifdef CBMC
#undef profile_is_srgb
#endif

/* ---- Writing ---- */

static void
swap_rb(uint8_t *pixels, size_t length)
PROMISE(
	needs(length % 4 == 0 && length <= 1 << 28 && object(pixels, length))
	writes(whole(pixels))
)
{
	for (size_t i = 0; i < length; i += 4)
	LOOP(writes(i, whole(pixels)) keeps(i % 4 == 0 && i <= length) lessens(length - i))
	{
		uint8_t t = pixels[i];
		pixels[i] = pixels[i + 2];
		pixels[i + 2] = t;
	}
}

/* RGBA pixels without anything else */
static int
write_pixels(Image *img, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(out, sizeof(Output)))
	writes(pointer(img->frame), whole(img->frame), *out, heap)
	frees(img->frame)
	gives(missing(img->frame))
)
{
	const size_t size = picture_size(img->width, img->height);
	uint8_t *const pixels = img->frame;
	swap_rb(pixels, size);
	img->frame = NULL;
	return output_take(out, pixels, size) ? 0 : 413;
}

static int
write_png(const Image *img, enum Effort effort, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(out, sizeof(Output)))
	needs(PROFILE(img->profile))
	writes(*out, heap)
)
{
	const PngPicture p = { img->frame, img->width, img->height, img->profile.bytes, img->profile.size, effort };
	exchanged(p.w, p.h);
	return png_write(&p, out) ? 0 : 413;
}

/* The size of planes in the way of jpeg-writer.h. This is a fact for proofs. Proof: products */
static inline void
planes_have_quarters(int w, int h)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	writes()
	gives(PRODUCT(ROUND16(h) / 2, ROUND16(w) / 2) <= 1 << 24)
	gives(PRODUCT(ROUND16(h), ROUND16(w)) == 4 * PRODUCT(ROUND16(h) / 2, ROUND16(w) / 2))
)
{
	(void) w, (void) h;
}

/* Whether a JPEG file gets one color for 2 × 2 pixels */
#define HALVED(img, config) ((img)->shares || !WANTS_FINE((config)->quality, (config)->colors))
/* In promises: the planes for a JPEG file with these settings */
#define PLANES_FIT(img, config) ((img)->planes == NULL || !(img)->whole_colors == HALVED(img, config))
static int
write_jpeg(const Image *img, const Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && object(config, sizeof(Settings)) && RESULT(img) && config->quality >= 1 && config->quality <= 100 && PLANES_FIT(img, config))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(*out, heap; IF_ANY(img->frame))
)
{
	const int w = img->width, h = img->height;
	const JpegSettings settings = {
		.width = w, .height = h, .quality = config->quality,
		.halved = HALVED(img, config), .effort = config->effort,
		.progressive = img->target == JPEG_OUT, .careful = img->careful,
		.profile = img->profile.bytes, .profile_size = img->profile.size,
	};
	if (img->planes) {
		planes_have_quarters(w, h);
		return jpeg_write_planes(&settings, img->planes, out) ? 0 : 413;
	}
	(void) picture_size(w, h);
	adds_up(h - 1, 1, h, 4 * w);
	(void) product(1, 4 * w);
	return jpeg_write(&settings, img->frame, out) ? 0 : 413;
}

/* Write a picture that is complete. What it was made of is free before that. */
static int
encode_still(Image *img, Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(SOURCE_BLOCKS(img))
	needs(ANY_RESULT(img))
	needs(img->target == WEBP_OUT ? !img->whole_colors : PLANES_FIT(img, config))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(pointer(img->src), pointer(img->scratch), pointer(img->filter), pointer(img->frame), pointer(img->planes), img->effort, img->smooth, *config, *out, heap;
		IF_ANY(img->frame))
	frees(img->src, img->scratch, img->frame, img->planes; FILTER_MEMORY(img->filter))
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter))
	gives(given_up(img->planes))
	gives(before(img->frame) == NULL ? ANY_BLOCK(img->frame) : given_up(img->frame))
)
{
	free_source(img);
	/* encode_webp() can have to make a frame from planes first. */
	if (img->target != WEBP_OUT)
		writing_starts();
	/* The readers make planes only for the formats that take them. */
	if (!img->frame && (!img->planes || img->target == PNG_OUT || img->target == RGBA_OUT))
		return 500;
	switch (img->target) {
	case WEBP_OUT:
		return encode_webp(config, img, out);
	case RGBA_OUT:
		return write_pixels(img, out);
	case PNG_OUT:
		return write_png(img, config->effort, out);
	default:
		return write_jpeg(img, config, out);
	}
}

static int
configuration(Settings *config, int quality, int ways, int lossless)
{
	*config = (Settings) { quality, lossless, EFFORT_IN(ways), COLORS_IN(ways), LOSSLESS_IN(ways) };
	return quality < 1 || quality > 100 || !WAYS_KNOWN(ways) ? 400 : 0;
}

/* In frees(): everything that a picture can have */
#define IMAGE_MEMORY(img) (img)->src, (img)->scratch, (img)->frame, (img)->planes, (img)->profile.bytes; FILTER_MEMORY((img)->filter)

/* Free everything except for the result, which is the last one now. */
static void
finish(Image *img, Output *out, int status)
PROMISE(
	needs(object(img, sizeof(Image)) && SOURCE_BLOCKS(img))
	needs(RESULT_BLOCKS(img))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(pointer(img->src), pointer(img->scratch), pointer(img->filter), pointer(img->frame), pointer(img->planes), img->profile, *out, last, heap)
	frees(IMAGE_MEMORY(img))
	gives(missing(last.vector) && CURRENT_RESULT)
	gives(!status || last.status == status)
	gives(last.w == img->width && last.h == img->height && last.frames == img->frames && last.general == img->general)
	gives(last.source_w == img->source_w && last.source_h == img->source_h)
	gives(last.out.first == out->first && last.out.last == out->last && last.out.size == out->size)
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter) && missing(img->frame) && missing(img->planes))
	gives(missing(img->profile.bytes) && img->profile.size == 0)
)
{
	free_source(img);
	free_frame(img);
	if (!status && img->profile.size && img->target == WEBP_OUT)
		status = add_rgb_profile(&img->profile, img->width, img->height, out);
	profile_free(&img->profile);
	if (status)
		output_clear(out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h,
		img->frames, img->general, .out = *out };
}

/* ---- Reading ---- */

/* RGBA pixels in the place of a file */
static int
read_pixels(Image *img, int w, int h, int orientation, int kernel)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && object(img->src, img->len))
	writes(READS_FILE(img), pointer(img->src), whole(img->src), img->transpose, heap)
	/* The pixels are still in their place, or the resizer had them, or they are the frame. */
	gives(img->src == NULL || (points(img->src, before(img->src)) && returned && RESULT_NONE(img)))
	gives(img->src != NULL || img->scratch == NULL || points(img->scratch, before(img->src)))
	gives(img->src != NULL || img->scratch == NULL || ANY_FILTER(img->filter))
	gives(img->src != NULL || img->scratch == NULL || (returned ? missing(img->frame) : FRAME(img)))
	gives(img->src != NULL || img->scratch != NULL || (!returned && missing(img->filter) && points(img->frame, before(img->src))))
	gives(img->src != NULL || img->scratch != NULL || (SIDES(img) && RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) <= 1 << 26 && 4 * RESULT_PIXELS(img) == img->len))
)
{
	if (orientation < 1 || orientation > 8 || kernel < KERNEL_LANCZOS || kernel > KERNEL_AREA)
		return 400;
	if (kernel != KERNEL_LANCZOS)
		img->kernel = kernel;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	if (img->len != picture_size(w, h))
		return 422;
	(void) product(w, h);
	img->scratch = img->src;
	img->src = NULL;
	swap_rb(img->scratch, img->len);
	return from_pixels(img, w, h, orientation, 1);
}

/* ---- Animations ---- */

/* Animations except for GIF files are uncommon. Accept a stream
 * of composed canvases and never queue the uncompressed animation. */
typedef struct {
	Image img;
	Movie *movie;
	Shrink *shrink;              /* reduces canvases with marks, or NULL */
	int w, h;                    /* of each canvas */
	int index;                   /* of the next one */
	unsigned loops;
} Sequence;

/* In promises: what it has from sequence_open() on. Only the numbers of a filter change. */
#define SHRINK_OF(s) (SHRINK((s)->shrink) && (s)->shrink->w == (s)->w && (s)->shrink->h == (s)->h && \
	(s)->shrink->out_w == (s)->img.width && (s)->shrink->out_h == (s)->img.height)
/* Any reduction that somebody can free, or none */
#define ANY_SHRINK(p) ((p) == NULL || (object(p, sizeof(Shrink)) && SHRINK_OWNED(p)))
/* In frees(): the blocks of a reduction, if there is one */
#define SHRINK_MEMORY(p) (p) != NULL: (p), (p)->rows, (p)->columns, (p)->sums, (p)->marks
#define SEQUENCE(needs, s, when) \
	needs(!(when) || (FRAME(&(s)->img) && (s)->w >= 1 && (s)->w <= MOST_SAMPLES && (s)->h >= 1 && (s)->h <= MOST_SAMPLES && PRODUCT((s)->w, (s)->h) <= 1 << 26)) \
	needs(!(when) || ((s)->img.filter == NULL ? (s)->shrink != NULL || ((s)->w == (s)->img.width && (s)->h == (s)->img.height) : \
		FILTER_OF(&(s)->img) && (s)->img.filter->repeats == NULL && FILTER_SIDES_OF(&(s)->img) && (s)->img.filter->w == (s)->w && (s)->img.filter->h == (s)->h)) \
	needs(!(when) || (s)->shrink == NULL || SHRINK_OF(s)) \
	needs(!(when) || MOVIE((s)->movie)) \
	needs(!(when) || ((s)->index >= 0 && (s)->index <= (s)->img.frames && (s)->img.frames <= MOST_FRAMES))
#define SEQUENCE_CHANGES(s) (s)->index, whole((s)->movie), whole((s)->img.frame), whole(shrink_palette), heap; FILTER_PARTS(1, (s)->img.filter); \
	(s)->shrink != NULL: whole((s)->shrink->marks); (s)->shrink != NULL && (s)->shrink->sums != NULL: whole((s)->shrink->sums)
#define SEQUENCE_STATE(s) ((s)->index >= 0 && (s)->index <= (s)->img.frames && ((s)->img.filter == NULL || FILTER_STATE((s)->img.filter)) && MOVIE_CHECKED((s)->movie))
/* and what it can have at any time */
#define SEQUENCE_BLOCKS(needs, s) \
	needs(ANY_FILTER((s)->img.filter)) \
	needs(ANY_SHRINK((s)->shrink)) \
	needs(RESULT_BLOCKS(&(s)->img)) \
	needs((s)->movie == NULL || MOVIE((s)->movie))

/* Do the frames have few enough pixels? Without an animation, all of them are whole pictures. */
static int
few_frames(const Animation *a, int w, int h, int frames, const Image *img)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && object(img, sizeof(Image)) && SIDES(img))
	needs(a == NULL || (ANIMATION(a) && ANIMATION_NEW(a) && a->w == w && a->h == h))
	writes()
	gives(!returned || (frames >= 1 && frames <= MOST_FRAMES))
)
{
	const int out_w = img->transpose ? img->height : img->width, out_h = img->transpose ? img->width : img->height;
	if (!a)
		return acceptable_pictures(frames, w, h, out_w, out_h);
	FrameSum sum = { .w = w, .h = h, .out_w = out_w, .out_h = out_h };
	if (a->is_png)
		apng_count(a, &sum);
	else
		webp_count(a, &sum);
	return acceptable_frames(frames, sum.pixels, sum.results);
}

/* The frames are those of an animation, or whole pictures that sequence_add() gets. */
static int
sequence_open(Sequence *s, const Settings *config, const Animation *from, int w, int h, int frames, unsigned loops, int orientation)
PROMISE(
	needs(object(s, sizeof(Sequence)) && object(config, sizeof(Settings)))
	needs(from == NULL || (ANIMATION(from) && ANIMATION_NEW(from) && from->w == w && from->h == h))
	needs(RESULT_NONE(&s->img) && s->movie == NULL && s->shrink == NULL && s->index == 0)
	writes(s->w, s->h, s->loops, pointer(s->movie), READS_FILE(&s->img), s->img.transpose, s->img.general, s->img.animated, s->img.frames, heap)
	gives(returned || (s->w == w && s->h == h && s->img.frames == frames && s->index == 0 && s->loops == loops))
	gives(!returned || ANY_FILTER(s->img.filter))
	gives(!returned || ANY_BLOCK(s->img.frame))
	gives(!returned || missing(s->movie))
	SEQUENCE(gives, s, !returned)
)
{
	Image *img = &s->img;
	if (orientation < 1 || orientation > 8)
		return 400;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	if (!few_frames(from, w, h, frames, img))
		return 413;
	img->general = img->animated = 1;
	img->frames = frames;
	/* The plan for animations has no memory for a Lanczos filter. */
	img->kernel = KERNEL_AREA;
	if ((status = prepare(img, w, h, orientation, 1)))
		return status;
	(void) picture_size(w, h);
	s->w = w;
	s->h = h;
	s->loops = loops;
	s->movie = movie_new(img, config);
	return s->movie ? 0 : 413;
}

/* Remove the colors of transparent pixels, which nobody sees, in the rows of this part. */
static void
clear_colors(uint32_t *canvas, int w, int h, Rect part)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && PRODUCT(h, w) <= 1 << 26 && object(canvas, 4 * PRODUCT(h, w)) && IN_CANVAS(part, w, h))
	writes(whole(canvas))
)
{
	const uint32_t start = lines_start(part.y, part.h, h, w), end = start + product(part.h, w);
	for (uint32_t i = start; i < end; i++)
	LOOP(writes(i, whole(canvas)) keeps(i >= start && i <= end) lessens(end - i))
		canvas[i] = canvas[i] >> 24 ? canvas[i] : 0;
}

#ifdef CBMC
/* Compare the duration at the actual writer call, on every path through
 * the filter. A successful frame already advanced the sequence once. */
#define movie_add(m_, img_, ms_, changed_, marks_, loss_) ({ \
	__CPROVER_assert((m_) == s->movie && (ms_) == selected_ms && s->index == next_index, \
		"the movie gets the duration of this frame at its own index"); \
	movie_add(m_, img_, ms_, changed_, marks_, loss_); \
})
#endif

/* Add the next canvas. Only pixels in this part can have changed, and if there are marks, only those with one.
 * Then transparent ones are zero. lossy is the place of a frame that had losses, or empty. */
static int
sequence_add(Sequence *s, uint8_t *bgra, int duration, Rect part, const uint16_t *marks, Rect lossy)
PROMISE(
	needs(object(s, sizeof(Sequence)))
	SEQUENCE(needs, s, 1)
	/* Vectors also read 16 bytes behind a canvas that gets smaller here. */
	needs(object(bgra, 4 * PRODUCT(s->w, s->h) + (s->shrink ? 16 : 0)) && IN_CANVAS(part, s->w, s->h) && IN_CANVAS(lossy, s->w, s->h))
	/* Only canvases with marks get smaller here. */
	needs(marks == NULL ? s->shrink == NULL : CANVAS_MARKS(marks, s->w, s->h))
	writes(whole(bgra), SEQUENCE_CHANGES(s))
	gives(SEQUENCE_STATE(s))
	gives(returned || s->index == before(s->index) + 1)
)
{
	Image *img = &s->img;
	if (s->index >= img->frames || duration < 0 || duration > 0xffffff)
		return 422;
	only_proof(const int selected_ms = duration, next_index = s->index + 1;)
	++s->index;
	if (!movie_remember(s->movie, img))
		return 413;
	exchanged(img->width, img->height);
	if (s->index == 1)
		part = (Rect) { 0, 0, s->w, s->h };
	only_proof(__CPROVER_assert(next_index != 1 || (!part.x && !part.y && part.w == s->w && part.h == s->h),
		"the first submitted frame covers the whole canvas");)
	inside(part.y, part.h, s->h, s->w);
	/* This only compares the canvas with what is on the screen, so it needs no copy. */
	if (marks && !img->filter && !s->shrink && movie_compares(s->movie)) {
		Image now = *img;
		now.frame = bgra;
		return movie_add(s->movie, &now, duration, part, marks, lossy);
	}
	if (marks && s->shrink) {
		const Rect new = shrink_update(s->shrink, bgra, NULL, part, marks, img->frame);
		return movie_add(s->movie, img, duration, new, movie_compares(s->movie) ? s->shrink->marks : NULL, (Rect) { 0 });
	}
	/* The others remove these colors anyway. */
	if (img->filter && !img->resized && !marks) {
		exchanged(s->w, s->h);
		clear_colors((uint32_t *) bgra, s->w, s->h, part);
	}
	const Rect changed = img->filter ? resize_update(img->filter, bgra, part, img->frame)
		: copy_update(bgra, img->width, part, img->frame);
	/* Nothing is left of its squares if the pixels get resized or turned. */
	return movie_add(s->movie, img, duration, changed, NULL, img->filter ? (Rect) { 0 } : lossy);
}

#ifdef CBMC
#undef movie_add
#endif

static int
sequence_finish(Sequence *s, Output *out)
PROMISE(
	needs(object(s, sizeof(Sequence)) && MOVIE(s->movie) && object(out, sizeof(Output)))
	writes(whole(s->movie), *out, heap)
	gives(MOVIE_CHECKED(s->movie))
	gives(s->index == s->img.frames || returned == 422)
)
{
	if (s->index != s->img.frames)
		return 422;
	return movie_finish(s->movie, s->loops, out);
}

static void
sequence_close(Sequence *s)
PROMISE(
	needs(object(s, sizeof(Sequence)))
	SEQUENCE_BLOCKS(needs, s)
	writes(pointer(s->img.filter), pointer(s->shrink), pointer(s->img.frame), pointer(s->img.planes), pointer(s->movie), heap; s->movie != NULL: whole(s->movie))
	frees(s->img.frame, s->img.planes, s->movie; FILTER_MEMORY(s->img.filter); SHRINK_MEMORY(s->shrink))
	gives(missing(s->img.filter) && missing(s->img.frame) && missing(s->img.planes) && missing(s->movie))
)
{
	shrink_free(s->shrink);
	s->shrink = NULL;
	resize_free(s->img.filter);
	s->img.filter = NULL;
	free_frame(&s->img);
	movie_free(s->movie);
	s->movie = NULL;
}

static int
animation_open(Animation *a, const uint8_t *src, size_t len, int rgba)
PROMISE(
	needs(object(a, sizeof(Animation)) && len <= 1 << 28 && object(src, len))
	writes(*a, heap)
	ANIMATION_OPENED(a, src, len, rgba)
)
{
	return len && src[0] == 0x89 ? apng_open(a, src, len, rgba) : webp_open(a, src, len, rgba);
}

static int
animation_next(Animation *a, int *duration)
PROMISE(
	needs(ANIMATION(a) && object(duration, sizeof(int)))
	/* first_frame starts at zero, add_frames has marks and movie_next draws RGBA. */
	needs(a->is_png || a->index == 0 || a->marks || a->rgba)
	writes(*duration, heap, ANIMATION_CHANGES(a))
	gives(ANIMATION_STATE(a))
	gives(returned || (a->index == before(a->index) + 1 && *duration >= 0 && *duration <= 0xffffff))
)
{
	return a->is_png ? apng_next(a, duration) : webp_next(a, duration);
}

/* The first frame like a still picture. Its pixels don't belong to the animation then. */
static int
first_frame(Animation *a, Image *img)
{
	img->transpose = a->orientation >= 5;
	img->general = 1;
	const uint32_t most = a->webp.again;
	int duration, status = dimensions(img, a->w, a->h);
	if (!status)
		status = animation_next(a, &duration);
	img->again = most - a->webp.again;
	if (status)
		return status;
	exchanged(a->w, a->h);
	(void) product(a->w, a->h);
	img->scratch = (uint8_t *) a->canvas;
	a->canvas = NULL;
	return from_pixels(img, a->w, a->h, a->orientation, 1);
}

/* Its proofs are for one of both after the other, see "cases" in prove.mjs. */
#ifdef FOR_MARKS
#define HAS_MARKS(marked) FOR_MARKS
#else
#define HAS_MARKS(marked) (marked)
#endif
/* Reduce only what has marks, or everything that a frame covers. The first way doesn't know pixels that are neither opaque nor transparent.
 * There is only memory for one of them.
 * Proof: cases FOR_MARKS; separate; parts 3 */
static int
reduce_marks(Sequence *s, const Animation *a, int marked)
PROMISE(
	needs(object(s, sizeof(Sequence)) && object(a, sizeof(Animation)) && SIDES(&s->img) && !marked == !HAS_MARKS(marked))
	needs(ANY_FILTER(s->img.filter) && ANY_SHRINK(s->shrink))
	writes(pointer(s->img.filter), pointer(s->shrink), heap)
	frees(SHRINK_MEMORY(s->shrink); FILTER_MEMORY(s->img.filter))
	gives(HAS_MARKS(marked) ? missing(s->img.filter) : missing(s->shrink))
	gives(!HAS_MARKS(marked) || (returned ? missing(s->shrink) : SHRINK(s->shrink) && s->shrink->w == a->w && s->shrink->h == a->h &&
		s->shrink->out_w == s->img.width && s->shrink->out_h == s->img.height))
	gives(HAS_MARKS(marked) || (returned ? missing(s->img.filter) : FILTER(s->img.filter) && s->img.filter->w == a->w && s->img.filter->h == a->h &&
		s->img.filter->out_w == s->img.width && s->img.filter->out_h == s->img.height && s->img.filter->orientation == 1 && missing(s->img.filter->repeats)))
)
{
	Image *const img = &s->img;
	resize_free(img->filter);
	shrink_free(s->shrink);
	img->filter = NULL;
	s->shrink = NULL;
	if (marked)
		s->shrink = shrink_new(a->w, a->h, img->width, img->height);
	else
		img->filter = resize_new(a->w, a->h, img->width, img->height, 1, 1, 0, 0, img->kernel);
	return s->shrink || img->filter ? 0 : 413;
}

#ifdef CBMC
/* If a frame makes the fast filter stop, its canvas and duration must be
 * forwarded once the general filter is ready, before reading another. */
#define sequence_add(s_, pixels_, ms_, part_, marks_, loss_) ({ \
	__CPROVER_assert((s_) == s && (pixels_) == (uint8_t *) a->canvas && (ms_) == *drawn_ms && s->index + 1 == a->index, \
		"the next submission is exactly the frame just drawn"); \
	sequence_add(s_, pixels_, ms_, part_, marks_, loss_); \
})
#endif

/* Draw frames, and append them to the movie: up to the end, or up to one with pixels that shrink_update() doesn't know. That one is only drawn, and
 * `duration` and `part` are about it. Proof: separate */
static int
add_frames(Sequence *s, Animation *a, int *duration, Rect *part only_proof(, int *drawn_ms))
PROMISE(
	needs(ANIMATION(a) && a->marks && object(s, sizeof(Sequence)) && s->w == a->w && s->h == a->h)
	needs(object(duration, sizeof(int)) && object(part, sizeof(Rect)))
	needs(object(drawn_ms, sizeof(int)) && a->index == s->index && a->frames == s->img.frames)
	SEQUENCE(needs, s, 1)
	writes(*duration, *part, *drawn_ms, SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
	gives(ANIMATION_STATE(a) && SEQUENCE_STATE(s))
	gives(returned || (s->index == s->img.frames ? a->index == s->index :
		s->shrink && IN_CANVAS(*part, s->w, s->h) && a->index == s->index + 1 && *duration == *drawn_ms))
)
{
	int status = 0;
	exchanged(a->w, a->h);
	while (!status && s->index < s->img.frames)
	LOOP(
		writes(status, *duration, *part, *drawn_ms, SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
		keeps(ANIMATION_STATE(a) && SEQUENCE_STATE(s))
		keeps(status || a->index == s->index)
		lessens(status ? 0 : s->img.frames - s->index + 1)
	)
	{
		/* The old rectangle can be cleared or restored before the new one is drawn. */
		const Rect old = a->gone ? a->last : (Rect) { 0 };
		status = animation_next(a, duration);
		only_proof(if (!status) *drawn_ms = *duration;)
		*part = rect_join(old, a->last);
		if (!status && s->shrink && a->faint)
			return 0;
		if (!status)
			status = sequence_add(s, (uint8_t *) a->canvas, *duration, *part, a->marks, a->webp.lossy ? a->last : (Rect) { 0 });
	}
	return status;
}

/* Draw all frames, and append them to the movie. This has no promise: the filter can be another one afterwards, and only a proof that sees this code
 * knows which one. */
static int
add_animation(Sequence *s, Animation *a)
{
	int status = 0, duration;
	only_proof(int noted; int *const drawn_ms = &noted;)
	Rect part;
	exchanged(a->w, a->h);
	exchanged(a->h, MARK_WORDS(a->w));
	a->marks = calloc(planned_each(product(a->h, MARK_WORDS(a->w)) + 1, 2, PLAN_GIF_MARKS(a->w, a->h)));
	if (!a->marks)
		return 413;
	if (s->img.filter && a->orientation == 1 && !s->img.pad_x && !s->img.pad_y)
		status = reduce_marks(s, a, 1);
	if (!status)
		status = add_frames(s, a, &duration, &part only_proof(, drawn_ms));
	/* The others need a filter that knows all pixels. */
	if (!status && s->index < s->img.frames) {
		status = reduce_marks(s, a, 0);
		if (!status)
			status = sequence_add(s, (uint8_t *) a->canvas, duration, part, a->marks, a->webp.lossy ? a->last : (Rect) { 0 });
		if (!status)
			status = add_frames(s, a, &duration, &part only_proof(, drawn_ms));
	}
	return status;
}

#ifdef CBMC
#undef sequence_add
#endif

static int
all_frames(Animation *a, Image *img, const Settings *config, Output *out)
PROMISE(
	needs(ANIMATION(a) && ANIMATION_NEW(a) && a->marks == NULL)
	needs(object(img, sizeof(Image)) && RESULT_NONE(img))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(img->width, img->height, img->source_w, img->source_h, img->frames, img->general, img->animated, *out, whole(shrink_palette), heap, pointer(a->marks), ANIMATION_CHANGES(a))
	gives(img->animated && ANY_BLOCK(a->marks))
	gives(returned || (a->index == a->frames && img->frames == a->frames))
)
{
	Sequence s = { .img = *img };
	/* It counts for the size of the result, but still belongs to the animation. */
	s.img.profile = a->profile;
	only_proof(__CPROVER_assert(!s.index && !a->index && s.img.profile.bytes == a->profile.bytes && s.img.profile.size == a->profile.size,
		"the new movie starts at zero and uses the profile of this animation");)
	int status = sequence_open(&s, config, a, a->w, a->h, a->frames, a->plays, a->orientation);
	if (!status)
		status = add_animation(&s, a);
	if (!status)
		status = sequence_finish(&s, out);
	sequence_close(&s);
	img->width = s.img.width;
	img->height = s.img.height;
	img->source_w = s.img.source_w;
	img->source_h = s.img.source_h;
	img->frames = s.img.frames;
	img->general = img->animated = 1;
	return status;
}

/* The reader for stills has found an animation. Forget everything that it has read. */
static void
begin_again(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_BLOCKS(img) && ANY_BLOCK(img->scratch) && ANY_FILTER(img->filter) && PROFILE(img->profile))
	writes(pointer(img->frame), pointer(img->planes), pointer(img->scratch), pointer(img->filter), img->profile, heap)
	frees(img->frame, img->planes, img->scratch, img->profile.bytes; FILTER_MEMORY(img->filter))
	gives(missing(img->frame) && missing(img->planes) && missing(img->scratch) && missing(img->filter))
	gives(missing(img->profile.bytes) && img->profile.size == 0)
)
{
	resize_free(img->filter);
	free(img->scratch);
	img->filter = NULL;
	img->scratch = NULL;
	free_frame(img);
	profile_free(&img->profile);
}

/* Read the only frame of an animated WebP or PNG file, or write all of them. Without
 * settings for a movie, the first one is enough. */
static int
read_animation(Image *img, const Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(config == NULL || (object(config, sizeof(Settings)) && object(out, sizeof(Output))))
	writes(READS_FILE(img), img->transpose, img->general, img->again, img->frames, img->animated, img->profile, heap; config != NULL: *out, whole(shrink_palette))
	gives(config != NULL || img->animated == before(img->animated))
	gives(returned || img->animated ? ANY_BLOCK(img->frame) : FRAME(img))
	gives(ANY_BLOCK(img->scratch))
	gives(ANY_FILTER(img->filter))
	gives(PROFILE(img->profile))
)
{
	Animation a;
	int status = animation_open(&a, img->src, img->len, 0);
	if (!status)
		status = a.frames == 1 || !config ? first_frame(&a, img) :
			img->target != WEBP_OUT && img->target != PNG_OUT ? 409 : all_frames(&a, img, config, out);
	img->profile = a.profile;
	a.profile = (Profile) { 0 };
	animation_close(&a);
	return status;
}

/* ---- Files ---- */

/* c * part / 256, for values from -128 to 127 */
#define PART(c, part) wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(c, 7), wasm_i16x8_splat(part))

/* Planes of colors with half the size have a quarter of the samples. Proof: products */
static inline void
quarter_as_product(uint32_t w, uint32_t h)
PROMISE(needs(w <= 8192 && h <= 8192 && w % 16 == 0 && h % 16 == 0) writes() gives(PRODUCT(h, w) == 4 * PRODUCT(h / 2, w / 2)))
{
	(void) w, (void) h;
}

/* Whether more than 4 % of the planes are colors that no pixel can have, by more than 2 levels.
 * Then the pixels of the file were cut off at 0 or 255 in many places, which its planes don't
 * know. Some of the rows are enough. */
static int
has_strong_colors(const Image *img)
PROMISE(needs(object(img, sizeof(Image)) && PLANES(img)) writes() gives(returned == 0 || returned == 1))
{
	/* WebP files have 219 / 255 of the range of JPEG files for brightness, and 224 / 255 for colors. */
	const int webp = img->target == WEBP_OUT, whole = img->whole_colors;
	const int w = (img->width + 15) & ~15, h = (img->height + 15) & ~15, across = whole ? w : w / 2, down = whole ? h : h / 2, step = whole ? 4 : 2;
	quarter_as_product(w, h);
	const uint8_t *const light = img->planes, *const blue = light + product(h, w), *const red = blue + product(down, across);
	const v128_t least = wasm_i16x8_splat(webp ? 14 : -2), most = wasm_i16x8_splat(webp ? 237 : 257), middle = wasm_i16x8_const_splat(128);
	unsigned found = 0;
	for (int y = 0; y < down; y += step)
	LOOP(writes(y, found) keeps(y >= 0 && y <= down && y % step == 0) lessens(down - y))
	{
		/* With colors of half the size, every second row and pixel of the brightness */
		const uint32_t start = line_start(y, down, across), bright = line_start(whole ? y : 2 * y, h, w);
		for (int x = 0; x < across; x += 8)
		LOOP(writes(x, found) keeps(x >= 0 && x <= across && x % 8 == 0) lessens(across - x))
		{
			const v128_t b = wasm_i16x8_sub(wasm_u16x8_load8x8(blue + start + x), middle);
			const v128_t r = wasm_i16x8_sub(wasm_u16x8_load8x8(red + start + x), middle);
			const v128_t l = whole ? wasm_u16x8_load8x8(light + bright + x) : wasm_v128_and(wasm_v128_load(light + bright + 2 * x), wasm_i16x8_const_splat(255));
			const v128_t first = wasm_i16x8_add(l, PART(r, webp ? 351 : 359)), third = wasm_i16x8_add(l, PART(b, webp ? 444 : 454));
			const v128_t second = wasm_i16x8_sub(l, wasm_i16x8_add(PART(b, webp ? 86 : 88), PART(r, webp ? 179 : 183)));
			const v128_t low = wasm_i16x8_min(wasm_i16x8_min(first, second), third), high = wasm_i16x8_max(wasm_i16x8_max(first, second), third);
			found += __builtin_popcount(wasm_i16x8_bitmask(wasm_v128_or(wasm_i16x8_lt(low, least), wasm_i16x8_gt(high, most))));
		}
	}
	return 25 * found > (unsigned) across * (down / step);
}

/* Read a still picture, or write an animation. Then `animated` is set. */
static int
read_file(Image *img, const Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(UPRIGHT(img) && !img->mixed)
	needs(img->profile.bytes == NULL && img->profile.size == 0 && (img->target != WEBP_OUT || !img->whole_colors))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(STILL_CHANGES(img), img->frames, img->animated, img->mixed, img->whole_colors, img->may_share, img->shares, img->only_pixels, *out, whole(shrink_palette), heap)
	gives(COLOR_GRID(img) && (img->whole_colors == before(img->whole_colors) || config->colors == COLORS_AUTO))
	gives(ANY_BLOCK(img->scratch))
	gives(ANY_FILTER(img->filter))
	gives(returned || img->animated ? ANY_BLOCK(img->planes) : img->planes == NULL || PLANES(img))
	gives(returned || img->animated ? ANY_BLOCK(img->frame) : img->planes != NULL ? missing(img->frame) : FRAME(img))
	gives(PROFILE(img->profile))
)
{
	const uint8_t *const data = img->src;
	const size_t len = img->len;
	if (len >= 6 && (!memcmp(data, "GIF89a", 6) || !memcmp(data, "GIF87a", 6)))
		return convert_gif(img, config, out);
	const int tiff = len >= 4 && ((data[0] == 'I' && data[1] == 'I') || (data[0] == 'M' && data[1] == 'M'));
	img->may_share = config->colors == COLORS_AUTO;
	const int status = tiff ? decode_tiff(img) : decode_still(img);
	/* This is rare: 2 to 8 of 120 photos. So all others don't have to pay for pixels. */
	if (!status && config->colors == COLORS_FINE && img->mixed && img->planes && !img->careful && has_strong_colors(img)) {
		begin_again(img);
		img->only_pixels = 1;
		return tiff ? decode_tiff(img) : decode_still(img);
	}
	if (status != 416)
		return status;
	begin_again(img);
	return read_animation(img, config, out);
}

/* Convert a file, or pixels with these sides. The data comes from malloc()
 * and is freed. If this fails because memory ran out, a careful attempt in
 * another instance succeeds. ways: the format of the result, and the options, see options.h */
EMSCRIPTEN_KEEPALIVE
const Result *
proxy_convert(uint8_t *data, size_t len, int x, int y, int quality, int ways,
	int rw, int rh, int orientation, int kernel, int careful)
PROMISE(
	needs(object(data, len))
	writes(whole(data), last, whole(shrink_palette), heap)
	frees(data)
	gives(returned == &last && missing(last.vector) && CURRENT_RESULT)
)
{
	const int target = FORMAT_IN(ways);
	Image img = { .src = data, .len = len, .type = rw || !len ? 0 : data[0],
		.bound_w = x, .bound_h = y, .frames = 1, .target = target, .general = !!rw, .careful = careful,
		.kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS,
		.lossless = target == WEBP_OUT && wants_lossless(quality, LOSSLESS_IN(ways)), .whole_colors = target != WEBP_OUT && WANTS_FINE(quality, COLORS_IN(ways)) };
	Settings config;
	Output out = { 0 };
	only_proof(__CPROVER_assert(NO_OUTPUT(&out) && !img.profile.bytes && !img.profile.size && !img.animated && img.frames == 1 && img.careful == careful,
		"each attempt has its own empty output and initial image");)
	int status = configuration(&config, quality, ways, img.lossless);
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || target > RGBA_OUT)
		status = 400;
	if (!status && !rw && len > MOST_FILE)
		status = 413;
	if (!status)
		status = rw ? read_pixels(&img, rw, rh, orientation, kernel) : read_file(&img, &config, &out);
	if (!status && !img.animated)
		status = encode_still(&img, &config, &out);
	finish(&img, &out, status);
	return &last;
}

/* ---- Frames from other modules ---- */

/* Like check_flow() for a sequence */
#define ANY_SEQUENCE(s) needs(object(s, sizeof(Sequence)) && missing(s->img.planes) && missing(s->shrink)) SEQUENCE(needs, s, 1)
static inline void
can_free(const Sequence *s)
PROMISE(needs(object(s, sizeof(Sequence))) SEQUENCE_BLOCKS(needs, s) writes())
{
	(void) s;
}

static inline void
check_sequence(const Sequence *s)
PROMISE(ANY_SEQUENCE(s) writes())
{
	can_free(s);
}

EMSCRIPTEN_KEEPALIVE
void
sequence_free(Sequence *s)
PROMISE(
	needs(object(s, sizeof(Sequence)))
	SEQUENCE_BLOCKS(needs, s)
	writes(whole(s), heap; s->movie != NULL: whole(s->movie))
	frees(s, s->img.frame, s->img.planes, s->movie; FILTER_MEMORY(s->img.filter); SHRINK_MEMORY(s->shrink))
)
{
	sequence_close(s);
	free(s);
}

EMSCRIPTEN_KEEPALIVE
Sequence *
sequence_new(int w, int h, int n, unsigned loops, int x, int y, int q, int ways, int orientation, int careful)
PROMISE(writes(heap))
{
	if (x < 0 || y < 0 || x > 8192 || y > 8192)
		return NULL;
	Sequence *s = calloc(1, planned_constant(sizeof(*s), PLAN_SEQUENCE));
	if (!s)
		return NULL;
	const int target = FORMAT_IN(ways);
	s->img = (Image) { .bound_w = x, .bound_h = y, .target = target, .careful = careful, .lossless = target == WEBP_OUT && wants_lossless(q, LOSSLESS_IN(ways)) };
	Settings config;
	if (configuration(&config, q, ways, s->img.lossless) ||
		sequence_open(s, &config, NULL, w, h, n, loops, orientation)) {
		sequence_free(s);
		return NULL;
	}
	check_sequence(s);
	return s;
}

EMSCRIPTEN_KEEPALIVE
int
sequence_push(Sequence *s, uint8_t *data, size_t size, int duration)
PROMISE(
	ANY_SEQUENCE(s)
	needs(object(data, size))
	writes(whole(data), SEQUENCE_CHANGES(s))
)
{
	if (size != picture_size(s->w, s->h))
		return 422;
	swap_rb(data, size);
	const int status = sequence_add(s, data, duration, (Rect) { 0, 0, s->w, s->h }, NULL, (Rect) { 0 });
	check_sequence(s);
	return status;
}

EMSCRIPTEN_KEEPALIVE
const Result *
sequence_output(Sequence *s)
PROMISE(
	ANY_SEQUENCE(s)
	writes(last, whole(s->movie), heap)
	gives(missing(last.vector))
)
{
	const Image *img = &s->img;
	Output out = { 0 };
	const int status = sequence_finish(s, &out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h, img->frames, 1, .out = out };
	check_sequence(s);
	return &last;
}

/* ---- SVG files ---- */

/* Convert an SVG file. `needed` is from svg.h. Without DRAW_PIXELS, there is no
 * output but the size and the cleaned file. The data comes from malloc() and is
 * freed. */
EMSCRIPTEN_KEEPALIVE
const Result *
svg_convert(uint8_t *data, size_t len, int x, int y, int quality, int ways, int needed)
PROMISE(
	needs(object(data, len))
	writes(last, heap)
	frees(data)
	gives(ANY_BLOCK(last.vector))
)
{
	const int target = FORMAT_IN(ways);
	Image img = { .type = '<', .frames = 1, .target = target, .general = 1, .lossless = target == WEBP_OUT && wants_lossless(quality, LOSSLESS_IN(ways)) };
	Settings config;
	Output out = { 0 };
	Drawing g;
	int status = open_drawing(&g, (char *) data, len, x, y, needed);
	if (!status && needed != DRAW_VECTOR)
		status = g.status;
	img.width = g.width;
	img.height = g.height;
	img.source_w = g.original_width;
	img.source_h = g.original_height;
	if (!status && needed & DRAW_PIXELS) {
		img.frame = (uint8_t *) g.pixels;
		g.pixels = NULL;
		status = configuration(&config, quality, ways, img.lossless);
		if (!status)
			status = encode_still(&img, &config, &out);
	}
	finish(&img, &out, status);
	last.vector = g.vector;
	last.length = g.length;
	last.safe = g.safe;
	g.vector = NULL;
	close_drawing(&g);
	return &last;
}

/* The pixels of a result in the way of picture.h. This is a fact for proofs. Proof: products */
static inline void
pixels_as_product(int w, int h)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	writes()
	gives((uint32_t) (w * h) == PRODUCT(w, h) && (int64_t) w * h <= 1 << 26)
)
{
	(void) w, (void) h;
}

/* Read a still picture, or the first frame of an animation. */
static int
read_first_picture(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(UPRIGHT(img))
	needs(img->profile.bytes == NULL && img->profile.size == 0 && img->target == RGBA_OUT && !img->animated && !img->may_share)
	writes(STILL_CHANGES(img), img->frames, img->animated, img->mixed, img->whole_colors, img->shares, heap)
	gives(img->whole_colors == before(img->whole_colors))
	gives(ANY_BLOCK(img->scratch))
	gives(ANY_FILTER(img->filter))
	gives(returned ? ANY_BLOCK(img->planes) : img->planes == NULL || PLANES(img))
	gives(returned ? ANY_BLOCK(img->frame) : img->planes != NULL ? missing(img->frame) : FRAME(img))
	gives(PROFILE(img->profile))
)
{
	const int status = img->len && img->src[0] == 'G' ? read_first_frame(img) : decode_still(img);
	if (status != 416)
		return status;
	begin_again(img);
	return read_animation(img, NULL, NULL);
}

/* A picture inside of an SVG file, see picture.h */
int
decode_picture(uint8_t *file, size_t length, int across, int down, Picture *p)
{
	Image img = { .src = file, .len = length, .bound_w = across, .bound_h = down, .frames = 1, .target = RGBA_OUT };
	const int status = read_first_picture(&img);
	free_source(&img);
	profile_free(&img.profile);
	p->again = img.again;
	/* The readers make planes only for the formats that take them. */
	if (status || !img.frame) {
		free_frame(&img);
		p->pixels = NULL;
		return status ? status : 500;
	}
	pixels_as_product(img.width, img.height);
	p->pixels = (uint32_t *) img.frame;
	p->across = img.width;
	p->down = img.height;
	return 0;
}

/* ---- Frames for other modules ---- */

/* Like check_flow() for an animation */
#define ANY_ANIMATION(a) needs(ANIMATION(a) && a->rgba) needs(PROFILE(a->profile))
static inline void
can_close(const Animation *a)
PROMISE(needs(object(a, sizeof(Animation)) && ANIMATION_BLOCKS(a)) writes())
{
	(void) a;
}

static inline void
check_animation(const Animation *a)
PROMISE(ANY_ANIMATION(a) writes())
{
	can_close(a);
}

/* Like gif_open() and gif_next(): draw the frames on an RGBA canvas. The file stays
 * where it is until movie_close(). `meta` can be in the same block, but not in the file. */
EMSCRIPTEN_KEEPALIVE
Animation *
movie_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
PROMISE(
	needs(len <= 1 << 28 && object(src, len) && object(meta, 7 * sizeof(*meta)))
	writes(bytes(meta, 7 * sizeof(*meta)), heap)
)
{
	Animation *a = malloc(planned_constant(sizeof(*a), PLAN_SEQUENCE));
	if (!a) {
		meta[0] = 413;
		return NULL;
	}
	Image img = { .bound_w = x, .bound_h = y };
	int status = animation_open(a, src, len, 1);
	if (!status) {
		img.transpose = a->orientation >= 5;
		status = dimensions(&img, a->w, a->h);
		/* Every frame of an AVIF file is a whole picture. */
		if (!status && !acceptable_pictures(a->frames, a->w, a->h, img.width, img.height))
			status = 413;
		memcpy(meta, ((const uint32_t[]) { a->w, a->h, a->frames, a->plays, 0, 0, a->orientation }), 7 * sizeof(*meta));
	}
	if (status) {
		meta[0] = status;
		animation_close(a);
		free(a);
		return NULL;
	}
	check_animation(a);
	return a;
}

EMSCRIPTEN_KEEPALIVE
const uint32_t *
movie_next(Animation *a, unsigned index, uint32_t *time)
PROMISE(
	ANY_ANIMATION(a)
	needs(object(time, sizeof(uint32_t)))
	writes(*time, heap, ANIMATION_CHANGES(a))
	gives(returned == NULL || returned == a->canvas)
)
{
	int duration = 0;
	const int status = index != (unsigned) a->index ? 500 : animation_next(a, &duration);
	time[0] = status ? status : duration;
	check_animation(a);
	return status ? NULL : a->canvas;
}

EMSCRIPTEN_KEEPALIVE
void
movie_close(Animation *a)
PROMISE(
	needs(object(a, sizeof(Animation)) && ANIMATION_BLOCKS(a))
	writes(*a, heap)
	frees(a, a->canvas, a->below, a->marks, a->profile.bytes)
)
{
	animation_close(a);
	free(a);
}

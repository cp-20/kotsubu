/* Entry points of the module that both bundles share. The AVIF and HEIC codecs
 * are modules of their own.
 *
 * JavaScript has nothing but blocks from malloc() and handles from here. Blocks have the
 * size that it passes, and it uses a handle only until the function that frees it. All else
 * is checked here, so calls can come in any order, also after a failure. */

/* How far the reader of a stream can be: in front of the pixels, so there is no result yet, or behind
 * that. push_png() and push_jpeg() have a proof for each stage. The promises in the headers below
 * are easier to prove if this is a number. */
enum { NO_READER, IN_HEADER, IN_PIXELS };
#ifdef PNG_STAGE
#define PNG_FIRST (PNG_STAGE != IN_PIXELS)
#endif
#ifdef JPEG_STAGE
#define JPEG_FIRST (JPEG_STAGE != IN_PIXELS)
#endif
#include "../animation.h"
#include "../areas.h"
#include "../bytes.h"
#include "../codec.h"
#include "flow.h"
#include "../jpeg-reader.h"
#include "../jpeg-writer.h"
#include "../png-reader.h"
#include "../png-writer.h"
#include "../shrink.h"
#include "../still.h"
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

EMSCRIPTEN_KEEPALIVE
void
free_output(void)
PROMISE(
	needs(ANY_BLOCK(last.vector))
	writes(last.out, pointer(last.vector), heap)
	frees(last.vector)
	gives(missing(last.vector))
)
{
	output_clear(&last.out);
	free(last.vector);
	last.vector = NULL;
}

int
save_profile(Image *img, const uint8_t *p, size_t n)
{
	/* Only RGB profiles describe the decoded BGRA frame. Never attach
	 * a gray or CMYK profile to an RGB result. Bound opaque metadata.
	 * The count at byte 128 is followed by 12 bytes for each tag (ICC.1, 7.3). */
	if (n < 132 || n > MOST_PROFILE || memcmp(p + 16, "RGB ", 4) ||
		memcmp(p + 36, "acsp", 4) || big32(p) != n || (p[8] > 3 && n & 3) ||
		big32(p + 128) > (n - 132) / 12 || img->profile.size)
		return 0;
	uint8_t *const copy = malloc(n);
	if (!copy)
		return 413;
	img->profile = (Profile) { memcpy(copy, p, n), n };
	return 0;
}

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
write_png(const Image *img, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(out, sizeof(Output)))
	needs(PROFILE(img->profile))
	writes(*out, heap)
)
{
	const PngPicture p = { img->frame, img->width, img->height, img->profile.bytes, img->profile.size };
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

/* In promises: the planes for a JPEG file of this quality */
#define PLANES_FIT(img, quality) ((img)->planes == NULL || !(img)->whole_colors == ((quality) < WHOLE_COLORS))
static int
write_jpeg(const Image *img, int quality, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT(img) && quality >= 1 && quality <= 100 && PLANES_FIT(img, quality))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(*out, heap; IF_ANY(img->frame))
)
{
	const int w = img->width, h = img->height;
	const JpegSettings settings = {
		.width = w, .height = h, .quality = quality,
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
	needs(img->target == WEBP_OUT ? !img->whole_colors : PLANES_FIT(img, config->quality))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(pointer(img->src), pointer(img->scratch), pointer(img->filter), pointer(img->frame), pointer(img->planes), *config, *out, heap;
		IF_ANY(img->frame))
	frees(img->src, img->scratch, img->frame, img->planes; FILTER_MEMORY(img->filter))
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter))
	gives(given_up(img->planes))
	gives(before(img->frame) == NULL ? ANY_BLOCK(img->frame) : given_up(img->frame))
)
{
	free_source(img);
	/* The readers make planes only for the formats that take them. */
	if (!img->frame && (!img->planes || img->target == PNG_OUT || img->target == RGBA_OUT))
		return 500;
	switch (img->target) {
	case WEBP_OUT:
		prepare_encoding(img, config);
		return encode_webp(config, img, out);
	case RGBA_OUT:
		return write_pixels(img, out);
	case PNG_OUT:
		return write_png(img, out);
	default:
		return write_jpeg(img, config->quality, out);
	}
}

static int
configuration(Settings *config, int quality, int lossless)
{
	*config = (Settings) { quality, lossless };
	return quality < 1 || quality > 100 ? 400 : 0;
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
	gives(missing(last.vector))
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter) && missing(img->frame) && missing(img->planes))
	gives(missing(img->profile.bytes) && img->profile.size == 0)
)
{
	free_source(img);
	free_frame(img);
	if (!status && img->profile.size && img->target == WEBP_OUT)
		status = add_rgb_profile(&img->profile, img->width, img->height, out);
	profile_free(&img->profile);
	if (!status && img->budget && out->size >= img->budget)
		status = 204;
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
	if (orientation < 1 || orientation > 8 || kernel < KERNEL_LANCZOS || kernel > KERNEL_GRID)
		return 400;
	img->kernel = kernel;
	img->transpose = orientation >= 5;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	/* Frames of animations have averages, or points if those can't be calculated,
	 * like in WebP files. */
	if (kernel == KERNEL_AREA && !areas_fit(h, img->height))
		img->kernel = KERNEL_GRID;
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
	int w, h;                    /* of each canvas */
	int index;                   /* of the next one */
	unsigned loops;
	/* A copy of the last picture, and marks for what the new one changes, see marks.h. Without them,
	 * a lossy frame codes all of the changed rectangle again. */
	uint8_t *shown;
	uint16_t *marks;
} Sequence;

/* In promises: what it has from sequence_open() on. Only the numbers of a filter change. */
#define SEQUENCE_WORDS(s) PRODUCT((s)->img.height, MARK_WORDS((s)->img.width))
#define SEQUENCE(needs, s, when) \
	needs(!(when) || (FRAME(&(s)->img) && (s)->w >= 1 && (s)->w <= MOST_SAMPLES && (s)->h >= 1 && (s)->h <= MOST_SAMPLES && PRODUCT((s)->w, (s)->h) <= 1 << 26)) \
	needs(!(when) || ((s)->img.filter == NULL ? (s)->w == (s)->img.width && (s)->h == (s)->img.height : \
		FILTER_OF(&(s)->img) && FILTER_SIDES_OF(&(s)->img) && (s)->img.filter->w == (s)->w && (s)->img.filter->h == (s)->h)) \
	needs(!(when) || MOVIE((s)->movie)) \
	needs(!(when) || ((s)->shown == NULL ? (s)->marks == NULL : PRODUCT((s)->img.height, (s)->img.width) <= 1 << 26 && object((s)->shown, 4 * PRODUCT((s)->img.height, (s)->img.width)) && \
		SEQUENCE_WORDS(s) <= 1 << 23 && object((s)->marks, 2 * SEQUENCE_WORDS(s) + 2))) \
	needs(!(when) || ((s)->index >= 0 && (s)->index <= (s)->img.frames && (s)->img.frames <= MOST_FRAMES))
#define SEQUENCE_CHANGES(s) (s)->index, whole((s)->movie), whole((s)->img.frame), heap; FILTER_PARTS(1, (s)->img.filter); IF_ANY((s)->shown); IF_ANY((s)->marks)
#define SEQUENCE_STATE(s) ((s)->index >= 0 && (s)->index <= (s)->img.frames && ((s)->img.filter == NULL || FILTER_STATE((s)->img.filter)))
/* and what it can have at any time */
#define SEQUENCE_BLOCKS(needs, s) \
	needs(ANY_FILTER((s)->img.filter)) \
	needs(RESULT_BLOCKS(&(s)->img)) \
	needs((s)->movie == NULL || MOVIE((s)->movie)) \
	needs(ANY_BLOCK((s)->shown) && ANY_BLOCK((s)->marks))

/* Without the memory for this, frames only get larger. */
static void
remember_shown(Sequence *s)
PROMISE(
	needs(object(s, sizeof(Sequence)) && SIDES(&s->img) && s->shown == NULL && s->marks == NULL)
	writes(pointer(s->shown), pointer(s->marks), heap)
	gives(PRODUCT(s->img.height, s->img.width) <= 1 << 26 && SEQUENCE_WORDS(s) <= 1 << 23)
	gives(s->shown == NULL ? missing(s->marks) : object(s->shown, 4 * PRODUCT(s->img.height, s->img.width)) && object(s->marks, 2 * SEQUENCE_WORDS(s) + 2))
)
{
	const int w = s->img.width, h = s->img.height;
	exchanged(w, h);
	s->shown = calloc(product(h, w), 4);
	s->marks = calloc(product(h, MARK_WORDS(w)) + 1, sizeof(*s->marks));
	if (s->shown && s->marks)
		return;
	free(s->shown);
	free(s->marks);
	s->shown = NULL;
	s->marks = NULL;
}

static int
sequence_open(Sequence *s, const Settings *config, int w, int h, int frames, unsigned loops, uint32_t background, int orientation)
PROMISE(
	needs(object(s, sizeof(Sequence)) && object(config, sizeof(Settings)))
	needs(RESULT_NONE(&s->img) && s->movie == NULL && s->index == 0 && s->shown == NULL && s->marks == NULL)
	writes(s->w, s->h, s->loops, pointer(s->movie), pointer(s->shown), pointer(s->marks), READS_FILE(&s->img), s->img.transpose, s->img.general, s->img.animated, s->img.frames, heap)
	gives(returned || (s->w == w && s->h == h && s->img.frames == frames))
	gives(!returned || ANY_FILTER(s->img.filter))
	gives(!returned || ANY_BLOCK(s->img.frame))
	gives(!returned || (missing(s->movie) && missing(s->shown) && missing(s->marks)))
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
	if (!acceptable_frames(frames, w, h, img->width, img->height))
		return 413;
	img->general = img->animated = 1;
	img->frames = frames;
	/* The plan for animations has no memory for a Lanczos filter. */
	img->kernel = areas_fit(h, img->height) ? KERNEL_AREA : KERNEL_GRID;
	if ((status = prepare(img, w, h, orientation, 1)))
		return status;
	(void) picture_size(w, h);
	s->w = w;
	s->h = h;
	s->loops = loops;
	s->movie = movie_new(img, config, background);
	if (!s->movie)
		return 413;
	if (img->target == WEBP_OUT && !config->lossless && !img->careful)
		remember_shown(s);
	extern const uint8_t *vp8_step_of(int quality);
	const int step = *vp8_step_of(config->quality);
	pixels_still = step * STILL_PIXEL / 64 < 31 ? step * STILL_PIXEL / 64 : 31;
	pixels_mean = step * STILL_MEAN / 16;
	return 0;
}

/* Add the next canvas. Only pixels in this part can have changed. */
static int
sequence_add(Sequence *s, const uint8_t *bgra, int duration, Rect part)
PROMISE(
	needs(object(s, sizeof(Sequence)))
	SEQUENCE(needs, s, 1)
	needs(object(bgra, 4 * PRODUCT(s->w, s->h)) && IN_CANVAS(part, s->w, s->h))
	writes(SEQUENCE_CHANGES(s))
	gives(SEQUENCE_STATE(s))
)
{
	Image *img = &s->img;
	if (s->index >= img->frames || duration < 0 || duration > 0xffffff)
		return 422;
	++s->index;
	if (!movie_remember(s->movie, img))
		return 413;
	exchanged(img->width, img->height);
	if (s->index == 1)
		part = (Rect) { 0, 0, s->w, s->h };
	inside(part.y, part.h, s->h, s->w);
	Rect changed = img->filter ? resize_update(img->filter, bgra, part, img->frame)
		: copy_update(bgra, img->width, part, img->frame);
	if (s->shown)
		changed = mark_update(img->frame, img->width, img->height, changed, s->shown, s->marks);
	return movie_add(s->movie, img, duration, changed, s->marks, 0);
}

static int
sequence_finish(Sequence *s, Output *out)
PROMISE(
	needs(object(s, sizeof(Sequence)) && MOVIE(s->movie) && object(out, sizeof(Output)))
	writes(whole(s->movie), *out, heap)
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
	writes(pointer(s->img.filter), pointer(s->img.frame), pointer(s->img.planes), pointer(s->movie), heap; s->movie != NULL: whole(s->movie))
	writes(pointer(s->shown), pointer(s->marks))
	frees(s->img.frame, s->img.planes, s->movie, s->shown, s->marks; FILTER_MEMORY(s->img.filter))
	gives(missing(s->img.filter) && missing(s->img.frame) && missing(s->img.planes) && missing(s->movie))
	gives(missing(s->shown) && missing(s->marks))
)
{
	resize_free(s->img.filter);
	s->img.filter = NULL;
	free_frame(&s->img);
	movie_free(s->movie);
	s->movie = NULL;
	free(s->shown);
	free(s->marks);
	s->shown = NULL;
	s->marks = NULL;
}

static int
animation_open(Animation *a, const uint8_t *src, size_t len, int rgba)
PROMISE(
	needs(object(a, sizeof(Animation)) && len <= 1 << 28 && object(src, len))
	writes(*a, heap)
	ANIMATION_OPENED(a, src, len)
)
{
	return len && src[0] == 0x89 ? apng_open(a, src, len, rgba) : webp_open(a, src, len, rgba);
}

static int
animation_next(Animation *a, int *duration)
PROMISE(
	needs(ANIMATION(a) && object(duration, sizeof(int)))
	writes(*duration, heap, ANIMATION_CHANGES(a))
	gives(ANIMATION_STATE(a))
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

/* Draw all frames, and append them to the movie. */
static int
add_animation(Sequence *s, Animation *a)
PROMISE(
	needs(ANIMATION(a) && object(s, sizeof(Sequence)) && s->w == a->w && s->h == a->h)
	SEQUENCE(needs, s, 1)
	writes(SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
	gives(ANIMATION_STATE(a))
)
{
	int status = 0;
	exchanged(a->w, a->h);
	for (int i = 0, duration; !status && i < s->img.frames; i++)
	LOOP(
		writes(i, duration, status, SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
		keeps(i >= 0 && i <= s->img.frames && ANIMATION_STATE(a) && SEQUENCE_STATE(s))
		lessens(s->img.frames - i)
	)
	{
		/* The old rectangle can be cleared or restored before the new one is drawn. */
		const Rect old = a->gone ? a->last : (Rect) { 0 };
		status = animation_next(a, &duration);
		if (!status)
			status = sequence_add(s, (const uint8_t *) a->canvas, duration, rect_join(old, a->last));
	}
	return status;
}

static int
all_frames(Animation *a, Image *img, const Settings *config, Output *out)
PROMISE(
	needs(ANIMATION(a))
	needs(object(img, sizeof(Image)) && RESULT_NONE(img))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(img->width, img->height, img->source_w, img->source_h, img->frames, img->general, img->animated, *out, heap, ANIMATION_CHANGES(a))
	gives(img->animated)
)
{
	Sequence s = { .img = *img };
	/* It counts for the size of the result, but still belongs to the animation. */
	s.img.profile = a->profile;
	int status = sequence_open(&s, config, a->w, a->h, a->frames, a->plays, a->background, a->orientation);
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
	writes(READS_FILE(img), img->transpose, img->general, img->again, img->frames, img->animated, img->profile, heap; config != NULL: *out)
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

/* Read a still picture, or write an animation. Then `animated` is set. */
static int
read_file(Image *img, const Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(img->profile.bytes == NULL && img->profile.size == 0 && (img->target != WEBP_OUT || !img->whole_colors))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(STILL_CHANGES(img), img->frames, img->animated, *out, heap)
	gives(ANY_BLOCK(img->scratch))
	gives(ANY_FILTER(img->filter))
	gives(returned || img->animated ? ANY_BLOCK(img->planes) : img->planes == NULL || PLANES(img))
	gives(returned || img->animated ? ANY_BLOCK(img->frame) : img->planes != NULL ? missing(img->frame) : FRAME(img))
	gives(PROFILE(img->profile))
)
{
	const uint8_t *const data = img->src;
	const size_t len = img->len;
	int status;
	if (len >= 6 && (!memcmp(data, "GIF89a", 6) || !memcmp(data, "GIF87a", 6)))
		return convert_gif(img, config, out);
	if (len >= 4 && ((data[0] == 'I' && data[1] == 'I') || (data[0] == 'M' && data[1] == 'M')))
		status = decode_tiff(img);
	else
		status = decode_still(img);
	if (status != 416)
		return status;
	begin_again(img);
	return read_animation(img, config, out);
}

/* Convert a file, or pixels with these sides. The data comes from malloc()
 * and is freed. If this fails because memory ran out, a careful attempt in
 * another instance succeeds. */
EMSCRIPTEN_KEEPALIVE
const Result *
proxy_convert(uint8_t *data, size_t len, int x, int y, int quality, int target,
	int rw, int rh, size_t budget, int orientation, int kernel, int careful)
PROMISE(
	needs(object(data, len))
	writes(whole(data), last, heap)
	frees(data)
	gives(missing(last.vector))
)
{
	Image img = { .src = data, .len = len, .type = rw || !len ? 0 : data[0],
		.bound_w = x, .bound_h = y, .frames = 1, .target = target, .budget = budget, .general = !!rw, .careful = careful,
		.lossless = quality == 100 && target == WEBP_OUT, .whole_colors = quality >= WHOLE_COLORS && target != WEBP_OUT };
	Settings config;
	Output out = { 0 };
	int status = configuration(&config, quality, img.lossless);
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || target < WEBP_OUT || target > RGBA_OUT)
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

/* ---- Files that are still on their way ---- */

/* In promises: what a stream has between two calls. check_flow() proves it at the end of
 * each of them, for whatever there is then. */
#define FLOW_FILE(f) (object(f, sizeof(Flow)) && (f)->image.len <= (f)->capacity && (f)->capacity <= MOST_FILE && \
	growing((f)->image.src, (f)->capacity, (f)->capacity))
#define FLOW_NUMBERS(f) ((f)->config.quality >= 1 && (f)->config.quality <= 100 && (f)->image.target == WEBP_OUT && !(f)->image.whole_colors)
/* It has one of these: a PNG reader, a JPEG reader, a GIF decoder, or a complete picture; or nothing yet, or no more. */
#define FLOW(f, has_png, png_pixels, has_jpeg, jpeg_pixels, has_gif, is_ready) \
	needs(FLOW_FILE(f) && FLOW_NUMBERS(f)) \
	needs(((has_png) != 0) + ((has_jpeg) != 0) + ((has_gif) != 0) + ((is_ready) != 0) <= 1 && ((f)->ready != 0) == ((is_ready) != 0)) \
	needs(PROFILE((f)->image.profile)) \
	needs((has_png) ? object((f)->png, sizeof(PngReader)) : missing((f)->png)) \
	needs((has_jpeg) ? JPEG_READER((f)->jpeg) : missing((f)->jpeg)) \
	needs((has_gif) ? GIF_DECODER(f) : missing((f)->gif)) \
	needs((is_ready) || (png_pixels) || (jpeg_pixels) || RESULT_NONE(&(f)->image)) \
	needs(!(is_ready) || ANY_RESULT(&(f)->image)) \
	needs(!(is_ready) || (ANY_BLOCK((f)->image.scratch) && ANY_FILTER((f)->image.filter))) \
	needs((!(has_png) || (f)->image.type == 0x89) && (!(has_jpeg) || (f)->image.type == 0xff) && (!(has_gif) || (f)->image.type == 'G')) \
	FLOW_PNG((f)->png, &(f)->image, has_png, png_pixels) \
	JPEG_RESULT(needs, &(f)->image, jpeg_pixels) \
	needs(!(jpeg_pixels) || (missing((f)->image.scratch) && KNOWS_PICTURE((f)->jpeg, &(f)->image)))
#define FLOW_PNG(r, img, there, in_pixels) \
	needs(!(there) || ((r)->pos <= 1 << 28 && ((in_pixels) ? (r)->z != NULL && (r)->pixels != NULL : PNG_NOTHING(r)))) \
	needs(!(in_pixels) || missing((img)->planes)) \
	PNG_STARTED(needs, r, in_pixels) \
	PNG_RESULT(needs, r, img, in_pixels)
#define ANY_FLOW(f) FLOW(f, (f)->png != NULL, PNG_IN_PIXELS(f), (f)->jpeg != NULL, JPEG_IN_PIXELS(f), (f)->gif != NULL, (f)->ready)
#define PNG_IN_PIXELS(f) ((f)->png != NULL && (f)->png->z != NULL)
#define JPEG_IN_PIXELS(f) ((f)->jpeg != NULL && ((f)->image.frame != NULL || (f)->image.planes != NULL))

/* flow_finish() and flow_drop() need less than that: a complete picture, if there is one, */
#define FLOW_READY(f) \
	needs(object(f, sizeof(Flow))) \
	needs(!(f)->ready || ((f)->png == NULL && (f)->jpeg == NULL && (f)->gif == NULL && FLOW_NUMBERS(f))) \
	needs(!(f)->ready || ((f)->capacity <= MOST_FILE && growing((f)->image.src, (f)->capacity, (f)->capacity))) \
	needs(!(f)->ready || (ANY_BLOCK((f)->image.scratch) && ANY_FILTER((f)->image.filter))) \
	needs(!(f)->ready || ANY_RESULT(&(f)->image)) \
	needs(!(f)->ready || PROFILE((f)->image.profile))
/* and all blocks that the stream can have */
#define FLOW_BLOCKS(f) \
	needs(object(f, sizeof(Flow)) && SOURCE_BLOCKS(&(f)->image)) \
	needs(RESULT_BLOCKS(&(f)->image) && ANY_BLOCK((f)->image.profile.bytes)) \
	needs((f)->png == NULL || (object((f)->png, sizeof(PngReader)) && PNG_OWNED((f)->png))) \
	needs((f)->jpeg == NULL || JPEG_READER((f)->jpeg)) \
	needs((f)->gif == NULL || GIF_DECODER(f))

/* What flow_push() changes, and which blocks it can free */
#define FLOW_WRITES(f) FILTER_PARTS(1, (f)->image.filter); IF_ANY((f)->image.frame); IF_ANY((f)->image.planes); \
	PNG_WRITES((f)->png != NULL, PNG_IN_PIXELS(f), (f)->png); (f)->jpeg != NULL: *(f)->jpeg; (f)->gif != NULL: whole((f)->gif)
#define FLOW_MEMORY(f) (f)->jpeg, (f)->gif; IMAGE_MEMORY(&(f)->image); PNG_MEMORY((f)->png != NULL, PNG_IN_PIXELS(f), (f)->png)
#define PNG_WRITES(there, in_pixels, r) there: whole(r); in_pixels: ZLIB_CHANGES((r)->z), whole((r)->window), whole((r)->pixels); \
	in_pixels && IF_ANY((r)->lines); in_pixels && IF_ANY((r)->canvas)
#define PNG_MEMORY(there, in_pixels, r) there: r, (r)->window, (r)->zeros, (r)->lines, (r)->pixels, (r)->canvas; in_pixels: (r)->z, (r)->z->kept
/* A reader has a file and a color profile, and in the pixels also a result. */
#define PART_WRITES(f, in_pixels) in_pixels && IF_ANY((f)->image.frame); in_pixels && IF_ANY((f)->image.planes); FILTER_PARTS(in_pixels, (f)->image.filter)
#define PART_MEMORY(f, in_pixels) (f)->image.src, (f)->image.profile.bytes; in_pixels: (f)->image.frame, (f)->image.planes; in_pixels && FILTER_MEMORY((f)->image.filter)

static inline void
can_finish(const Flow *f)
PROMISE(FLOW_READY(f) writes())
{
	(void) f;
}

static inline void
can_drop(const Flow *f)
PROMISE(FLOW_BLOCKS(f) writes())
{
	(void) f;
}

static inline void
check_flow(const Flow *f)
PROMISE(ANY_FLOW(f) writes())
{
	can_finish(f);
	can_drop(f);
}

EMSCRIPTEN_KEEPALIVE
Flow *
flow_new(int x, int y, int quality)
PROMISE(writes(heap))
{
	if (x < 0 || y < 0 || x > 8192 || y > 8192 || quality < 1 || quality > 100)
		return NULL;
	Flow *f = calloc(1, sizeof(*f));
	if (!f)
		return NULL;
	const int lossless = quality == 100;
	f->config = (Settings) { quality, lossless };
	f->image = (Image) { .bound_w = x, .bound_h = y,
		.frames = 1, .target = WEBP_OUT, .lossless = lossless };
	check_flow(f);
	return f;
}

/* Room for the next bytes, or NULL */
EMSCRIPTEN_KEEPALIVE
uint8_t *
flow_reserve(Flow *f, size_t size)
PROMISE(
	ANY_FLOW(f)
	writes(pointer(f->image.src), f->capacity, heap)
	frees(f->image.src)
	gives(returned == NULL || (size <= f->capacity - f->image.len && returned == f->image.src + f->image.len))
)
{
	Image *img = &f->image;
	if (f->over || size == 0 || size > MOST_FILE - img->len)
		return NULL;
	if (img->len + size > f->capacity) {
		size_t next = f->capacity ? 2 * f->capacity : 16384;
		if (next < img->len + size)
			next = img->len + size;
		if (next > MOST_FILE)
			next = MOST_FILE;
		uint8_t *src = realloc(img->src, next);
		if (!src)
			return NULL;
		img->src = src;
		f->capacity = next;
	}
	check_flow(f);
	return img->src + img->len;
}

/* Nothing can follow after a failure, or once the result is written. */
static void
give_up(Flow *f)
{
	Image *const img = &f->image;
	free_source(img);
	free_frame(img);
	profile_free(&img->profile);
	f->capacity = img->len = 0;
	f->ready = 0;
	f->over = 1;
}

/* check_flow() for a stream that only can have this reader. This is easier to prove. */
static inline void
check_png(const Flow *f)
PROMISE(FLOW(f, f->png != NULL, PNG_IN_PIXELS(f), 0, 0, 0, f->ready) writes())
{
	check_flow(f);
}

static inline void
check_jpeg(const Flow *f)
PROMISE(FLOW(f, 0, 0, f->jpeg != NULL, JPEG_IN_PIXELS(f), 0, f->ready) writes())
{
	check_flow(f);
}

static inline void
check_gif(const Flow *f)
PROMISE(FLOW(f, 0, 0, 0, 0, f->gif != NULL, f->ready) writes())
{
	check_flow(f);
}

/* These go on with a file. The reader is only there as long as there is something to read. */
#ifndef PNG_STAGE
#define PNG_STAGE ((f->png != NULL) + PNG_IN_PIXELS(f))
#endif
/* Proof: cases PNG_STAGE:3; parts 2 */
static void
push_png(Flow *f)
PROMISE(
	FLOW(f, PNG_STAGE != NO_READER, PNG_STAGE == IN_PIXELS, 0, 0, 0, 0)
	needs(f->image.len >= 13 && f->image.type == 0x89)
	writes(whole(f), heap; PART_WRITES(f, PNG_STAGE == IN_PIXELS); PNG_WRITES(PNG_STAGE != NO_READER, PNG_STAGE == IN_PIXELS, f->png))
	frees(PART_MEMORY(f, PNG_STAGE == IN_PIXELS); PNG_MEMORY(PNG_STAGE != NO_READER, PNG_STAGE == IN_PIXELS, f->png))
)
{
	int status = 413;
	if (f->png || (f->png = png_reader_new())) {
		status = png_reader_push(f->png, &f->image, 0);
		f->rows = png_reader_rows(f->png);
		if (status == PNG_MORE)
			status = 0;
		else {
			png_reader_free(f->png);
			f->png = NULL;
			f->ready = !status;
		}
	}
	if (status)
		give_up(f);
	check_png(f);
}

#ifndef JPEG_STAGE
#define JPEG_STAGE ((f->jpeg != NULL) + JPEG_IN_PIXELS(f))
#endif
/* Proof: cases JPEG_STAGE:3 */
static void
push_jpeg(Flow *f)
PROMISE(
	FLOW(f, 0, 0, JPEG_STAGE != NO_READER, JPEG_STAGE == IN_PIXELS, 0, 0)
	needs(f->image.len >= 13 && f->image.type == 0xff)
	writes(whole(f), heap; PART_WRITES(f, JPEG_STAGE == IN_PIXELS); JPEG_STAGE != NO_READER: *f->jpeg)
	frees(f->jpeg; PART_MEMORY(f, JPEG_STAGE == IN_PIXELS))
)
{
	int status = 413;
	if (f->jpeg || (f->jpeg = jpeg_reader_new())) {
		status = jpeg_reader_push(f->jpeg, &f->image, 0);
		f->rows = jpeg_reader_rows(f->jpeg);
		if (status == JPEG_MORE)
			status = 0;
		else {
			jpeg_reader_free(f->jpeg);
			f->jpeg = NULL;
			f->ready = !status;
		}
	}
	if (status)
		give_up(f);
	check_jpeg(f);
}

/* This also refuses all other files. */
static void
push_frames(Flow *f)
PROMISE(
	FLOW(f, 0, 0, 0, 0, f->gif != NULL, 0)
	needs(f->image.len >= 13)
	writes(whole(f), heap; f->gif != NULL: whole(f->gif))
	frees(f->image.src, f->image.profile.bytes, f->gif)
)
{
	const Image *const img = &f->image;
	const int known = img->type == 'G' && (!memcmp(img->src, "GIF89a", 6) || !memcmp(img->src, "GIF87a", 6));
	const int status = known ? push_gif(f) : 415;
	if (f->gif && (status || f->ready))
		drop_gif(f);
	if (status)
		give_up(f);
	check_gif(f);
}

/* Go on with so many bytes that were written to where flow_reserve() said. Returns the number
 * of rows or frames so far, or -1 if the file has to be read as a whole.
 * Proof: parts 4 */
EMSCRIPTEN_KEEPALIVE
int
flow_push(Flow *f, size_t size)
PROMISE(
	ANY_FLOW(f)
	writes(whole(f), heap; FLOW_WRITES(f))
	frees(FLOW_MEMORY(f))
)
{
	Image *const img = &f->image;
	if (f->over || !size || size > f->capacity - img->len)
		return -1;
	img->len += size;
	/* JPEG and PNG files can go on after the end of the image, for example
	 * with a gain map. */
	if (f->ready || img->len < 13) {
		check_flow(f);
		return f->ready && img->type == 'G' ? -1 : f->rows;
	}
	/* Later calls would find the same byte. */
	if (!img->type)
		img->type = img->src[0];
	if (img->type == 0x89)
		push_png(f);
	else if (img->type == 0xff)
		push_jpeg(f);
	else
		push_frames(f);
	return f->over ? -1 : f->rows;
}

EMSCRIPTEN_KEEPALIVE
const Result *
flow_finish(Flow *f)
PROMISE(
	FLOW_READY(f)
	writes(last, whole(f), heap; f->ready && IF_ANY(f->image.frame))
	frees(f->ready: f->image.src, f->image.scratch, f->image.frame, f->image.planes, f->image.profile.bytes; f->ready && FILTER_MEMORY(f->image.filter))
	gives(missing(last.vector))
)
{
	if (!f->ready) {
		last = (Result) { .status = 422 };
		return &last;
	}
	Image *img = &f->image;
	Settings config = f->config;
	Output out = { 0 };
	int status = 0;
	img->budget = img->len;
	if (img->animated) {
		out = f->movie;
		f->movie = (Output) { 0 };
	}
	else
		status = encode_still(img, &config, &out);
	finish(img, &out, status);
	give_up(f);
	check_flow(f);
	return &last;
}

EMSCRIPTEN_KEEPALIVE
void
flow_drop(Flow *f)
PROMISE(
	FLOW_BLOCKS(f)
	writes(whole(f), heap; f->png != NULL: whole(f->png); f->gif != NULL: whole(f->gif))
	frees(f; FLOW_MEMORY(f))
)
{
	png_reader_free(f->png);
	jpeg_reader_free(f->jpeg);
	if (f->gif)
		drop_gif(f);
	give_up(f);
	output_clear(&f->movie);
	free(f);
}

/* ---- Frames from other modules ---- */

/* Like check_flow() for a sequence */
#define ANY_SEQUENCE(s) needs(object(s, sizeof(Sequence)) && missing(s->img.planes)) SEQUENCE(needs, s, 1)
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
	frees(s, s->img.frame, s->img.planes, s->movie, s->shown, s->marks; FILTER_MEMORY(s->img.filter))
)
{
	sequence_close(s);
	free(s);
}

EMSCRIPTEN_KEEPALIVE
Sequence *
sequence_new(int w, int h, int n, unsigned loops, int x, int y, int q, int target, int orientation, int careful)
PROMISE(writes(heap))
{
	if (x < 0 || y < 0 || x > 8192 || y > 8192)
		return NULL;
	Sequence *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	s->img = (Image) { .bound_w = x, .bound_h = y, .target = target, .careful = careful, .lossless = q == 100 && target == WEBP_OUT };
	Settings config;
	if (configuration(&config, q, s->img.lossless) ||
		sequence_open(s, &config, w, h, n, loops, 0, orientation)) {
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
	const int status = sequence_add(s, data, duration, (Rect) { 0, 0, s->w, s->h });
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
svg_convert(uint8_t *data, size_t len, int x, int y, int quality, int target, int needed)
PROMISE(
	needs(object(data, len))
	writes(last, heap)
	frees(data)
	gives(ANY_BLOCK(last.vector))
)
{
	Image img = { .type = '<', .frames = 1, .target = target, .general = 1, .lossless = quality == 100 && target == WEBP_OUT };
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
		status = configuration(&config, quality, img.lossless);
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
	needs(img->profile.bytes == NULL && img->profile.size == 0 && img->target == RGBA_OUT && !img->animated)
	writes(STILL_CHANGES(img), img->frames, img->animated, heap)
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
#define ANY_ANIMATION(a) needs(ANIMATION(a)) needs(PROFILE(a->profile))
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
	Animation *a = malloc(sizeof(*a));
	if (!a) {
		meta[0] = 413;
		return NULL;
	}
	Image img = { .bound_w = x, .bound_h = y };
	int status = animation_open(a, src, len, 1);
	if (!status) {
		img.transpose = a->orientation >= 5;
		status = dimensions(&img, a->w, a->h);
		if (!status && !acceptable_frames(a->frames, a->w, a->h, img.width, img.height))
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
	frees(a, a->canvas, a->below, a->profile.bytes)
)
{
	animation_close(a);
	free(a);
}

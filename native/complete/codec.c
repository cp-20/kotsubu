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
#include "../format-choice.h"
#include "../jpeg-look.h"
#include "../jpeg-reader.h"
#include "../jpeg-repack.h"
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
	/* Only for the module that writes AVIF files: what the colors of the samples mean, see for_avif() */
	Profile colors;
	uint32_t most;               /* see Image */
	int target;                  /* what it is, also if the caller left that open */
} Result;
_Static_assert(sizeof(Result) == 68, "Update core.mjs when changing the wasm32 result ABI");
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
	profile_free(&last.colors);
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

/* What another module knows about the colors of its pixels: a profile, or two numbers of ITU-T H.273, for the primary colors and the
 * curve. Without a high dynamic range, all curves count as the one of sRGB. */
static __attribute__((noinline)) int
take_colors(Image *img, const uint8_t *p, size_t n)
{
	if (n != 2)
		return n ? save_profile(img, p, n) : 0;
	const int curve = p[1], usual = curve == 1 || curve == 2 || curve == 6 || (curve >= 13 && curve <= 15);
	uint8_t bytes[SHORT_PROFILE];
	const size_t size = usual ? short_profile(bytes, p[0]) : 0;
	return size ? save_profile(img, bytes, size) : 0;
}

/* The profile of a screen or a camera often has 3 KB, and that's a fifth of a small screenshot. */
static __attribute__((noinline)) void
make_short(Profile *p)
{
	uint8_t bytes[SHORT_PROFILE];
	const size_t size = p->size ? shorten_profile(bytes, p->bytes, p->size) : 0;
	if (size && size < p->size)
		*p = (Profile) { memcpy(p->bytes, bytes, size), size };
}

/* AVIF files have numbers for some colors, as in take_colors(). They need no more bytes than sRGB. A file without losses can't use them: see
 * avif-writer.h. */
static __attribute__((noinline)) Profile
for_avif(Profile p)
{
	const int primaries = p.size ? profile_primaries(p.bytes, p.size) : 0;
	if (primaries) {
		p.bytes[0] = primaries;
		p.bytes[1] = 13;
		p.size = 2;
	}
	return p;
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

/* Once handed off, neither buffer belongs to the image. A plane buffer adds
 * its layout bit without clearing any existing result flags. */
#define SAMPLES_GIVEN(img) (missing((img)->frame) && missing((img)->planes) && \
	(img)->general == (before((img)->general) | (before((img)->planes) == NULL ? 0 : (img)->whole_colors ? GIVES_WHOLE : GIVES_HALVED)))

/* The planes as they are, or RGBA pixels */
static int
write_samples(Image *img, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT(img) && object(out, sizeof(Output)))
	writes(pointer(img->frame), pointer(img->planes), img->general, *out, heap; IF_ANY(img->frame))
	frees(img->frame, img->planes)
	gives(SAMPLES_GIVEN(img))
)
{
	uint8_t *const planes = img->planes;
	if (!planes)
		return write_pixels(img, out);
	const uint32_t size = planes_bytes(img);
	img->general |= img->whole_colors ? GIVES_WHOLE : GIVES_HALVED;
	img->planes = NULL;
	return output_take(out, planes, size) ? 0 : 413;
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
	int quality = config->quality, halved = HALVED(img, config);
	if (config->look) {
		const Looks look = { img->planes ? img->planes : img->frame, !img->planes ? LOOK_BGRA : halved ? LOOK_HALVED : LOOK_WHOLE, w, h, img->type == 0xff, { NULL }, seen_together(config->dense) };
		/* Planes already have their colors. And a source with one color for 2 x 2 pixels has no others. */
		const int may_change = !img->planes && !img->shares && config->colors == COLORS_AUTO;
		quality = jpeg_quality(&look, &halved, !may_change ? 0 : img->exact ? MOST_SHARED_EXACT : MOST_SHARED_JPEG, usual_quality(quality, config->dense));
	}
	const JpegSettings settings = {
		.width = w, .height = h, .quality = quality,
		.halved = halved, .effort = config->effort,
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

/* An AVIF file is wanted if it's the smallest. If a WebP file is better, this writes it and changes the target. Planes come from
 * photos, so they don't get here. */
static int
choose_webp(Image *img, Settings *config, Output *out)
{
	int status = 0;
	if (config->exactness != LOSSLESS_NEVER && !img->careful && img->width * img->height <= MOST_LOSSLESS)
		status = encode_if_smaller(config, img, out);
	if (!status && !img->frame)
		img->target = WEBP_OUT;
	return status;
}

static int
is_opaque(const Image *img)
{
	const uint32_t *const pixels = (const uint32_t *) img->frame, n = product(img->height, img->width);
	uint32_t all = ~0u;
	WIDE_LOOP
	for (uint32_t i = 0; i < n; i++) LOOP(writes(i, all) keeps(i <= n) lessens(n - i))
		all &= pixels[i];
	return all >> 24 == 255;
}

/* A PNG file with less than a byte for so many pixels is nearly always shorter than a JPEG file. */
enum { SHORT_PNG = 16 };
/* The smaller one of a PNG and a JPEG file, for somebody who can't show anything newer. Transparent pictures have to be PNG files.
 * Only drawings and screenshots need both. */
static int
write_simple(Image *img, const Settings *config, Output *out)
{
	const uint32_t pixels = product(img->height, img->width);
	const int opaque = is_opaque(img), drawn = has_runs(img->frame, pixels, 75) || palette_art(img->frame, pixels);
	if (opaque && !drawn)
		return write_jpeg(img, config, out);
	img->target = PNG_OUT;
	const int status = write_png(img, config->effort, out);
	/* The plan for the memory has room for one of them. */
	if (status || !opaque || img->careful || out->size < pixels / SHORT_PNG)
		return status;
	Output other = { 0 };
	img->target = JPEG_OUT;
	if (!write_jpeg(img, config, &other) && other.size < out->size) {
		output_clear(out);
		*out = other;
	} else {
		output_clear(&other);
		img->target = PNG_OUT;
	}
	return 0;
}

/* How dense the screen is for this picture. A source can have fewer pixels than somebody asked for, and nothing gets larger. */
static float
real_density(const Image *img, float dense)
PROMISE(needs(object(img, sizeof(Image))) writes())
{
	const float across = img->bound_w ? (float) img->width / img->bound_w : 0, down = img->bound_h ? (float) img->height / img->bound_h : 0;
	const float share = across > down ? across : down;
	return share > 0 && share < 1 ? dense * share : dense;
}

/* Write a picture that is complete. What it was made of is free before that. */
static int
encode_still(Image *img, Settings *config, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(SOURCE_BLOCKS(img))
	needs(ANY_RESULT(img))
	needs(img->target == WEBP_OUT ? !img->whole_colors : img->target == AVIF_OUT || PLANES_FIT(img, config))
	needs(PROFILE(img->profile))
	needs(object(out, sizeof(Output)))
	writes(img->general, pointer(img->src), pointer(img->scratch), pointer(img->filter), pointer(img->frame), pointer(img->planes), img->effort, img->smooth, *config, *out, heap;
		IF_ANY(img->frame); img->chooses: img->target, img->most, img->whole_colors)
	frees(img->src, img->scratch, img->frame, img->planes; FILTER_MEMORY(img->filter))
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter))
	gives(img->target == AVIF_OUT ? SAMPLES_GIVEN(img) :
		given_up(img->planes) && (before(img->frame) == NULL ? ANY_BLOCK(img->frame) : given_up(img->frame)))
)
{
	free_source(img);
	make_short(&img->profile);
	config->dense = real_density(img, config->dense);
	if (img->chooses && img->target == AVIF_OUT && img->frame) {
		/* Only planes have them, and this is about a frame. */
		img->whole_colors = 0;
		if (is_tiny(img->type, img->width, img->height))
			img->target = WEBP_OUT;
	}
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
	case AVIF_OUT:
		if (img->chooses && img->frame) {
			const int status = choose_webp(img, config, out);
			if (status || img->target == WEBP_OUT)
				return status;
		}
		return write_samples(img, out);
	case PNG_OUT:
		return write_png(img, config->effort, out);
	default:
		return img->chooses && img->frame ? write_simple(img, config, out) : write_jpeg(img, config, out);
	}
}

static int
configuration(Settings *config, int both, int ways, int lossless)
{
	const int quality = QUALITY_IN(both);
	*config = (Settings) { quality, lossless, EFFORT_IN(ways), COLORS_IN(ways), LOSSLESS_IN(ways), LOOK_IN(ways), DENSE_IN(both) };
	return both < 0 || quality < 1 || quality > 100 || !WAYS_KNOWN(ways) ? 400 : 0;
}

/* In frees(): everything that a picture can have */
#define IMAGE_MEMORY(img) (img)->src, (img)->scratch, (img)->frame, (img)->planes, (img)->profile.bytes; FILTER_MEMORY((img)->filter)

/* Free everything except for the result, which is the last one now. `exact` is for AVIF files without losses. */
static void
finish(Image *img, Output *out, int status, int exact)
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
	Profile colors = { 0 };
	if (!status && (img->target == AVIF_OUT || img->target == RGBA_OUT)) {
		colors = exact ? img->profile : for_avif(img->profile);
		img->profile = (Profile) { 0 };
	}
	profile_free(&img->profile);
	if (status)
		output_clear(out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h,
		img->frames, img->general, .out = *out, .colors = colors, .most = img->most, .target = img->target };
}

/* ---- Reading ---- */

/* RGBA pixels in the place of a file. What they mean can follow, see take_colors(). */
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
	img->orientation = orientation;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	const size_t size = picture_size(w, h);
	if (img->len < size)
		return 422;
	if ((status = take_colors(img, img->src + size, img->len - size)))
		return status;
	img->len = size;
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
	int w, h;                    /* of each canvas, without what is cut off */
	int file_w, file_h;          /* with that, for sequence_push() */
	int index;                   /* of the next one */
	unsigned loops;
	int pixels, results;         /* what the frames of an animation count together, see frame-sum.h */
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
few_frames(const Animation *a, int w, int h, int frames, const Image *img, int *pixels, int *results)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && object(img, sizeof(Image)) && SIDES(img))
	needs(a == NULL || (ANIMATION(a) && ANIMATION_NEW(a) && a->w == w && a->h == h))
	needs(object(pixels, sizeof(int)) && object(results, sizeof(int)))
	writes(*pixels, *results)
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
	*pixels = sum.pixels;
	*results = sum.results;
	return acceptable_frames(frames, sum.pixels, sum.results);
}

/* Everything but the movie. The frames are those of an animation, or whole pictures that sequence_add() gets. */
static int
sequence_prepare(Sequence *s, Animation *from, int w, int h, int frames, unsigned loops, int orientation)
{
	Image *img = &s->img;
	if (orientation < 1 || orientation > 8)
		return 400;
	img->transpose = orientation >= 5;
	img->orientation = orientation;
	int status = dimensions(img, w, h);
	if (status)
		return status;
	if (!few_frames(from, w, h, frames, img, &s->pixels, &s->results))
		return 413;
	s->file_w = w;
	s->file_h = h;
	/* Frames of a file are only drawn in the part that stays. Others come with everything, see sequence_push(). */
	if (img->cut) {
		if (from)
			animation_part(from, img->part);
		w = img->part.w;
		h = img->part.h;
		img->cut = 0;
	}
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
	return 0;
}

static int
sequence_open(Sequence *s, const Settings *config, Animation *from, int w, int h, int frames, unsigned loops, int orientation)
PROMISE(
	needs(object(s, sizeof(Sequence)) && object(config, sizeof(Settings)))
	needs(from == NULL || (ANIMATION(from) && ANIMATION_NEW(from) && from->w == w && from->h == h))
	needs(RESULT_NONE(&s->img) && s->movie == NULL && s->shrink == NULL && s->index == 0)
	writes(s->w, s->h, s->file_w, s->file_h, s->img.part, s->img.cut, s->loops, s->pixels, s->results, pointer(s->movie), READS_FILE(&s->img), s->img.transpose, s->img.general, s->img.animated, s->img.frames, heap)
	gives(returned || (s->w == w && s->h == h && s->img.frames == frames))
	gives(!returned || ANY_FILTER(s->img.filter))
	gives(!returned || ANY_BLOCK(s->img.frame))
	gives(!returned || missing(s->movie))
	SEQUENCE(gives, s, !returned)
)
{
	const int status = sequence_prepare(s, from, w, h, frames, loops, orientation);
	if (status)
		return status;
	const Image *const img = &s->img;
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
	WIDE_LOOP
	for (uint32_t i = start; i < end; i++)
	LOOP(writes(i, whole(canvas)) keeps(i >= start && i <= end) lessens(end - i))
		canvas[i] = canvas[i] >> 24 ? canvas[i] : 0;
}

/* Draw this part of a canvas in the size of the result. If there are marks, only pixels with one have changed, and transparent ones are zero.
 * Returns where the result is different now. */
static Rect
reduce_frame(Sequence *s, uint8_t *canvas, Rect part, const uint16_t *marks)
{
	Image *const img = &s->img;
	exchanged(img->width, img->height);
	inside(part.y, part.h, s->h, s->w);
	if (s->shrink)
		return shrink_update(s->shrink, canvas, NULL, part, marks, img->frame);
	/* The others remove these colors anyway. */
	if (img->filter && !img->resized && !marks) {
		exchanged(s->w, s->h);
		clear_colors((uint32_t *) canvas, s->w, s->h, part);
	}
	return img->filter ? resize_update(img->filter, canvas, part, img->frame) : copy_update(canvas, img->width, part, img->frame);
}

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
	++s->index;
	if (!movie_remember(s->movie, img))
		return 413;
	exchanged(img->width, img->height);
	if (s->index == 1)
		part = (Rect) { 0, 0, s->w, s->h };
	inside(part.y, part.h, s->h, s->w);
	/* This only compares the canvas with what is on the screen, so it needs no copy. */
	if (marks && !img->filter && !s->shrink && movie_compares(s->movie)) {
		Image now = *img;
		now.frame = bgra;
		return movie_add(s->movie, &now, duration, part, marks, lossy);
	}
	const Rect changed = reduce_frame(s, bgra, part, marks);
	/* Nothing is left of its squares if the pixels get resized or turned. */
	return movie_add(s->movie, img, duration, changed, s->shrink && movie_compares(s->movie) ? s->shrink->marks : NULL,
		s->shrink || img->filter ? (Rect) { 0 } : lossy);
}

static int
sequence_finish(Sequence *s, Output *out)
PROMISE(
	needs(object(s, sizeof(Sequence)) && MOVIE(s->movie) && object(out, sizeof(Output)))
	writes(whole(s->movie), s->index, s->img.frames, *out, heap)
	gives(MOVIE_CHECKED(s->movie))
	gives(returned ? s->index == before(s->index) && s->img.frames == before(s->img.frames) : s->index == s->img.frames && s->index >= 0 && s->index <= MOST_FRAMES)
)
{
	if (s->index != s->img.frames)
		return 422;
	const int status = movie_finish(s->movie, s->loops, out);
	if (!status)
		s->img.frames = s->index = movie_frames(s->movie);
	return status;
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
	/* An app without the writer for WebP files doesn't have this function. */
	if (s->movie)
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
	/* first_frame starts at zero, and all others have marks. */
	needs(a->is_png || a->index == 0 || a->marks)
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
	img->orientation = a->orientation;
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

/* Draw the next frame on the canvas. `part` has all pixels that can change. */
static int
next_canvas(Animation *a, int *duration, Rect *part)
{
	/* The old rectangle can be cleared or restored before the new one is drawn. */
	const Rect old = a->gone ? a->last : (Rect) { 0 };
	const int status = animation_next(a, duration);
	*part = rect_join(old, a->last);
	return status;
}

/* Draw frames, and append them to the movie: up to the end, or up to one with pixels that shrink_update() doesn't know. That one is only drawn, and
 * `duration` and `part` are about it. Proof: separate */
static int
add_frames(Sequence *s, Animation *a, int *duration, Rect *part)
PROMISE(
	needs(ANIMATION(a) && a->marks && object(s, sizeof(Sequence)) && s->w == a->w && s->h == a->h)
	needs(object(duration, sizeof(int)) && object(part, sizeof(Rect)))
	SEQUENCE(needs, s, 1)
	writes(*duration, *part, SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
	gives(ANIMATION_STATE(a) && SEQUENCE_STATE(s))
	gives(returned || s->index == s->img.frames || (s->shrink && IN_CANVAS(*part, s->w, s->h)))
)
{
	int status = 0;
	exchanged(a->w, a->h);
	while (!status && s->index < s->img.frames)
	LOOP(
		writes(status, *duration, *part, SEQUENCE_CHANGES(s); ANIMATION_CHANGES(a))
		keeps(ANIMATION_STATE(a) && SEQUENCE_STATE(s))
		lessens(status ? 0 : s->img.frames - s->index + 1)
	)
	{
		status = next_canvas(a, duration, part);
		if (!status && s->shrink && a->faint)
			return 0;
		if (!status)
			status = sequence_add(s, (uint8_t *) a->canvas, *duration, *part, a->marks, a->webp.lossy ? a->last : (Rect) { 0 });
	}
	return status;
}

/* From now on, the animation marks what changes. If the frames get smaller, that is all that they need. */
static int
prepare_marks(Sequence *s, Animation *a)
{
	exchanged(a->w, a->h);
	exchanged(a->h, MARK_WORDS(a->w));
	a->marks = calloc(planned_each(product(a->h, MARK_WORDS(a->w)) + 1, 2, PLAN_GIF_MARKS(a->w, a->h)));
	if (!a->marks)
		return 413;
	return s->img.filter && a->orientation == 1 && !s->img.pad_x && !s->img.pad_y ? reduce_marks(s, a, 1) : 0;
}

/* Draw all frames, and append them to the movie. This has no promise: the filter can be another one afterwards, and only a proof that sees this code
 * knows which one. */
static int
add_animation(Sequence *s, Animation *a)
{
	int duration, status = prepare_marks(s, a);
	Rect part;
	if (!status)
		status = add_frames(s, a, &duration, &part);
	/* The others need a filter that knows all pixels. */
	if (!status && s->index < s->img.frames) {
		status = reduce_marks(s, a, 0);
		if (!status)
			status = sequence_add(s, (uint8_t *) a->canvas, duration, part, a->marks, a->webp.lossy ? a->last : (Rect) { 0 });
		if (!status)
			status = add_frames(s, a, &duration, &part);
	}
	return status;
}

static int
all_frames(Animation *a, Image *img, const Settings *config, Output *out)
PROMISE(
	needs(ANIMATION(a) && ANIMATION_NEW(a) && a->marks == NULL)
	needs(object(img, sizeof(Image)) && RESULT_NONE(img))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(img->width, img->height, img->source_w, img->source_h, img->frames, img->general, img->animated, *out, whole(shrink_palette), heap, pointer(a->marks), ANIMATION_CHANGES(a))
	gives(img->animated && ANY_BLOCK(a->marks))
)
{
	Sequence s = { .img = *img };
	make_short(&a->profile);
	/* It counts for the size of the result, but still belongs to the animation. */
	s.img.profile = a->profile;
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

/* Whether to write a WebP file without a look at the pixels, if the file has between least and most bytes: whether that is possible, if these differ */
static int
prefers_webp(const uint8_t *file, size_t least, size_t most, int x, int y, int ways)
{
	const Sides s = first_look(file, least);
	if (!s.w)
		return 0;
	if (POINT_IN(x)) {
		/* The result has as many pixels as if the source had only the part that stays. */
		const Sides part = { part_side(s.w, s.h, BOUND_IN(x), BOUND_IN(y)), part_side(s.h, s.w, BOUND_IN(y), BOUND_IN(x)) };
		const int w = bounded(part.w, BOUND_IN(x)), h = bounded(part.h, BOUND_IN(y));
		/* So wide would a picture with as many pixels be that shows everything. */
		return is_tiny(file[0], w, h) || must_hurry(file[0], least, most, s, larger(1, (int) sqrtf((float) w * h * s.w / s.h)), 0, more_time(ways));
	}
	const int w = bounded(s.w, x), h = bounded(s.h, y);
	return is_tiny(file[0], fit_width(s.w, s.h, w, h), fit_height(s.w, s.h, w, h)) || must_hurry(file[0], least, most, s, x, y, more_time(ways));
}

/* Whether a still picture is in a file that loses nothing: PNG, GIF, BMP, or WebP without losses. TIFF files can have JPEG data inside. */
static int
loses_nothing(const uint8_t *file, size_t len)
{
	WebpFile f;
	WebpFrame only;
	if (!len || file[0] != 'R')
		return len && (file[0] == 0x89 || file[0] == 'G' || file[0] == 'B');
	if (webp_file(&f, file, len))
		return 0;
	return f.frames ? !webp_frame(&f, file, &only) && only.picture.lossless : f.still.lossless;
}

/* The quality for AUTO_OUT is that of a WebP file. This much less, an AVIF file looks the same, see like() in pick.mjs. */
#define LIKE_AVIF 10

/* The picture with these numbers, before there is anything of it. type: the first byte of the file */
static inline Image
picture_for(int type, int x, int y, int both, int ways, int hurries, int careful)
{
	const int quality = QUALITY_IN(both), chooses = FORMAT_IN(ways) >= AUTO_OUT && !hurries;
	const int target = hurries ? WEBP_OUT : FORMAT_IN(ways) == AUTO_OUT ? AVIF_OUT : FORMAT_IN(ways) == SIMPLE_OUT ? JPEG_OUT : FORMAT_IN(ways);
	return (Image) { .type = type,
		.bound_w = BOUND_IN(x), .bound_h = BOUND_IN(y), .place_x = POINT_IN(x), .place_y = POINT_IN(y), .frames = 1, .target = target, .careful = careful, .chooses = chooses,
		.kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS,
		.lossless = target == WEBP_OUT && wants_lossless(quality, LOSSLESS_IN(ways)), .whole_colors = target == AVIF_OUT ? WANTS_FINE_AVIF(chooses ? quality - LIKE_AVIF : quality, COLORS_IN(ways)) : target != WEBP_OUT && WANTS_FINE(quality, COLORS_IN(ways)) };
}

/* Convert a file, or pixels with these sides. The data comes from malloc()
 * and is freed. If this fails because memory ran out, a careful attempt in
 * another instance succeeds. ways: the format of the result, and the options, see options.h */
EMSCRIPTEN_KEEPALIVE
const Result *
proxy_convert(uint8_t *data, size_t len, int x, int y, int both, int ways,
	int rw, int rh, int orientation, int kernel, int careful)
PROMISE(
	needs(object(data, len))
	writes(whole(data), last, whole(shrink_palette), heap)
	frees(data)
	gives(missing(last.vector))
)
{
	const int quality = QUALITY_IN(both);
	/* These pictures have no other way than the one for WebP files, from the first row on. */
	const int hurries = FORMAT_IN(ways) == AUTO_OUT && prefers_webp(data, rw ? 0 : len, rw ? 0 : len, x, y, ways);
	Image img = picture_for(rw || !len ? 0 : data[0], x, y, both, ways, hurries, careful);
	img.src = data;
	img.len = len;
	img.general = !!rw;
	const int target = img.target;
	Settings config;
	Output out = { 0 };
	int status = configuration(&config, both, ways, img.lossless);
	if (!BOUNDS_KNOWN(x, y) || target > AVIF_OUT)
		status = 400;
	if (!status && !rw && len > MOST_INPUT)
		status = 413;
	/* Pixels can come from an AVIF file. */
	if (!status && !rw && (target == JPEG_OUT || target == BASELINE_OUT))
		img.exact = loses_nothing(data, len);
	if (!status)
		status = rw ? read_pixels(&img, rw, rh, orientation, kernel) : read_file(&img, &config, &out);
	img.took = time_for_file(img.type, len, (Sides) { img.source_w, img.source_h }, (Sides) { img.width, img.height });
	img.took.more = more_time(ways);
	if (!status && !img.animated)
		status = encode_still(&img, &config, &out);
	finish(&img, &out, status, quality == 100);
	return &last;
}

/* ---- Sources that are still coming ----
 *
 * A large JPEG file becomes a picture while it comes. Nobody else uses the module meanwhile. JavaScript asks for room, puts the next bytes there and lets this go on,
 * until there is a result. Bytes that nobody needs any more make room for others. The result is the same as that of proxy_convert() for the whole file. */

/* So many bytes of a file are here at first. native/test/coming.mjs also makes a module with much less, so that bytes go at every step. */
#ifndef COMING_LEAST
#define COMING_LEAST (192 << 10)
#endif
enum {
	/* Not more than so many: its headers have to fit in, and later what jpeg-reader.c needs at once. */
	COMING_MOST = 8 << 20,
	/* No file has more bytes. See MOST_COMING_BYTES in errors.mjs. */
	COMING_ALL = 1 << 28,
	/* With more pixels, memory can run out, and another attempt begins with the first byte. */
	COMING_PIXELS = 1 << 22,
};
static struct {
	enum { NOTHING_COMES, BEGINS, READS, WAITS } stage;
	Image img;
	Settings config;
	JpegReader *reader;
	size_t room;
	int x, y, both, ways;
} coming;

/* Free everything, also in the middle of a file. */
EMSCRIPTEN_KEEPALIVE
void
coming_end(void)
{
	jpeg_reader_free(coming.reader);
	coming.reader = NULL;
	free_source(&coming.img);
	free_frame(&coming.img);
	profile_free(&coming.img.profile);
	coming.stage = NOTHING_COMES;
}

/* The picture, of which nobody has read anything. hurries: as in proxy_convert(). Returns whether this is possible. */
static int
coming_picture(int hurries)
{
	const Image before = coming.img;
	Image *const img = &coming.img;
	*img = picture_for(0xff, coming.x, coming.y, coming.both, coming.ways, hurries, 0);
	img->src = before.src;
	img->len = before.len;
	img->more = before.more;
	img->told = before.told;
	img->least = before.least;
	if (configuration(&coming.config, coming.both, coming.ways, img->lossless) || coming.config.colors == COLORS_FINE)
		return 0;
	img->may_share = coming.config.colors == COLORS_AUTO;
	return 1;
}

/* Begin, with the same numbers as for proxy_convert(). told: how many bytes there are, or 0. least: so many are sure. Returns whether this is possible. */
EMSCRIPTEN_KEEPALIVE
int
coming_start(size_t told, size_t least, int x, int y, int both, int ways)
{
	coming_end();
	coming.img = (Image) { .more = 1, .told = told, .least = least };
	coming.x = x;
	coming.y = y;
	coming.both = both;
	coming.ways = ways;
	if (!coming_picture(0) || !BOUNDS_KNOWN(x, y) || coming.img.target > AVIF_OUT)
		return 0;
	coming.reader = jpeg_reader_new();
	coming.img.src = malloc(coming.room = COMING_LEAST);
	coming.stage = BEGINS;
	return coming.reader && coming.img.src;
}

/* A place for n more bytes, or NULL if there is none */
EMSCRIPTEN_KEEPALIVE
uint8_t *
coming_room(size_t n)
{
	Image *const img = &coming.img;
	if (coming.stage == NOTHING_COMES || n > COMING_MOST)
		return NULL;
	if (coming.room - img->len < n && coming.reader && coming.stage != BEGINS) {
		const size_t passed = jpeg_reader_passed(coming.reader, img);
		if (passed)
			jpeg_reader_move(coming.reader, img, passed);
	}
	if (coming.room - img->len < n) {
		const size_t room = img->len + n + COMING_LEAST / 2;
		uint8_t *const more = room > COMING_MOST ? NULL : realloc(img->src, room);
		if (!more)
			return NULL;
		img->src = more;
		coming.room = room;
	}
	return img->src + img->len;
}

/* Without the target, a small result or a file whose AVIF file would take too long becomes a WebP file, see prefers_webp(). That can depend on how many bytes the file has.
 * If nobody has said it, it has to be the same for any number. Returns whether it's known. */
static int
coming_format(void)
{
	Image *const img = &coming.img;
	if (FORMAT_IN(coming.ways) != AUTO_OUT)
		return 1;
	const size_t least = img->told ? img->told : img->least, most = img->told ? img->told : COMING_ALL;
	if (!prefers_webp(img->src, least, most, coming.x, coming.y, coming.ways))
		return 1;
	/* With no time for WebP either, only a small result is a reason. */
	return (img->told || prefers_webp(img->src, COMING_ALL, COMING_ALL, coming.x, coming.y, coming.ways)) && coming_picture(1);
}

/* Go on with n more bytes at that place. Returns 0 as long as more are needed, 1 if there is a result, and 2 if only all bytes together will do, also because something
 * is wrong. Then coming_bytes() has those that were here. */
EMSCRIPTEN_KEEPALIVE
int
coming_step(size_t n, int ended)
{
	Image *const img = &coming.img;
	if (coming.stage == NOTHING_COMES || n > coming.room - img->len)
		return 2;
	img->len += n;
	img->more = !ended;
	if (img->least < img->gone + img->len)
		img->least = img->gone + img->len;
	int status = 0;
	if (coming.stage == BEGINS) {
		/* As long as the sides aren't here, nobody knows. */
		const Sides s = first_look(img->src, img->len);
		if (!s.w)
			return ended ? 2 : 0;
		if (!coming_format())
			return 2;
		coming.stage = READS;
	}
	if (coming.stage == READS) {
		status = jpeg_reader_read(coming.reader, img);
		/* Until the first byte goes, there is another way for everything that is rare. */
		if (!img->gone && (status == JPEG_MORE ? ended || (img->width && (uint32_t) img->width * (uint32_t) img->height > COMING_PIXELS) : status))
			return 2;
		if (status == JPEG_MORE && !ended)
			return 0;
		coming.stage = WAITS;
	}
	if (coming.reader && !status && jpeg_reader_unsure(coming.reader, img))
		return ended ? 2 : 0;
	jpeg_reader_free(coming.reader);
	coming.reader = NULL;
	/* How much time is left for the rest depends on the size of the file. So wait for its end if nobody has said it. */
	img->gone += img->len;
	img->len = 0;
	if (!status && !ended && !img->told)
		return 0;
	Output out = { 0 };
	img->took = time_for_file(img->type, ended ? img->gone : img->told, (Sides) { img->source_w, img->source_h }, (Sides) { img->width, img->height });
	img->took.more = more_time(coming.ways);
	if (!status)
		status = encode_still(img, &coming.config, &out);
	finish(img, &out, status == JPEG_MORE ? 422 : status, QUALITY_IN(coming.both) == 100);
	coming.stage = NOTHING_COMES;
	return 1;
}

/* The result, or the bytes that are here: where they are, and how many */
EMSCRIPTEN_KEEPALIVE
const Result *
coming_result(void)
{
	return &last;
}
EMSCRIPTEN_KEEPALIVE
const uint8_t *
coming_bytes(void)
{
	return coming.img.src;
}
EMSCRIPTEN_KEEPALIVE
size_t
coming_length(void)
{
	return coming.img.len;
}

/* There is an AVIF file of these RGBA pixels with so many bytes. What their colors mean is behind them, see take_colors(). Write a WebP file if that is better, see
 * webp-choice.h, or else an empty result. */
EMSCRIPTEN_KEEPALIVE
const Result *
webp_below(uint8_t *data, size_t len, int w, int h, int both, int ways, size_t avif)
{
	Image img = { .width = w, .height = h, .source_w = w, .source_h = h, .frames = 1, .target = WEBP_OUT, .frame = data, .resized = 1, .general = 1 };
	Settings config;
	Output out = { 0 };
	const size_t size = picture_size(w, h);
	/* The AVIF file has taken most of the usual time, so only with more than that is there a longer search. */
	if (more_time(ways) > 0) {
		img.took = time_for_file(0, 0, (Sides) { w, h }, (Sides) { w, h });
		img.took.more = more_time(ways);
	}
	int status = configuration(&config, both, ways, 0);
	if (!status)
		status = take_colors(&img, data + size, len - size);
	if (!status) {
		swap_rb(data, size);
		status = encode_below(&config, &img, avif, &out);
	}
	/* An empty result has no place for it. */
	if (!out.size)
		profile_free(&img.profile);
	finish(&img, &out, status, 0);
	return &last;
}

/* Write a JPEG file with fewer bytes and the same pixels, see jpeg-repack.h. The data comes from malloc() and is freed. */
EMSCRIPTEN_KEEPALIVE
const Result *
proxy_repack(uint8_t *data, size_t len, int ways)
{
	Output out = { 0 };
	RepackedSize s = { 0 };
	const int status = len > MOST_INPUT ? 413 : jpeg_repack(data, len, ways, &out, &s);
	free(data);
	if (status)
		output_clear(&out);
	last = (Result) { status, s.turned ? s.height : s.width, s.turned ? s.width : s.height, s.turned ? s.height : s.width, s.turned ? s.width : s.height, 1, 0, .out = out, .target = JPEG_OUT };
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
	profile_free(&s->img.profile);
	free(s);
}

/* `colors` is as in take_colors(), and only necessary for this call. */
EMSCRIPTEN_KEEPALIVE
Sequence *
sequence_new(int w, int h, int n, unsigned loops, int x, int y, int q, int ways, int orientation, int careful, const uint8_t *colors, size_t size)
PROMISE(needs(object(colors, size)) writes(heap))
{
	if (!BOUNDS_KNOWN(x, y))
		return NULL;
	Sequence *s = calloc(1, planned_constant(sizeof(*s), PLAN_SEQUENCE));
	if (!s)
		return NULL;
	const int target = FORMAT_IN(ways);
	s->img = (Image) { .bound_w = BOUND_IN(x), .bound_h = BOUND_IN(y), .place_x = POINT_IN(x), .place_y = POINT_IN(y), .target = target, .careful = careful, .lossless = target == WEBP_OUT && wants_lossless(q, LOSSLESS_IN(ways)) };
	Settings config;
	if (configuration(&config, q, ways, s->img.lossless) || take_colors(&s->img, colors, size) ||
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
	if (size != picture_size(s->file_w, s->file_h))
		return 422;
	if (s->w != s->file_w || s->h != s->file_h)
		keep_part((uint32_t *) data, s->file_w, s->img.part);
	swap_rb(data, picture_size(s->w, s->h));
	const int status = sequence_add(s, data, duration, (Rect) { 0, 0, s->w, s->h }, NULL, (Rect) { 0 });
	check_sequence(s);
	return status;
}

EMSCRIPTEN_KEEPALIVE
const Result *
sequence_output(Sequence *s)
PROMISE(
	ANY_SEQUENCE(s)
	writes(last, whole(s->movie), s->index, s->img.frames, heap)
	gives(missing(last.vector))
)
{
	const Image *img = &s->img;
	Output out = { 0 };
	int status = sequence_finish(s, &out);
	if (!status && img->profile.size && img->target == WEBP_OUT)
		status = add_rgb_profile(&img->profile, img->width, img->height, &out);
	if (status)
		output_clear(&out);
	last = (Result) { status, img->width, img->height, img->source_w, img->source_h, img->frames, 1, .out = out, .target = img->target };
	check_sequence(s);
	return &last;
}

/* ---- SVG files ---- */

/* Convert an SVG file. `needed` is from svg.h. Without DRAW_PIXELS, there is no
 * output but the size and the cleaned file. The data comes from malloc() and is
 * freed. */
EMSCRIPTEN_KEEPALIVE
const Result *
svg_convert(uint8_t *data, size_t len, int x, int y, int both, int ways, int needed)
PROMISE(
	needs(object(data, len))
	writes(last, heap)
	frees(data)
	gives(ANY_BLOCK(last.vector))
)
{
	const int quality = QUALITY_IN(both), automatic = FORMAT_IN(ways) == AUTO_OUT, chooses = FORMAT_IN(ways) >= AUTO_OUT;
	const int target = automatic ? AVIF_OUT : chooses ? JPEG_OUT : FORMAT_IN(ways);
	Image img = { .type = '<', .exact = 1, .bound_w = x, .bound_h = y, .frames = 1, .target = target, .general = 1, .chooses = chooses, .lossless = target == WEBP_OUT && wants_lossless(quality, LOSSLESS_IN(ways)) };
	Settings config;
	Output out = { 0 };
	Drawing g = { 0 };
	int status = 400;
	if (BOUNDS_KNOWN(x, y))
		status = open_drawing(&g, (char *) data, len, x, y, needed);
	else
		free(data);
	if (!status && needed != DRAW_VECTOR)
		status = g.status;
	img.width = g.width;
	img.height = g.height;
	img.source_w = g.original_width;
	img.source_h = g.original_height;
	if (!status && needed & DRAW_PIXELS) {
		img.frame = (uint8_t *) g.pixels;
		g.pixels = NULL;
		img.took = time_for_drawing(g.work, g.rows, (Sides) { g.width, g.height });
		img.took.more = more_time(ways);
		if (automatic && drawing_must_hurry(g.work, g.rows, (Sides) { g.width, g.height }, img.took.more))
			img.target = WEBP_OUT;
		status = configuration(&config, both, ways, img.lossless);
		if (!status)
			status = encode_still(&img, &config, &out);
	}
	finish(&img, &out, status, quality == 100);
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

/* An animated WebP or PNG file, whose frames get the size of the result. There is no movie. */
typedef struct {
	Animation from;
	Sequence to;
} MovieSource;

EMSCRIPTEN_KEEPALIVE
void
movie_close(MovieSource *m)
{
	if (!m)
		return;
	sequence_close(&m->to);
	animation_close(&m->from);
	free(m);
}

/* The words for the caller: those of gif_open(), and where the bytes are that say what the colors mean, and how many. After a failure, the
 * first one is the status. */
enum { MOVIE_META = 10 };

/* Like gif_open() and gif_next(). The file stays where it is until movie_close(). `meta` can be in the same block, but not in the file.
 * The bytes for the colors stay as long. They depend on the quality of the result, see finish(). */
EMSCRIPTEN_KEEPALIVE
MovieSource *
movie_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta, int quality)
{
	MovieSource *const m = calloc(1, planned_constant(sizeof(*m), PLAN_SEQUENCE));
	if (!m) {
		meta[0] = 413;
		return NULL;
	}
	Animation *const a = &m->from;
	Image *const img = &m->to.img;
	img->bound_w = BOUND_IN(x);
	img->bound_h = BOUND_IN(y);
	img->place_x = POINT_IN(x);
	img->place_y = POINT_IN(y);
	int status = animation_open(a, src, len, 1);
	if (!status)
		status = sequence_prepare(&m->to, a, a->w, a->h, a->frames, a->plays, a->orientation);
	if (!status)
		status = prepare_marks(&m->to, a);
	if (status) {
		meta[0] = status;
		movie_close(m);
		return NULL;
	}
	make_short(&a->profile);
	if (quality != 100)
		a->profile = for_avif(a->profile);
	memcpy(meta, ((const uint32_t[MOVIE_META]) { img->source_w, img->source_h, a->frames, a->plays, img->width, img->height,
		m->to.pixels, m->to.results, (uintptr_t) a->profile.bytes, a->profile.size }), MOVIE_META * sizeof(*meta));
	return m;
}

/* Returns the next frame as RGBA pixels, or NULL. They stay until the next call. The words for the caller are those of gif_next(). */
EMSCRIPTEN_KEEPALIVE
const uint8_t *
movie_next(MovieSource *m, unsigned index, uint32_t *meta)
{
	Animation *const a = &m->from;
	Sequence *const s = &m->to;
	int duration = 0;
	Rect part;
	int status = index != (unsigned) a->index ? 500 : next_canvas(a, &duration, &part);
	/* The other way is only for pixels that are opaque or transparent. */
	if (!status && s->shrink && a->faint)
		status = reduce_marks(s, a, 0);
	meta[0] = status ? status : duration;
	if (status)
		return NULL;
	const Rect r = reduce_frame(s, (uint8_t *) a->canvas, index ? part : (Rect) { 0, 0, a->w, a->h }, a->marks);
	meta[1] = r.y;
	meta[2] = r.y + r.h;
	return s->img.frame;
}

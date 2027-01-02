/* Shared scanline decoder / encoder interface. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "cut.h"
#include "exif.h"
#include "geometry.h"
#include "options.h"
#include "lines.h"
#include "output.h"
#include "profile.h"
#include "resize.h"
#include "took.h"
#ifdef CBMC
#include "proofs/memory/webp-written.h"
#endif

typedef struct {
	uint8_t *src;                /* the file, which belongs to the picture */
	size_t len;
	/* A source that is still coming, see arriving.h. `more`: what is here isn't all. `gone`: so many bytes in front of these aren't here any more.
	 * `told`: how many there are in all, or 0 if nobody has said it. But there are at least so many. */
	int more;
	size_t gone, told, least;
	int type;                    /* its first byte, or 0 for pixels */
	int lossless;
	int animated;
	int bound_w, bound_h;
	/* Where the part of the picture is that the result shows, see POINT_IN(), or 0 for all of it */
	int place_x, place_y;
	/* This part, before the picture is turned. `cut`: it isn't everything, and the rest is still there. */
	Rect part;
	int cut;
	int source_w, source_h, frames;
	int transpose;               /* The sides of the result get exchanged. */
	int orientation;             /* like in EXIF data, or 0 if nobody looked for it */
	int target, general;
	uint32_t again;              /* how many groups of codes in a WebP file were read again */
	/* After a lack of memory: use the ways for which Claims.lean promises
	 * that there is enough. They are slower, or lead to larger files. */
	int careful;
	int smooth;                  /* a still WebP picture: see Guess */
	enum Effort effort;          /* what the caller wants, for a still WebP picture. Others look at the Settings. */
	Took took;                   /* for a file without losses */
	int resized;
	int mixed;                   /* planes: whether a color comes from several ones of the file */
	int width;
	int height;
	unsigned pad_x;
	unsigned pad_y;
	enum Kernel kernel;
	uint8_t *frame;
	/* Instead of the frame: brightness, then both colors. Each plane has complete
	 * blocks of 16 × 16 pixels, as vp8_add_planes() and jpeg_write_planes() take
	 * them. Colors have half the size, unless this is for a JPEG file with fine ones. */
	uint8_t *planes;
	int whole_colors;
	/* Whether a JPEG file that keeps its size may leave the result one color for 2 × 2 pixels if it has no more itself. Its reader
	 * says whether that is so. */
	int may_share, shares;
	int exact;                   /* for a JPEG file: whether the source is of a kind that loses nothing */
	/* Where colors are mixed, mix those of pixels, and not the planes of a file: the two are
	 * different next to strong colors. */
	int only_pixels;
	int chooses;                 /* The target is AVIF_OUT, but a WebP file is as good if it's smaller. Or JPEG_OUT, but not for drawings. */
	uint32_t most;               /* If it isn't 0: with a longer AVIF file, a WebP file without losses is worth a try. */
	uint8_t *scratch;
	Filter *filter;
	Profile profile;
} Image;

/* In promises: the sides of the result, and the memory for it. The planes consist
 * of complete macroblocks. */
#define SIDES(img) ((img)->width >= 1 && (img)->width <= MOST_SAMPLES && (img)->height >= 1 && (img)->height <= MOST_SAMPLES)
#define FRAME(img) (SIDES(img) && RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) <= 1 << 26 && object((img)->frame, 4 * RESULT_PIXELS(img)))
#define RESULT_PIXELS(img) PRODUCT((img)->width, (img)->height)
#define PLANES(img) (SIDES(img) && PLANES_BYTES(img) >= 1 && PLANES_BYTES(img) <= 3 << 26 && object((img)->planes, PLANES_BYTES(img)))
#define PLANES_BYTES(img) (PRODUCT(((img)->height + 15) & ~15, ((img)->width + 15) & ~15) / 2 * ((img)->whole_colors ? 6 : 3))
static inline uint32_t
planes_bytes(const Image *img)
PROMISE(needs(object(img, sizeof(Image)) && SIDES(img)) writes() gives(returned == PLANES_BYTES(img) && returned >= 1 && returned <= 3 << 26))
{
	return product((img->height + 15) & ~15, (img->width + 15) & ~15) / 2 * (img->whole_colors ? 6 : 3);
}

/* In promises: a filter whose result is this picture */
#define FILTER_OF(img) (FILTER((img)->filter) && PRODUCT((img)->filter->out_w, (img)->filter->out_h) == RESULT_PIXELS(img))
#define FILTER_SIDES_OF(img) (RESULT_W((img)->filter) == (img)->width && RESULT_H((img)->filter) == (img)->height)
#define ANY_FILTER(f) ((f) == NULL || (object(f, sizeof(Filter)) && FILTER_OWNED(f)))

/* In promises: every block that a picture can have at any time, except for its profile. None
 * of them has to be there. */
#define SOURCE_BLOCKS(img) (ANY_BLOCK((img)->src) && ANY_BLOCK((img)->scratch) && ANY_FILTER((img)->filter))
#define RESULT_BLOCKS(img) (ANY_BLOCK((img)->frame) && ANY_BLOCK((img)->planes))
/* What becomes a file: the frame, or the planes instead of it */
#define RESULT(img) ((img)->planes == NULL ? FRAME(img) : PLANES(img) && (img)->frame == NULL)
#define ANY_RESULT(img) ((img)->planes != NULL ? PLANES(img) && (img)->frame == NULL : (img)->frame == NULL || FRAME(img))
/* Nobody has read the file yet. */
#define RESULT_NONE(img) (missing((img)->frame) && missing((img)->filter) && missing((img)->planes) && missing((img)->scratch))
/* In gives(): a writer can have freed it, or replaced planes by a frame. */
#define RESULT_USED(img) (used_up((img)->planes) && (before((img)->frame) == NULL ? ANY_BLOCK((img)->frame) : used_up((img)->frame)))

/* How to write a result. prepare_encoding() can choose the lossless way for an
 * animation, and encode_webp() for a still picture, if that is likely to take
 * fewer bytes. */
typedef struct {
	int quality;                 /* 1 to 100 */
	int lossless;                /* only for WebP: exactly the same pixels, also if that was decided on the way */
	/* What the caller wants, see options.h */
	enum Effort effort;
	enum Fineness colors;
	enum Exactness exactness;
	int look;                    /* A still picture gets the quality that it needs, and the one above only if it's too small for a guess. With LOOK_DONE, that is the one above. */
	float dense;                 /* how dense the screen is, for `look`: see look.h. 0 is a usual one. */
} Settings;
enum { LOOK_DONE = 2 };
/* Whether thin colored lines and edges matter more than time and bytes. From this quality on, they do, unless the caller says something else. */
enum { FINE_QUALITY = 90 };
#define WANTS_FINE(quality, colors) ((colors) == COLORS_FINE || ((colors) == COLORS_AUTO && (quality) >= FINE_QUALITY))
static inline int
wants_fine(int quality, enum Fineness colors)
{
	return WANTS_FINE(quality, colors);
}
/* The same for AVIF files from photos. Below this quality, colors of half the size take less time and as many bytes. */
enum { FINE_AVIF_QUALITY = 75 };
#define WANTS_FINE_AVIF(quality, colors) ((colors) == COLORS_FINE || ((colors) == COLORS_AUTO && (quality) >= FINE_AVIF_QUALITY))
/* Whether a WebP file has to be lossless */
static inline int
wants_lossless(int quality, enum Exactness exactness)
{
	return exactness == LOSSLESS_ALWAYS || (exactness == LOSSLESS_AUTO && quality == 100);
}
/* Whether a picture with few colors becomes lossless without a comparison. That is usually smaller, and nothing mixes them. */
static inline int
keeps_palettes(const Settings *config)
PROMISE(needs(object(config, sizeof(Settings))) writes())
{
	return config->exactness != LOSSLESS_NEVER && (config->quality >= FINE_QUALITY || config->colors == COLORS_FINE);
}

/* What the caller wants. Returns an HTTP status, or 0. */
static inline int
configuration(Settings *config, int both, int ways, int lossless)
{
	const int quality = QUALITY_IN(both);
	*config = (Settings) { quality, lossless, EFFORT_IN(ways), COLORS_IN(ways), LOSSLESS_IN(ways), LOOK_IN(ways), DENSE_IN(both) };
	return both < 0 || quality < 1 || quality > 100 || !WAYS_KNOWN(ways) ? 400 : 0;
}

/* In promises: how long the sides of a source can be. Those of an animation and of a BMP file aren't longer than those of a result. */
#define SOURCE_SIDE(pixels) ((pixels) > MOST_PIXELS ? MOST_SOURCE : MOST_SAMPLES)
/* And why a picture with these sides gets 413. docs/api.md has the same numbers. Unless the source is
 * too large, the size of the result is already there. */
#define SIZE_TOO_LARGE(img, w, h, pixels) ((w) > SOURCE_SIDE(pixels) || (h) > SOURCE_SIDE(pixels) || (uint32_t) (w) * (uint32_t) (h) > (uint32_t) (pixels) || \
	((pixels) > MOST_PIXELS && ((img)->width > MOST_SAMPLES || (img)->height > MOST_SAMPLES)) || RESULT_TOO_LARGE(img))
#define RESULT_TOO_LARGE(img) ((uint32_t) (img)->width * (uint32_t) (img)->height > (uint32_t) ((img)->lossless ? MOST_LOSSLESS : MOST_RESULT))
/* A result is never larger than its source. So a source with fewer pixels than any limit never gets 413. */
#define SOURCE_TOO_LARGE(w, h, pixels) ((w) > MOST_SAMPLES || (h) > MOST_SAMPLES || (uint32_t) (w) * (uint32_t) (h) > (uint32_t) (pixels) || \
	(uint32_t) (w) * (uint32_t) (h) > MOST_LOSSLESS)
/* In promises: what dimensions_limit() finds out, and what it has to know before */
#define FINDS_SIDES(img) (img)->source_w, (img)->source_h, (img)->width, (img)->height, (img)->resized, (img)->part, (img)->cut
#define TURN_OF(img) (img)->transpose, (img)->orientation
/* The part of a picture with w x h pixels that stays. The result never has more pixels in any direction. */
#define STAYS_IN(img, w_, h_) ((img)->part.w >= 1 && (img)->part.h >= 1 && IN_CANVAS((img)->part, w_, h_) && (w_) <= MOST_SOURCE && (h_) <= MOST_SOURCE && \
	((img)->cut || PART_WHOLE(img, w_, h_)))
#define PART_WHOLE(img, w_, h_) ((img)->part.x == 0 && (img)->part.y == 0 && (img)->part.w == (w_) && (img)->part.h == (h_))
/* Check the size of the source, and choose that of the result. Returns 0, 413 if one of them is too large, or 422 if a
 * side has no pixels. */
int dimensions_limit(Image *img, int w, int h, int pixels)
PROMISE(
	needs(object(img, sizeof(Image)) && pixels >= 1)
	writes(FINDS_SIDES(img))
	gives(returned || (w >= 1 && w <= SOURCE_SIDE(pixels) && h >= 1 && h <= SOURCE_SIDE(pixels) && SIDES(img)))
	gives(returned || pixels > 1 << 26 || PRODUCT(w, h) <= 1 << 26)
	gives(returned || (img->source_w == (img->transpose ? h : w) && img->source_h == (img->transpose ? w : h)))
	gives(returned == 0 || returned == 413 || w < 1 || h < 1)
	gives(returned != 413 || SIZE_TOO_LARGE(img, w, h, pixels))
	gives(returned != 413 || SOURCE_TOO_LARGE(w, h, pixels))
	gives(returned || (STAYS_IN(img, w, h) && (!img->cut || img->place_x)))
	gives(returned || (img->resized != 0) == (img->part.w != img->width || img->part.h != img->height))
	gives(returned || (img->width <= img->part.w && img->height <= img->part.h))
);
int dimensions(Image *img, int w, int h)
PROMISE(
	needs(object(img, sizeof(Image)))
	writes(FINDS_SIDES(img))
	gives(returned || (w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && SIDES(img)))
	gives(returned || (img->source_w == (img->transpose ? h : w) && img->source_h == (img->transpose ? w : h)))
	gives(returned == 0 || returned == 413 || w < 1 || h < 1)
	gives(returned != 413 || SIZE_TOO_LARGE(img, w, h, MOST_PIXELS))
	gives(returned != 413 || SOURCE_TOO_LARGE(w, h, MOST_PIXELS))
	gives(returned || (STAYS_IN(img, w, h) && (!img->cut || img->place_x)))
	gives(returned || (img->resized != 0) == (img->part.w != img->width || img->part.h != img->height))
	gives(returned || (img->width <= img->part.w && img->height <= img->part.h))
);
/* The pixels up to the last one of a picture whose rows are so many bytes apart */
unsigned palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int count_clear)
PROMISE(
	needs(w >= 0 && w <= 1 << 26 && h >= 1 && h <= MOST_SAMPLES && stride >= 0 && stride <= 1 << 15)
	needs(PRODUCT(h - 1, stride) <= 1 << 28 && object(bgra, PRODUCT(h - 1, stride) + 4 * w))
	writes()
);
/* The places which has_runs() compares with the pixel behind them */
enum { RUN_PLACES = 256 };
static inline size_t
run_place(size_t count, unsigned i)
{
	/* A fixed stride samples just the row boundaries on 256x256 icons.
	 * Jitter within each of 256 strata using a permutation of [0, 255]. */
	const size_t span = (count - 1) >> 8, rest = (count - 1) & 255;
	/* (count - 1) * i >> 8, but these products fit for all pictures. */
	return span * i + (rest * i >> 8) + (span * ((i * 159 + 73) & 255) >> 8);
}
int palette_art(const uint8_t *bgra, size_t pixels)
PROMISE(needs(pixels <= 1 << 26 && object(bgra, 4 * pixels)) writes());
int has_runs(const uint8_t *pixels, size_t count, unsigned percent)
PROMISE(needs(count <= 1 << 26 && object(pixels, 4 * count)) writes());
/* In promises: what is left of a picture with w x h pixels. Its filter gets everything, but passes over the rest. */
#define CUT_W(img, w_) ((img)->cut ? (img)->part.w : (w_))
#define CUT_H(img, h_) ((img)->cut ? (img)->part.h : (h_))
#define FILTER_FOR(img, w_, h_) ((img)->filter->w == CUT_W(img, w_) && (img)->filter->h == CUT_H(img, h_) && \
	(img)->filter->left == ((img)->cut ? (img)->part.x : 0) && (img)->filter->skip == ((img)->cut ? (img)->part.y : 0))
/* Get the frame, and a filter if a picture with w x h pixels has to be reduced,
 * cut or turned. Every reader has sizes that resizable() accepts, see Sizes in Claims.lean. Then only a lack of memory
 * leads to 413.
 * Proof: separate */
int prepare(Image *img, int w, int h, int orientation, int alpha)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && img->filter == NULL)
	needs(!img->cut || STAYS_IN(img, w, h))
	writes(img->width, img->height, pointer(img->frame), pointer(img->filter), heap)
	gives(returned ? img->frame == NULL && ANY_FILTER(img->filter) :
		FRAME(img) && (img->filter == NULL ? img->width == w && img->height == h : FILTER_OF(img) && FILTER_FOR(img, w, h)))
	gives(returned || img->filter != NULL || (orientation == 1 && !img->cut && before(img->width) == w && before(img->height) == h))
	gives(returned || img->filter == NULL || FILTER_SIDES_OF(img))
	gives(returned || !img->animated || img->filter == NULL || missing(img->filter->repeats))
	gives(returned == 0 || (returned == 413 && (heap_can_fail ||
		!RESIZABLE(CUT_W(img, w), CUT_H(img, h), before(img->width), before(img->height), orientation, (int) img->pad_x, (int) img->pad_y))))
);
/* Allocate the frame for the result. Its content is undefined for a still. */
int new_frame(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img))
	writes(pointer(img->frame), heap)
	gives(returned ? img->frame == NULL : FRAME(img))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
);
/* The frame, or the planes instead of it */
void free_frame(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_BLOCKS(img))
	writes(pointer(img->frame), pointer(img->planes), heap)
	frees(img->frame, img->planes)
	gives(gone(before(img->frame)) && gone(before(img->planes)) && missing(img->frame) && missing(img->planes))
);
/* Everything else, once that is complete */
void free_source(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && SOURCE_BLOCKS(img))
	writes(pointer(img->src), pointer(img->scratch), pointer(img->filter), heap)
	frees(img->src, img->scratch; FILTER_MEMORY(img->filter))
	gives(missing(img->src) && missing(img->scratch) && missing(img->filter))
);
int prepare_planes(Image *img, int orientation)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img))
	writes(img->width, img->height, pointer(img->planes), heap)
	gives(img->width == (orientation >= 5 ? before(img->height) : before(img->width)))
	gives(img->height == (orientation >= 5 ? before(img->width) : before(img->height)))
	gives(returned ? img->planes == NULL : PLANES(img))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
);
/* Only this part of a picture with w columns stays, at the start of the same memory. */
void keep_part(uint32_t *pixels, int w, Rect part)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && part.w >= 1 && part.w <= w && part.x >= 0 && part.x <= w - part.w)
	needs(part.h >= 1 && part.h <= MOST_SOURCE && part.y >= 0 && part.y <= MOST_SOURCE - part.h)
	needs(PRODUCT(part.y + part.h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(part.y + part.h, w)))
	writes(whole(pixels))
);
/* Make the frame from the pixels in img->scratch. If nothing has to change,
 * they become the frame. */
int from_pixels(Image *img, int w, int h, int orientation, int alpha)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && img->filter == NULL)
	needs(w >= 1 && w <= MOST_SOURCE && h >= 1 && h <= MOST_SOURCE)
	needs(PRODUCT(w, h) <= 1 << 26 && object(img->scratch, 4 * PRODUCT(w, h)))
	needs(!img->cut || STAYS_IN(img, w, h))
	writes(img->width, img->height, img->kernel, img->cut, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap; img->cut: whole(img->scratch))
	gives(!before(img->cut) && orientation == 1 && w == before(img->width) && h == before(img->height) ?
		!returned && points(img->frame, before(img->scratch)) && img->scratch == NULL && img->filter == NULL && img->width == w && img->height == h :
		points(img->scratch, before(img->scratch)) && ANY_FILTER(img->filter) && (returned ? img->frame == NULL : FRAME(img)))
	gives(returned == 0 || (returned == 413 && (heap_can_fail ||
		!RESIZABLE(before(img->cut) ? img->part.w : w, before(img->cut) ? img->part.h : h, before(img->width), before(img->height), orientation, (int) img->pad_x, (int) img->pad_y))))
);
/* The palette for the planes of a GIF file, for the proofs of gif.c */
#ifndef PALETTE_VARIABLES
#define PALETTE_VARIABLES
#endif
/* Only gif.c knows why it returns 413. */
#ifndef GIF_REFUSES
#define GIF_REFUSES(img, status) 1
#endif
/* In promises: a file which nobody has read yet, and what reading it changes */
#define NEW_FILE(img) needs(object(img, sizeof(Image)) && (img)->len <= 1 << 28 && object((img)->src, (img)->len)) \
	needs((img)->frame == NULL && (img)->filter == NULL && (img)->scratch == NULL)
#define READS_FILE(img) FINDS_SIDES(img), (img)->kernel, \
	pointer((img)->frame), pointer((img)->filter), pointer((img)->scratch)
/* Write a WebP file. Unless there are planes, a lossy one can also become lossless, see webp-choice.h.
 * The frame or the planes are free then, unless it fails. */
int encode_webp(const Settings *config, Image *img, Output *out)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100 && object(img, sizeof(Image)) && !img->whole_colors && object(out, sizeof(Output)))
	needs(RESULT(img))
	writes(pointer(img->frame), pointer(img->planes), img->effort, img->smooth, *out, heap; IF_ANY(img->frame))
	frees(img->frame, img->planes)
	gives(RESULT_USED(img))
);
/* Look for the quality that the picture needs, unless it's known or the caller has chosen one. A file without losses needs none, so this waits
 * until something else does. */
void settle_quality(Settings *config, const Image *img)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100 && object(img, sizeof(Image)) && !img->whole_colors && RESULT(img))
	writes(config->quality, config->look)
	gives(config->quality >= 1 && config->quality <= 100)
);
/* How many colors there are, or 0 if there are more than 64, or 255 in an SVG file */
unsigned small_palette(const Image *img)
PROMISE(needs(object(img, sizeof(Image)) && FRAME(img)) writes());
/* Without a frame, the lossy encoder stays. */
void prepare_encoding(const Image *img, Settings *config)
PROMISE(
	needs(object(img, sizeof(Image)) && object(config, sizeof(Settings)) && (img->frame == NULL || FRAME(img)))
	writes(*config)
);
/* In promises: no reader has said yet that a picture is turned, or that its last column and row are incomplete. */
#define UPRIGHT(img) (!(img)->transpose && UNPADDED(img))
#define UNPADDED(img) (!(img)->pad_x && !(img)->pad_y)
/* Convert an animation, or read the only frame like a still picture. */
int convert_gif(Image *img, const Settings *config, Output *out)
PROMISE(
	NEW_FILE(img)
	needs(UPRIGHT(img))
	needs(object(config, sizeof(Settings)) && object(out, sizeof(Output)))
	writes(READS_FILE(img), img->frames, img->animated, *out, heap PALETTE_VARIABLES)
	gives(ANY_BLOCK(img->scratch) && ANY_FILTER(img->filter))
	gives(returned || img->animated ? ANY_BLOCK(img->frame) : FRAME(img))
	gives(GIF_REFUSES(img, returned))
);
/* Read a GIF file like a still picture, even if there are more frames. */
int read_first_frame(Image *img)
PROMISE(
	NEW_FILE(img)
	needs(UPRIGHT(img))
	writes(READS_FILE(img), heap PALETTE_VARIABLES)
	gives(ANY_BLOCK(img->scratch) && ANY_FILTER(img->filter))
	gives(returned ? ANY_BLOCK(img->frame) : FRAME(img))
	gives(GIF_REFUSES(img, returned))
);
/* AVIF_OUT, or a WebP file if that is probably smaller, or if there is too little time. No Image has this target. */
#define AUTO_OUT 6
/* The same for JPEG_OUT, or a PNG file */
#define SIMPLE_OUT 7
/* What codec.c writes. Its status can also be 409, for an animation which needs a different
 * writer. AVIF_OUT is what the writer in the module for AVIF takes: planes in the way of a JPEG file, if the reader has
 * them, or RGBA pixels. */
enum Target { WEBP_OUT, PNG_OUT, JPEG_OUT, BASELINE_OUT, RGBA_OUT, AVIF_OUT };
/* Whether the readers may make planes with the samples of a JPEG file */
#define TAKES_PLANES(target) ((target) == JPEG_OUT || (target) == BASELINE_OUT || (target) == AVIF_OUT)
/* What JavaScript gets for AVIF_OUT, next to the bit for `general`. See writeAvif(). */
enum Given { GIVES_HALVED = 2, GIVES_WHOLE = 4 };
/* What codecs.c changes in its own proofs */
#ifndef STILL_VARIABLES
#define STILL_VARIABLES
#endif
/* In promises: what reading a whole picture changes, and what it has then. There is a frame, or
 * planes instead of it. After a failure, there can be any part of them. For some readers, all
 * numbers about the size are one thing. */
#define STILL_CHANGES(img) READS_FILE(img), FIELDS(img, width, pad_y), \
	pointer((img)->planes), TURN_OF(img), (img)->general, (img)->again, (img)->profile
/* Only a reader with permission can change from one color per pixel to shared colors.
 * In that case it must tell the writer, even when it was called through the TIFF reader. */
#define COLOR_GRID(img) ((img)->whole_colors == before((img)->whole_colors) ? (!(img)->shares || (img)->shares == before((img)->shares)) : \
	((img)->may_share && before((img)->whole_colors) && !(img)->whole_colors && (img)->shares == 1))
#define STILL_READ(img) \
	gives(COLOR_GRID(img)) \
	gives(ANY_FILTER((img)->filter)) \
	gives(returned ? ANY_BLOCK((img)->planes) : (img)->planes == NULL || PLANES(img)) \
	gives(returned ? ANY_BLOCK((img)->frame) : (img)->planes != NULL ? missing((img)->frame) : FRAME(img)) \
	gives(PROFILE_THEN((img)->profile))
#define READS_STILL(img) \
	NEW_FILE(img) \
	needs((img)->planes == NULL && ((img)->target != WEBP_OUT || !(img)->whole_colors)) \
	needs(PROFILE((img)->profile)) \
	writes(STILL_CHANGES(img), heap STILL_VARIABLES) \
	STILL_READ(img) \
	gives(ANY_BLOCK((img)->scratch))
/* In promises: a JPEG file. Its reader doesn't look at the padding from before, and can leave some together with mixed colors. */
#define JPEG_FILE(img) ((img)->len >= 3 && (img)->src[0] == 0xff && (img)->src[1] == 0xd8 && (img)->src[2] == 0xff)
/* Read a file of any other kind. 416 means that it is an animation. */
int decode_still(Image *img)
PROMISE(
	READS_STILL(img)
	needs(UNPADDED(img) || JPEG_FILE(img))
	writes(img->mixed, img->whole_colors, img->shares)
	gives(img->mixed == before(img->mixed) || UNPADDED(img) || JPEG_FILE(img))
);
int decode_tiff(Image *img) PROMISE(READS_STILL(img) writes(img->mixed, img->whole_colors, img->shares));
/* The same for a JPEG file */
int read_jpeg(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && object(img->src, img->len) && RESULT_NONE(img))
	needs(PROFILE(img->profile))
	writes(STILL_CHANGES(img), img->mixed, img->whole_colors, img->shares, heap)
	STILL_READ(img)
	gives(missing(img->scratch))
);
/* and for a PNG file, which never becomes planes. */
#ifndef PNG_WRITES
#define PNG_WRITES
#define PNG_ENDS_AS(gives, status)
#endif
/* A PNG file with sides and pixels up to these never gets 413 because of its size. All other limits are above this one. */
#define PNG_SIDE(d, i) (16777216u * (d)[i] + 65536u * (d)[(i) + 1] + 256u * (d)[(i) + 2] + (d)[(i) + 3])
#define PNG_TOO_MANY(img) ((img)->len < 24 || PNG_SIDE((img)->src, 16) > 8192 || PNG_SIDE((img)->src, 20) > 8192 || \
	PNG_SIDE((img)->src, 16) * PNG_SIDE((img)->src, 20) > MOST_RARE_PIXELS)
int read_png(Image *img)
PROMISE(
	NEW_FILE(img)
	needs(PROFILE(img->profile) && UNPADDED(img))
	writes(READS_FILE(img), TURN_OF(img), img->profile, heap PNG_WRITES)
	gives(returned != 413 || heap_can_fail || PNG_TOO_MANY(img))
	PNG_ENDS_AS(gives, returned)
	gives(returned ? ANY_BLOCK(img->frame) : FRAME(img))
	gives(ANY_BLOCK(img->scratch) && ANY_FILTER(img->filter) && PROFILE_THEN(img->profile))
);
/* In promises: the file has this profile now. That is what `Profiled` in proofs/Spec/WebpProfile.lean asks for, for the byte at output_place: it is one of
 * the first chunk, of the profile, or one from further ahead in the old file, whose place has to be output_source then. A file without the
 * first chunk (VP8X), which only stills can be, gets one, and 18 more bytes. The promise says nothing about that. */
#define PROFILE_ROOM(p) (8 + (p)->size + ((p)->size & 1))
#define WITH_PROFILE(o, p, w, h) ( \
	(uint32_t) output_place == 20 ? output_source != 20 || before((o)->size) <= 20 || (o)->seen == (before((o)->source) | 32) : \
	(uint32_t) output_place < 30 ? (o)->seen == WEBP_CANVAS((uint32_t) output_place, (uint32_t) (o)->size, 0u, (uint32_t) (w), (uint32_t) (h)) : \
	(uint32_t) output_place < 38 ? (o)->seen == WEBP_PROFILE((uint32_t) output_place - 30, (uint32_t) (p)->size) : \
	(uint32_t) output_place - 38 < (p)->size ? (o)->seen == (p)->bytes[(uint32_t) output_place - 38] : \
	(uint32_t) output_place < 30 + PROFILE_ROOM(p) ? (o)->seen == 0 : \
	(uint32_t) output_source < 30 || (uint32_t) output_place - PROFILE_ROOM(p) != (uint32_t) output_source || (o)->seen == before((o)->source))
/* Insert a profile into a WebP file. */
int add_rgb_profile(const Profile *profile, int w, int h, Output *file)
PROMISE(
	needs(object(profile, sizeof(Profile)) && profile->size > 0 && PROFILE(*profile) && object(file, sizeof(Output)))
	writes(*file, heap)
	gives(returned || file->size == before(file->size) + PROFILE_ROOM(profile) + 18 ||
		(file->size == before(file->size) + PROFILE_ROOM(profile) && WITH_PROFILE(file, profile, w, h)))
);
/* In promises: is this a profile that a result can have? See fitsProfile in Spec/Files.lean. */
#define FITS_PROFILE(p, n) ((n) >= 132 && (n) <= MOST_PROFILE && PROFILE_NUMBER(p, 16) == 0x52474220 && PROFILE_NUMBER(p, 36) == 0x61637370 && \
	PROFILE_NUMBER(p, 0) == (n) && ((p)[8] <= 3 || (n) % 4 == 0) && PROFILE_NUMBER(p, 128) <= ((n) - 132) / 12)
#ifndef PROFILE_DECISION
#define PROFILE_DECISION
#define PROFILE_DECIDED(img, p, n)
#endif
#ifdef CBMC
extern int any_profile_byte;
#endif
/* Keep a copy of the profile, if it is of use and there is none yet. One that says the same as sRGB isn't. */
int save_profile(Image *img, const uint8_t *profile, size_t length)
PROMISE(
	needs(object(img, sizeof(Image)) && PROFILE(img->profile) && length <= 1 << 28 && object(profile, length))
	writes(img->profile, heap PROFILE_DECISION)
	gives(PROFILE_THEN(img->profile))
	gives(returned || before(img->profile.size) || !img->profile.size || (FITS_PROFILE(profile, length) && img->profile.size == length))
	gives(returned || before(img->profile.size) || !FITS_PROFILE(profile, length) || COULD_BE_SRGB(profile) || img->profile.size == length)
	PROFILE_DECIDED(img, profile, length)
	gives(returned || before(img->profile.size) || (uint32_t) any_profile_byte >= img->profile.size ||
		img->profile.bytes[any_profile_byte] == profile[any_profile_byte])
	gives(returned == 0 || (returned == 413 && heap_can_fail))
);

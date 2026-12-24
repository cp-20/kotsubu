/* Shared scanline decoder / encoder interface. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "exif.h"
#include "geometry.h"
#include "lines.h"
#include "output.h"
#include "profile.h"
#include "resize.h"

typedef struct {
	uint8_t *src;                /* the file, which belongs to the picture */
	size_t len;
	int type;                    /* its first byte, or 0 for pixels */
	int lossless;
	int animated;
	int bound_w, bound_h;
	int source_w, source_h, frames;
	int transpose, target, general;
	/* After a lack of memory: use the ways for which Claims.lean promises
	 * that there is enough. They are slower, or lead to larger files. */
	int careful;
	size_t budget;
	int resized;
	int width;
	int height;
	unsigned pad_x;
	unsigned pad_y;
	enum Kernel kernel;
	uint8_t *frame;
	/* Instead of the frame: brightness, then both colors. Each plane has complete
	 * blocks of 16 × 16 pixels, as vp8_add_planes() and jpeg_write_planes() take
	 * them. Colors have half the size, except for JPEG files of high quality. */
	uint8_t *planes;
	int whole_colors;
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
#define ANY_FILTER(f) ((f) == NULL || (object(f, sizeof(Filter)) && FILTER_OWNED(f)))

/* How to write a result. prepare_encoding() can choose the lossless way as well
 * if that is likely to take fewer bytes. */
typedef struct {
	int quality;                 /* 1 to 100 */
	int lossless;                /* only for WebP: exactly the same pixels */
} Settings;

/* Check the size of the source, and choose that of the result. */
int dimensions_limit(Image *img, int w, int h, int pixels)
PROMISE(
	needs(object(img, sizeof(Image)))
	writes(img->source_w, img->source_h, img->width, img->height, img->resized)
	gives(returned || (w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && SIDES(img)))
	gives(returned || (img->resized != 0) == (w != img->width || h != img->height))
);
int dimensions(Image *img, int w, int h);
unsigned palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int exact);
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
/* Get the frame, and a filter if a picture with w x h pixels has to be reduced
 * or turned. */
int prepare(Image *img, int w, int h, int orientation, int alpha)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && img->filter == NULL)
	writes(img->width, img->height, pointer(img->frame), pointer(img->filter), heap)
	gives(returned ? img->frame == NULL && ANY_FILTER(img->filter) :
		FRAME(img) && (img->filter == NULL ? img->width == w && img->height == h : FILTER_OF(img) && img->filter->w == w && img->filter->h == h))
	gives(returned || img->filter != NULL || (orientation == 1 && before(img->width) == w && before(img->height) == h))
);
/* Allocate the frame for the result. Its content is undefined for a still. */
int new_frame(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img))
	writes(pointer(img->frame), heap)
	gives(returned ? img->frame == NULL : FRAME(img))
);
void free_frame(Image *img);
/* Everything except for the frame or the planes, once these are complete */
void free_source(Image *img);
int prepare_planes(Image *img, int orientation)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img))
	writes(img->width, img->height, pointer(img->planes), heap)
	gives(img->width == (orientation >= 5 ? before(img->height) : before(img->width)))
	gives(img->height == (orientation >= 5 ? before(img->width) : before(img->height)))
	gives(returned ? img->planes == NULL : PLANES(img))
);
/* Make the frame from the pixels in img->scratch. If nothing has to change,
 * they become the frame. */
int from_pixels(Image *img, int w, int h, int orientation, int alpha)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && img->filter == NULL)
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	needs(PRODUCT(w, h) <= 1 << 26 && object(img->scratch, 4 * PRODUCT(w, h)))
	writes(img->width, img->height, img->kernel, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap)
	gives(orientation == 1 && w == before(img->width) && h == before(img->height) ?
		!returned && points(img->frame, before(img->scratch)) && img->scratch == NULL && img->filter == NULL && img->width == w && img->height == h :
		points(img->scratch, before(img->scratch)) && ANY_FILTER(img->filter) && (returned ? img->frame == NULL : FRAME(img)))
);
int encode_webp(const Settings *config, Image *img, Output *out);
void prepare_encoding(const Image *img, Settings *config);
int convert_gif(Image *img, Settings *config, Output *out);
/* Read a GIF file like a still picture, even if there are more frames. */
int read_first_frame(Image *img);
enum Target { WEBP_OUT, PNG_OUT, JPEG_OUT, BASELINE_OUT, RGBA_OUT };
/* 204 means that the original is already at least as small.
 * 409 redirects animation to a different writer or the original. */
int encode_still(Image *img, Settings *config, Output *out);
/* 416 means that it is an animation. */
int decode_still(Image *img);
int decode_tiff(Image *img);
int add_rgb_profile(const Profile *profile, int w, int h, Output *file);
int save_profile(Image *img, const uint8_t *profile, size_t length)
PROMISE(
	needs(object(img, sizeof(Image)) && length <= 1 << 28 && object(profile, length))
	writes(img->profile, heap)
);

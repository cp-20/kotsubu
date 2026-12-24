/* Shared scanline decoder / encoder interface. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <webp/encode.h>
#include <webp/mux_types.h>
#include "exif.h"
#include "geometry.h"
#include "output.h"
#include "resize.h"

typedef struct {
	uint8_t *src;                /* the file, which belongs to the picture */
	size_t len;
	int type;                    /* its first byte, or 0 for pixels */
	int size;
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
	/* Instead of the frame: brightness, then both colors at half the size,
	 * as vp8_add_planes() takes them */
	uint8_t *planes;
	uint8_t *scratch;
	Filter *filter;
	WebPData profile;
} Image;

/* Check the size of the source, and choose that of the result. */
int dimensions_limit(Image *img, int w, int h, int pixels);
int dimensions(Image *img, int w, int h);
unsigned palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int exact);
int palette_art(const uint8_t *bgra, size_t pixels);
int has_runs(const uint8_t *pixels, size_t count, unsigned percent);
int prepare(Image *img, int w, int h, int orientation, int alpha);
/* Allocate the frame for the result. Its content is undefined for a still. */
int new_frame(Image *img);
void free_frame(Image *img);
/* Everything except for the frame or the planes, once these are complete */
void free_source(Image *img);
int prepare_planes(Image *img, int orientation);
int from_pixels(Image *img, int w, int h, int orientation, int alpha);
int encode_webp(const WebPConfig *config, Image *img, Output *out);
void prepare_encoding(const Image *img, WebPConfig *config);
int convert_gif(Image *img, WebPConfig *config, Output *out);
/* Read a GIF file like a still picture, even if there are more frames. */
int read_first_frame(Image *img);
enum Target { WEBP_OUT, PNG_OUT, JPEG_OUT, BASELINE_OUT, RGBA_OUT, PNG_FRAME };
/* 204 means that the original is already at least as small.
 * 409 redirects animation to a different writer or the original. */
int encode_still(Image *img, WebPConfig *config, Output *out);
/* 416 means that it is an animation. */
int decode_still(Image *img);
int decode_tiff(Image *img);
int add_rgb_profile(const WebPData *profile, int w, int h, Output *file);
int save_profile(Image *img, const uint8_t *profile, size_t length);

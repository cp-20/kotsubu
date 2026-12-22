/* Shared scanline decoder / encoder interface. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <webp/encode.h>
#include <webp/mux_types.h>

#define PROXY_ICC_LIMIT 1024

typedef struct Filter Filter;
int exif_orientation(const uint8_t *bytes, size_t len);
Filter *resize_new(size_t w, size_t h, size_t tw, size_t th,
	int orientation, int alpha, size_t pad_x, size_t pad_y, int kernel);
int resize_row(Filter *filter, const uint8_t *row, uint8_t *output);
int resize_frame(Filter *filter, const uint8_t *pixels, uint8_t *output,
	size_t top, size_t bottom);
void resize_free(Filter *filter);

enum Kernel {
	KERNEL_LANCZOS,
	KERNEL_AREA,
	KERNEL_GRID,
};

typedef struct {
	uint8_t *src;
	size_t len;
	int size;
	int lossless;
	int animated;
	int bound_w, bound_h;
	int source_w, source_h, frames;
	int transpose, target, general, orientation;
	size_t budget;
	int resized;
	int width;
	int height;
	unsigned pad_x;
	unsigned pad_y;
	enum Kernel kernel;
	uint8_t *frame;
	uint8_t *scratch;
	Filter *filter;
#ifdef PROXY_ICC_LIMIT
	WebPData profile;
#endif
} Image;

#ifdef PROXY_ICC_LIMIT
int keep_rgb_profile(Image *img, const uint8_t *p, size_t n);
#endif
int dimensions_limit(Image *img, int w, int h, int pixels);
int dimensions(Image *img, int w, int h);
unsigned palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int exact);
int palette_art(const uint8_t *bgra, size_t pixels);
int has_runs(const uint8_t *pixels, size_t count, unsigned percent);
int prepare(Image *img, int w, int h, int orientation, int alpha);
int from_pixels(Image *img, int w, int h, int orientation, int alpha);
int proxy_png(Image *img);
int encode_rect(const WebPConfig *config, const uint8_t *bgra, int stride,
	int w, int h, uint8_t **release, WebPData *out);
void prepare_encoding(Image *img, WebPConfig *config, unsigned index);
int convert_gif(Image *img, WebPConfig *config, WebPData *out);
enum Output { WEBP_OUT, PNG_OUT, JPEG_OUT, BASELINE_OUT, RGBA_OUT, PNG_FRAME };
/* 204 means that the original is already at least as small.
 * 409 redirects animation to a different writer or the original. */
int encode_still(Image *img, WebPConfig *config, WebPData *out);
int decode_still(Image *img);
int decode_tiff(Image *img);
int add_rgb_profile(const WebPData *profile, WebPData *encoded);
int save_profile(Image *img, const uint8_t *profile, size_t length);
int decode_webp_animation(Image *img, WebPConfig *config, WebPData *out);

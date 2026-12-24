/* Decode one composited GIF canvas at a time. */
#include <stdlib.h>
#include <string.h>
#include "bytes.h"
#include "codec.h"
#include <emscripten/emscripten.h>
#include "complete/flow.h"
#include "gif-reader.h"
#include "shrink.h"
#include "webp.h"

/* Some encoders insert a delay with no image pixels. Admit only a complete
 * hold with a graphics control extension, no local palette and just
 * clear + EOI. */
static int
gif_hold(const uint8_t *p, size_t n, size_t i)
{
	if (i < 9 || n - i < 13 || p[i - 9] != 0x21 || p[i - 8] != 0xf9 ||
		p[i - 7] != 4 || p[i - 6] != 5 || p[i - 2] || p[i + 8])
		return 0;

	unsigned bits = p[i + 9];
	if (bits < 2 || bits > 8)
		return 0;
	unsigned bytes = (2 * (bits + 1) + 7) / 8;
	unsigned clear = 1u << bits;
	unsigned codes = clear | ((clear + 1) << (bits + 1));
	if (n - i < 12 + bytes || p[i + 10] != bytes || p[i + 11 + bytes])
		return 0;
	for (unsigned j = 0; j < bytes; j++)
		if (p[i + 11 + j] != (uint8_t) (codes >> (8 * j)))
			return 0;

	return 1;
}

/* The reader never sees an incomplete frame. */
typedef struct {
	size_t pos, start;         /* of the current block */
	unsigned count;            /* complete frames */
	unsigned plays;
	int restores;              /* see gif_restores() */
	int block, trailer;
} GifScan;

static int
scan_gif(Image *img, GifScan *s)
{
	const uint8_t *p = img->src;
	size_t n = img->len;
	if (n < 13)
		return 422;
	unsigned w = little16(p + 6);
	unsigned h = little16(p + 8);
	if (!s->pos) {
		int status = dimensions(img, w, h);
		if (status)
			return status;
		s->pos = 13;
		s->plays = 1;
		if (p[10] & 128)
			s->pos += 6u << (p[10] & 7);
	}
	while (s->pos < n) {
		size_t i = s->pos;
		if (s->block) {
			while (i < n && p[i])
				i += p[i] + 1;
			s->pos = i;
			if (i >= n)
				return 0;
			if (s->block == 0x2c)
				s->count++;
			else {
				const uint8_t *const label = p + s->start + 1;
				const int plays = gif_plays(label, p + i - label);
				if (plays >= 0)
					s->plays = plays;
				s->restores |= gif_restores(label, p + i - label);
			}
			s->pos++;
			s->block = 0;
			continue;
		}
		switch (p[i++]) {
		case 0x3b: /* trailer */
			s->trailer = 1;
			return s->count ? 0 : 422;
		case 0x21: /* extension */
			if (i == n)
				return 0;
			i++;
			break;
		case 0x2c: { /* image descriptor */
			if (n - i < 9)
				return 0;
			unsigned fw = little16(p + i + 4);
			unsigned fh = little16(p + i + 6);
			if ((!fw || !fh) && (!s->count || !gif_hold(p, n, i)))
				return n - i < 15 ? 0 : 422;
			if (little16(p + i) + fw > w || little16(p + i + 2) + fh > h)
				return 422;
			if (!acceptable_frames(s->count + 1, w, h, img->width, img->height))
				return 413;
			if (p[i + 8] & 128)
				i += 6u << (p[i + 8] & 7);
			i += 10; /* descriptor and LZW code size */
			break;
		}
		default:
			return 422;
		}
		s->block = p[s->pos];
		s->start = s->pos;
		s->pos = i;
	}
	return 0;
}

/* Choose once from the composited first frame. Every output format must
 * resize the same input with the same kernel throughout the animation. */
static enum Kernel
gif_kernel(const uint8_t *canvas, size_t pixels)
{
	return has_runs(canvas, pixels, 40) ? KERNEL_GRID : KERNEL_AREA;
}

typedef struct {
	GifScan scan;
	Gif *gif;
	unsigned index;            /* of the next frame */
	Shrink *shrink;
	Movie *movie;
} GifProgress;

static void
close_gif(GifProgress *d)
{
	gif_free(d->gif);
	shrink_free(d->shrink);
	movie_free(d->movie);
}

static int
next_frame(Image *img, GifProgress *d, GifFrame *frame)
{
	if (!d->gif && (!(d->gif = gif_new(img->src, 0)) || (img->careful && gif_reserve(d->gif, d->scan.restores))))
		return 413;
	d->index++;
	return gif_read(d->gif, img->src, img->len, frame);
}

/* The only frame, to img->frame */
static int
still_frame(Image *img, GifProgress *d)
{
	/* A canvas for more pixels would need too much memory. */
	enum { CANVAS = 1 << 20 };
	const int w = img->source_w, h = img->source_h, rows = w * h > CANVAS;
	GifFrame frame;
	if (!(d->gif = gif_new(img->src, 0)))
		return 413;
	int status = rows ? gif_read_rows(d->gif, img->src, img->len) : gif_read(d->gif, img->src, img->len, &frame);
	if (status)
		return status;
	if (rows ? gif_colors(d->gif) <= 32 : palette_art(frame.canvas, w * h))
		img->kernel = KERNEL_AREA;
	status = prepare(img, w, h, 1, 1);
	if (status)
		return status;
	if (!rows) {
		if (img->filter)
			resize_frame(img->filter, frame.canvas, img->frame);
		else
			memcpy(img->frame, frame.canvas, w * h * 4);
		return 0;
	}
	if (img->filter && !(img->scratch = malloc(4 * w)))
		return 413;
	for (int y = 0; y < h; y++) {
		uint8_t *const row = img->filter ? img->scratch : img->frame + 4 * w * y;
		gif_row(d->gif, y, row);
		if (img->filter)
			resize_rows(img->filter, row, 0, 1, img->frame);
	}
	return 0;
}

/* Add all complete frames. all is the number of frames in the file, or zero
 * if it is not known yet. */
static int
add_frames(Image *img, GifProgress *d, const WebPConfig *config, unsigned all)
{
	const int w = img->source_w, h = img->source_h;
	while (d->index < d->scan.count) {
		const unsigned left = all ? all - d->index : 0;
		GifFrame frame;
		int status = next_frame(img, d, &frame);
		if (status)
			return status;
		if (!d->movie) {
			if ((status = new_frame(img)))
				return status;
			if (!(d->movie = movie_new(img, config, 0)))
				return 413;
			if (img->resized && !(d->shrink = shrink_new(w, h, img->width, img->height,
					gif_kernel(frame.canvas, w * h) == KERNEL_GRID)))
				return 413;
		}
		const Rect changed = d->shrink ? shrink_update(d->shrink, frame.canvas, frame.changed, img->frame)
			: copy_update(frame.canvas, w, frame.changed, img->frame);
		status = movie_add(d->movie, frame.delay * 10, changed, left);
		if (status)
			return status;
	}
	return 0;
}

void
drop_gif(void *decoder)
{
	close_gif(decoder);
	free(decoder);
}

int
push_gif(Flow *f)
{
	Image *img = &f->image;
	GifProgress *d = f->decoder;
	if (!d) {
		d = f->decoder = calloc(1, sizeof(*d));
		if (!d)
			return 413;
	}
	GifScan *s = &d->scan;
	int status = scan_gif(img, s);
	if (status)
		return status;
	/* Large compositing canvases belong on the synchronous path. The
	 * first frame's resize kernel depends on whether frame two exists. */
	if (img->source_w * img->source_h > (1 << 20))
		return 415;
	if (!s->trailer && (s->count < 2 || s->count == d->index))
		return 0;
	img->frames = s->count;
	img->animated = s->count > 1;
	if (img->animated) {
		/* Total length and frame count are unknown until EOF. Never
		 * prune based on a Content-Length hint or a partial prefix. */
		status = add_frames(img, d, &f->config, 0);
		if (!status && s->trailer)
			status = movie_finish(d->movie, s->plays, &f->movie);
	}
	else
		status = still_frame(img, d);
	f->rows = s->count;
	f->ready = s->trailer && !status;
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
	size_t len, pixels;
	Gif *gif;
	unsigned index;
} GifSource;

EMSCRIPTEN_KEEPALIVE
GifSource *
gif_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
{
	Image img = { .src = src, .len = len, .bound_w = x, .bound_h = y };
	GifScan scan = { 0 };
	if ((meta[0] = open_gif(&img, &scan)))
		return NULL;
	meta[0] = 413;
	GifSource *s = malloc(sizeof(*s));
	if (!s)
		return NULL;
	*s = (GifSource) { src, len, img.source_w * img.source_h, gif_new(src, 1), 0 };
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
{
	GifFrame frame;
	if ((time[0] = index != s->index ? 500 : gif_read(s->gif, s->src, s->len, &frame)))
		return NULL;
	time[0] = frame.delay * 10;
	if (!s->index++)
		time[1] = gif_kernel(frame.canvas, s->pixels);
	return frame.canvas;
}

EMSCRIPTEN_KEEPALIVE
void
gif_close(GifSource *s)
{
	if (s)
		gif_free(s->gif);
	free(s);
}

int
read_first_frame(Image *img)
{
	GifProgress d = { 0 };
	int status = open_gif(img, &d.scan);
	if (!status)
		status = still_frame(img, &d);
	close_gif(&d);
	return status;
}

int
convert_gif(Image *img, WebPConfig *config, Output *out)
{
	GifProgress d = { 0 };
	int status = open_gif(img, &d.scan);
	if (status)
		return status;
	img->frames = d.scan.count;
	img->animated = img->frames > 1;
	if (img->animated && img->target != WEBP_OUT)
		return 409;
	if (img->animated) {
		status = add_frames(img, &d, config, d.scan.count);
		if (!status)
			status = movie_finish(d.movie, d.scan.plays, out);
	}
	else
		status = still_frame(img, &d);
	close_gif(&d);
	return status || img->animated ? status : encode_still(img, config, out);
}

/* The library decodes lossless pictures into the memory for all of their pixels.
 * These functions take its place at the end of the decoder, and pass the rows on
 * instead. webp-rows.patch lets it work with fewer pixels. */
#include "webp-reader.h"
#include <stdlib.h>
#include <string.h>
#include "animation.h"
#include "codec.h"
#include "over.h"
#include "planes.h"
#include "src/dec/alphai_dec.h"
#include "src/dec/vp8li_dec.h"
#include "src/dec/webpi_dec.h"
#include "src/utils/filters_utils.h"
#include "vp8/decoder.h"
#include "vp8/encoder.h"
#include "vp8/pixels.h"

/* The decoder for lossy pictures passes on a row of macroblocks, eight more rows
 * at the end because the edges are smooth, and one waited for the colors below. */
enum { MOST_ROWS = 16 + 8 + 1 };

typedef struct {
	WebPDecParams params;        /* is first, because the decoder passes it on */
	WebPDecBuffer buffer;
	TakeRows *take;
	void *to;
	uint8_t *rows;
	int stride;
	int w, h, y;                 /* the size of a lossy picture, and its next row */
	/* Transparency of lossy pictures */
	ALPHDecoder alpha;
	const uint8_t *plain;        /* the next row if it isn't compressed */
	uint8_t *levels;             /* the last row, then the new ones: at most 1 + MOST_ROWS */
	int count;                   /* of the new ones */
} Reader;

/* ---- Transparency ---- */

static VP8StatusCode
open_alpha(Reader *r, const uint8_t *data, size_t size, int w, int h)
{
	ALPHDecoder *const a = &r->alpha;
	/* The method, the filter, and four bits that don't matter */
	const int head = size ? *data : 255;
	a->method = head & 3;
	a->filter = head >> 2 & 3;
	if (a->method > ALPHA_LOSSLESS_COMPRESSION)
		return VP8_STATUS_BITSTREAM_ERROR;
	a->width = w;
	a->height = h;
	if (!VP8InitIo(&a->io) || !(r->levels = malloc((size_t) (1 + MOST_ROWS) * w)))
		return VP8_STATUS_OUT_OF_MEMORY;
	VP8FiltersInit();
	a->io.crop_right = w;
	a->io.crop_bottom = h;
	if (a->method == ALPHA_NO_COMPRESSION) {
		r->plain = data + 1;
		return size - 1 < (size_t) w * h ? VP8_STATUS_BITSTREAM_ERROR : VP8_STATUS_OK;
	}
	return VP8LDecodeAlphaHeader(a, data + 1, size - 1) ? VP8_STATUS_OK : VP8_STATUS_BITSTREAM_ERROR;
}

/* Decode the rows from y on. The one before stays in front of them. */
static const uint8_t *
read_alpha(Reader *r, int y, int count)
{
	ALPHDecoder *const a = &r->alpha;
	const int w = a->width;
	uint8_t *to = r->levels + w;
	if (y)
		memcpy(r->levels, r->levels + (size_t) r->count * w, w);
	r->count = count;
	a->prev_line = y ? r->levels : NULL;
	a->output = to;
	if (a->method != ALPHA_NO_COMPRESSION)
		return VP8LDecodeAlphaImageStream(a, y + count) ? to : NULL;
	for (int i = 0; i < count; i++, to += w, r->plain += w) {
		WebPUnfilters[a->filter](a->prev_line, r->plain, to, w);
		a->prev_line = to;
	}
	return r->levels + w;
}

/* ---- Rows ---- */

static int
put_lossy(void *to, const Vp8Rows *rows)
{
	Reader *const r = to;
	const int count = vp8_ready(rows, r->h) - r->y;
	const uint8_t *alpha = NULL;
	if (r->levels && !(alpha = read_alpha(r, r->y, count)))
		return 0;
	vp8_pixels(rows, r->w, r->h, r->y, count, alpha, r->rows, r->stride);
	r->take(r->to, r->rows, r->stride, count);
	r->y += count;
	return 1;
}

static int
put_lossless(const VP8Io *io, WebPDecParams *params)
{
	Reader *const r = (Reader *) params;
	r->take(r->to, io->y, io->y_stride, io->mb_h);
	return io->mb_h;
}

/* ---- Pictures ---- */

static VP8StatusCode
read_lossy(Reader *r, const uint8_t *file, const WebpPicture *p)
{
	VP8StatusCode status = p->alpha.at ? open_alpha(r, file + p->alpha.at, p->alpha.size, p->w, p->h) : VP8_STATUS_OK;
	if (status == VP8_STATUS_OK) {
		r->w = p->w;
		r->h = p->h;
		r->stride = 4 * p->w;
		r->rows = malloc((size_t) MOST_ROWS * r->stride);
		const int found = r->rows ? vp8_read(file + p->data.at, p->data.size, p->w, p->h, VP8_PIXELS_KEEP, put_lossy, r) : 413;
		status = !found ? VP8_STATUS_OK : found == 413 ? VP8_STATUS_OUT_OF_MEMORY : VP8_STATUS_BITSTREAM_ERROR;
	}
	VP8LDelete(r->alpha.vp8l_dec);
	free(r->levels);
	free(r->rows);
	return status;
}

static VP8StatusCode
read_lossless(Reader *r, VP8Io *io)
{
	VP8LDecoder *const dec = VP8LNew();
	if (!dec)
		return VP8_STATUS_OUT_OF_MEMORY;
	r->params.emit = put_lossless;
	int done = VP8LDecodeHeader(dec, io);
	if (done) {
		r->buffer.width = io->width;
		r->buffer.height = io->height;
		done = VP8LDecodeImage(dec);
	}
	const VP8StatusCode status = done ? VP8_STATUS_OK : dec->status;
	VP8LDelete(dec);
	return status;
}

int
webp_read(const uint8_t *file, const WebpPicture *p, TakeRows *take, void *to)
{
	Reader r = { .take = take, .to = to };
	VP8Io io;
	WebPResetDecParams(&r.params);
	r.params.output = &r.buffer;
	if (!WebPInitDecBuffer(&r.buffer) || !VP8InitIo(&io))
		return 422;
	r.buffer.colorspace = MODE_BGRA;
	WebPInitCustomIo(&r.params, &io);
	io.data = file + p->data.at;
	io.data_size = p->data.size;
	const VP8StatusCode status = p->lossless ? read_lossless(&r, &io) : read_lossy(&r, file, p);
	return status == VP8_STATUS_OK ? 0 : status == VP8_STATUS_OUT_OF_MEMORY ? 413 : 422;
}

/* ---- Planes ---- */

static int
put_planes(void *to, const Vp8Rows *rows)
{
	Plane *const *const planes = to;
	const int first = rows->first / 2, end = (rows->end + 1) / 2;
	plane_rows(planes[0], rows->y, rows->stride, rows->first, rows->end);
	plane_rows(planes[1], rows->u, rows->color_stride, first, end);
	plane_rows(planes[2], rows->v, rows->color_stride, first, end);
	return 1;
}

int
webp_read_planes(const uint8_t *file, const WebpPicture *p, int w, int h, int orientation, uint8_t *out)
{
	const int stride = vp8_stride(orientation >= 5 ? h : w), rows = vp8_rows(orientation >= 5 ? w : h);
	Plane *planes[3] = { NULL };
	int status = 0, kept = 0;
	for (int i = 0; i < 3 && !status; i++) {
		const int per = i ? 2 : 1;
		const Side x = { p->w, w, 1, per, (p->w + per - 1) / per }, y = { p->h, h, 1, per, (p->h + per - 1) / per };
		planes[i] = plane_new(x, y, orientation, i > 0, JPEG_RANGE, out, stride / per);
		out += (size_t) (stride / per) * (rows / per);
		if (!planes[i])
			status = 413;
		else if (kept < per * plane_window(planes[i]))
			kept = per * plane_window(planes[i]);
	}
	if (!status)
		status = vp8_read(file + p->data.at, p->data.size, p->w, p->h, kept, put_planes, planes);
	for (int i = 0; i < 3; i++)
		plane_free(planes[i]);
	return status;
}

/* ---- Animations ---- */

int
webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
{
	*a = (Animation) { .data = data, .size = size, .orientation = 1, .rgba = rgba };
	WebpFile *const f = &a->webp.file;
	if (webp_file(f, data, size) || !f->frames)
		return 422;
	a->w = f->w;
	a->h = f->h;
	a->frames = f->frames;
	a->plays = f->plays;
	a->background = f->background;
	if (!acceptable(a->w, a->h, MOST_CANVAS))
		return 413;
	if (f->exif.at)
		a->orientation = exif_orientation(data + f->exif.at, f->exif.size);
	if (f->profile.at) {
		Image found = { 0 };
		const int status = save_profile(&found, data + f->profile.at, f->profile.size);
		a->profile = found.profile;
		if (status)
			return status;
	}
	a->canvas = calloc((size_t) a->w * a->h, 4);
	return a->canvas ? 0 : 413;
}

void
webp_close(Animation *a)
{
	WebPDataClear(&a->profile);
	free(a->canvas);
	*a = (Animation) { 0 };
}

typedef struct {
	const Animation *a;
	Rect rect;
	int y, blend;
} Drawing;

static void
draw(void *to, const uint8_t *rows, int stride, int count)
{
	Drawing *const d = to;
	const Animation *const a = d->a;
	const Rect r = d->rect, last = a->last;
	for (; count--; d->y++, rows += stride) {
		const uint32_t *const in = (const uint32_t *) rows;
		uint32_t *const out = a->canvas + (size_t) d->y * a->w + r.x;
		/* Where the last frame disappeared there is nothing to blend with. */
		const int clear = a->gone && d->y >= last.y && d->y < last.y + last.h;
		const int from = clear ? last.x - r.x : 0, end = clear ? from + last.w : 0;
		uint32_t all = ~0u;
		for (int x = 0; x < r.w; x++)
			all &= in[x];
		const int blend = d->blend && all >> 24 != 255;
		for (int x = 0; x < r.w; x++) {
			uint32_t p = in[x];
			if (a->rgba)
				p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
			out[x] = blend && p >> 24 != 255 && (x < from || x >= end) ? over(p, out[x]) : p;
		}
	}
}

int
webp_next(Animation *a, int *duration)
{
	WebpFrame f;
	if (a->index >= a->frames || webp_frame(&a->webp.file, a->data, &f))
		return 422;
	*duration = f.duration;
	const Rect r = f.place, last = a->last;
	const int full = r.w == a->w && r.h == a->h;
	for (int y = 0; a->gone && y < last.h; y++)
		memset(a->canvas + (size_t) (last.y + y) * a->w + last.x, 0, 4 * last.w);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && ((!f.picture.lossless && !f.picture.translucent) || !f.blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	Drawing d = { a, r, r.y, f.blend && !alone };
	const int status = webp_read(a->data, &f.picture, draw, &d);
	a->index++;
	a->last = r;
	a->gone = f.gone;
	a->webp.alone = alone;
	return status;
}

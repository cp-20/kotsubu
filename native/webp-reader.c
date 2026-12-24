/* The library decodes into the memory for a whole picture. These functions
 * take its place at the end of the decoder, and pass the rows on instead.
 * webp-rows.patch lets the lossless decoder work with fewer pixels. */
#include "webp-reader.h"
#include <stdlib.h>
#include <string.h>
#include "animation.h"
#include "codec.h"
#include "src/dec/alphai_dec.h"
#include "src/dec/vp8i_dec.h"
#include "src/dec/vp8li_dec.h"
#include "src/dec/webpi_dec.h"
#include "src/utils/filters_utils.h"

/* The decoder passes on a row of macroblocks, eight more rows at the end
 * because of the loop filter, and one that was waiting for the colors below. */
enum { MOST_ROWS = 16 + 8 + 1 };

typedef struct {
	WebPDecParams params;        /* is first, because the decoder passes it on */
	WebPDecBuffer buffer;
	VP8IoPutHook put;            /* of the library */
	TakeRows *take;
	void *to;
	uint8_t *rows;
	int stride;
	/* Transparency of lossy pictures */
	ALPHDecoder alpha;
	const uint8_t *plain;        /* the next row if it isn't compressed */
	uint8_t *levels;             /* the last row, then the new ones */
	int count;                   /* of the new ones */
} Reader;

/* ---- Transparency ---- */

static VP8StatusCode
open_alpha(Reader *r, const uint8_t *data, size_t size, int w, int h)
{
	ALPHDecoder *const a = &r->alpha;
	/* The method, the filter, a hint, and two bits which must be zero */
	const int head = size ? *data : 255;
	a->method = head & 3;
	a->filter = head >> 2 & 3;
	if (a->method > ALPHA_LOSSLESS_COMPRESSION || head >> 5)
		return VP8_STATUS_BITSTREAM_ERROR;
	a->width = w;
	a->height = h;
	if (!VP8InitIo(&a->io) || !(r->levels = malloc((size_t) MOST_ROWS * w)))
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
put_lossy(const VP8Io *io)
{
	Reader *const r = io->opaque;
	const int first = r->params.last_y;
	VP8Io next = *io;
	if (r->levels && !(next.a = read_alpha(r, io->mb_y, io->mb_h)))
		return 0;
	/* The library counts from the first row of the picture. */
	r->buffer.u.RGBA.rgba = (uint8_t *) ((uintptr_t) r->rows - (size_t) first * r->stride);
	if (!r->put(&next))
		return 0;
	r->take(r->to, r->rows, r->stride, r->params.last_y - first);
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
read_lossy(Reader *r, const WebPHeaderStructure *head, VP8Io *io)
{
	VP8Decoder *const dec = VP8New();
	if (!dec)
		return VP8_STATUS_OUT_OF_MEMORY;
	VP8StatusCode status = VP8_STATUS_OK;
	if (!VP8GetHeaders(dec, io))
		status = dec->status;
	else if (head->alpha_data)
		status = open_alpha(r, head->alpha_data, head->alpha_data_size, io->width, io->height);
	if (status == VP8_STATUS_OK) {
		r->stride = 4 * io->width;
		r->rows = malloc((size_t) MOST_ROWS * r->stride);
		r->buffer.u.RGBA.stride = r->stride;
		r->put = io->put;
		io->put = put_lossy;
		if (!r->rows)
			status = VP8_STATUS_OUT_OF_MEMORY;
		else if (!VP8Decode(dec, io))
			status = dec->status;
	}
	VP8Delete(dec);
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
webp_read(const uint8_t *data, size_t size, TakeRows *take, void *to)
{
	WebPHeaderStructure head = { .data = data, .data_size = size, .have_all_data = 1 };
	VP8StatusCode status = WebPParseHeaders(&head);
	if (status == VP8_STATUS_OK) {
		Reader r = { .take = take, .to = to };
		VP8Io io;
		WebPResetDecParams(&r.params);
		r.params.output = &r.buffer;
		if (!WebPInitDecBuffer(&r.buffer) || !VP8InitIo(&io))
			return 422;
		r.buffer.colorspace = MODE_BGRA;
		WebPInitCustomIo(&r.params, &io);
		io.data = data + head.offset;
		io.data_size = size - head.offset;
		status = head.is_lossless ? read_lossless(&r, &io) : read_lossy(&r, &head, &io);
	}
	return status == VP8_STATUS_OK ? 0 : status == VP8_STATUS_OUT_OF_MEMORY ? 413 : 422;
}

/* ---- Animations ---- */

int
webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
{
	WebPDemuxer *const file = WebPDemux(&(WebPData) { data, size });
	*a = (Animation) { .data = data, .size = size, .orientation = 1, .rgba = rgba, .webp.file = file };
	if (!file || !(WebPDemuxGetI(file, WEBP_FF_FORMAT_FLAGS) & ANIMATION_FLAG))
		return 422;
	a->w = WebPDemuxGetI(file, WEBP_FF_CANVAS_WIDTH);
	a->h = WebPDemuxGetI(file, WEBP_FF_CANVAS_HEIGHT);
	a->frames = WebPDemuxGetI(file, WEBP_FF_FRAME_COUNT);
	a->plays = WebPDemuxGetI(file, WEBP_FF_LOOP_COUNT);
	a->background = WebPDemuxGetI(file, WEBP_FF_BACKGROUND_COLOR);
	if (!a->frames)
		return 422;
	if (!acceptable(a->w, a->h, MOST_CANVAS))
		return 413;
	WebPChunkIterator i;
	if (WebPDemuxGetChunk(file, "EXIF", 1, &i)) {
		a->orientation = exif_orientation(i.chunk.bytes, i.chunk.size);
		WebPDemuxReleaseChunkIterator(&i);
	}
	if (WebPDemuxGetChunk(file, "ICCP", 1, &i)) {
		Image found = { 0 };
		const int status = save_profile(&found, i.chunk.bytes, i.chunk.size);
		a->profile = found.profile;
		WebPDemuxReleaseChunkIterator(&i);
		if (status)
			return status;
	}
	a->canvas = calloc((size_t) a->w * a->h, 4);
	return a->canvas ? 0 : 413;
}

void
webp_close(Animation *a)
{
	WebPDemuxDelete(a->webp.file);
	WebPDataClear(&a->profile);
	free(a->canvas);
	*a = (Animation) { 0 };
}

/* A pixel over another one. This rounds like libwebp, so that every program
 * shows the same colors. */
static uint32_t
over(uint32_t top, uint32_t below)
{
	const uint32_t alpha = top >> 24;
	if (alpha == 0)
		return below;
	const uint32_t rest = (below >> 24) * (256 - alpha) >> 8, sum = alpha + rest, scale = (1u << 24) / sum;
	uint32_t pixel = sum << 24;
	for (int i = 0; i < 24; i += 8)
		pixel |= ((top >> i & 255) * alpha + (below >> i & 255) * rest) * scale >> 24 << i;
	return pixel;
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
		for (int x = 0; x < r.w; x++) {
			uint32_t p = in[x];
			if (a->rgba)
				p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
			out[x] = d->blend && p >> 24 != 255 && (x < from || x >= end) ? over(p, out[x]) : p;
		}
	}
}

int
webp_next(Animation *a, int *duration)
{
	WebPIterator f;
	if (a->index >= a->frames || !WebPDemuxGetFrame(a->webp.file, a->index + 1, &f))
		return 422;
	*duration = f.duration;
	const Rect r = { f.x_offset, f.y_offset, f.width, f.height }, last = a->last;
	const int blend = f.blend_method == WEBP_MUX_BLEND, full = r.w == a->w && r.h == a->h;
	for (int y = 0; a->gone && y < last.h; y++)
		memset(a->canvas + (size_t) (last.y + y) * a->w + last.x, 0, 4 * last.w);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && (!f.has_alpha || !blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	Drawing d = { a, r, r.y, blend && !alone };
	const int status = webp_read(f.fragment.bytes, f.fragment.size, draw, &d);
	a->index++;
	a->last = r;
	a->gone = f.dispose_method == WEBP_MUX_DISPOSE_BACKGROUND;
	a->webp.alone = alone;
	WebPDemuxReleaseIterator(&f);
	return status;
}

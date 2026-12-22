/* Decode one composited GIF canvas at a time. Keep the previous resized
 * canvas so the WebP container only has to store changed rectangles.
 */
#include <stdlib.h>
#include <string.h>
#include "nsgif.h"
#include "codec.h"
#include <emscripten/emscripten.h>
#include "complete/size-check.h"
#include "complete/flow.h"
_Static_assert(PROXY_ANMF_BYTES == 24, "check ANMF offsets in append_frame");

static uint16_t
little16(const uint8_t *p)
{
	return p[0] | (p[1] << 8);
}

/* Some encoders insert a delay with no image pixels. libnsgif already
 * treats zero-area subframes as no-ops. Admit only a complete hold with
 * a graphics control extension, no local palette and just clear + EOI.
 */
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

/* Keep the last complete image boundary separate from the sub-block
 * cursor. Never let libnsgif decode or display an incomplete frame. */
typedef struct {
	size_t pos, end;
	unsigned count;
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
			if (s->block == 0x2c) {
				s->count++;
				s->end = i + 1;
			}
			s->pos++;
			s->block = 0;
			continue;
		}
		switch (p[i++]) {
		case 0x3b: /* trailer */
			s->trailer = 1;
			s->end = i;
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
			if (s->count >= 1000 || s->count >= (64u << 20) / (w * h) ||
				s->count >= (16u << 20) / (img->width * img->height))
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
		s->pos = i;
	}
	return 0;
}

static nsgif_bitmap_t *
bitmap_create(int width, int height)
{
	if (width < 1 || height < 1 || width > 8192 || height > 8192 ||
		width * height > 12000000)
		return NULL;
	return calloc((size_t) width * height, 4);
}

static uint8_t *
bitmap_buffer(nsgif_bitmap_t *bitmap)
{
	return bitmap;
}

typedef struct {
	int x, y, w, h;
} Rect;

static Rect
changed_rect(const Image *img)
{
	const int w = img->width;
	const int h = img->height;
	const uint32_t *a = (const uint32_t *) img->frame;
	const uint32_t *b = (const uint32_t *) img->scratch;
	int x0 = w, y0 = h, x1 = 0, y1 = 0;

	for (int y = 0; y < h; y++, a += w, b += w) {
		if (!memcmp(a, b, w * 4))
			continue;
		if (y < y0)
			y0 = y;
		y1 = y + 1;
		int x = 0;
		while (x < x0 && a[x] == b[x])
			x++;
		x0 = x;
		x = w;
		while (x > x1 && a[x - 1] == b[x - 1])
			x--;
		x1 = x;
	}

	/* WebP stores offsets in two-pixel units. Even an identical frame
	 * keeps its own duration and frame index with a 1x1 replacement.
	 */
	if (y0 == h)
		return (Rect) { 0, 0, 1, 1 };
	x0 &= ~1;
	y0 &= ~1;
	return (Rect) { x0, y0, x1 - x0, y1 - y0 };
}

/* Adding transparent black as a 257th color disables VP8L palette coding.
 * Check only unscaled GIF frames. The input palette may already be full.
 */
static int
full_palette(const Image *img, Rect r)
{
	const uint8_t *p = img->scratch + 4 * (r.y * img->width + r.x);
	return palette_count(p, r.w, r.h, 4 * img->width, 255, 0) == 256;
}

/* Animated WebP can keep a pixel by alpha-blending transparent black.
 * Use this for duplicate frames or lossless opaque replacements. In particular
 * an erasure or a partial alpha must be encoded with NO_BLEND. Recycle the
 * old canvas while testing this, leaving the new reference untouched.
 */
static int
blend_delta(Image *img, Rect r, int lossless)
{
	/* A hold must not recompress even the first pixel. A 1x1 VP8
	 * replacement can decode to a different color in isolation. */
	if (r.w == 1 && r.h == 1 && !r.x && !r.y &&
		!memcmp(img->frame, img->scratch, 4)) {
		memset(img->scratch, 0, 4);
		return 1;
	}
	if (!lossless)
		return 0;

	int reused = 0;
	for (int y = r.y; y < r.y + r.h; y++) {
		size_t offset = 4 * (y * img->width + r.x);
		const uint8_t *src = img->frame + offset;
		uint8_t *dst = img->scratch + offset;
		for (int x = 0; x < r.w; x++, src += 4, dst += 4) {
			if (!memcmp(src, dst, 4)) {
				reused += src[3] != 0;
				memset(dst, 0, 4);
			}
			else if (src[3] == 255)
				memcpy(dst, src, 4);
			else
				return 0;
		}
	}
	return reused > r.w * r.h / 8 && (img->filter || !full_palette(img, r));
}

/* Choose once from the composited first frame. Every output format must
 * resize the same input with the same kernel throughout the animation. */
static enum Kernel
gif_kernel(const nsgif_info_t *info, const void *pixels)
{
	return has_runs(pixels, info->width * info->height, 40) ? KERNEL_GRID : KERNEL_AREA;
}

static int
gif_frame(Image *img, nsgif_t *gif, unsigned index)
{
	nsgif_bitmap_t *pixels;
	nsgif_error error = nsgif_frame_decode(gif, index, &pixels);
	if (error != NSGIF_OK || !pixels)
		return error == NSGIF_ERR_OOM ? 413 : 422;
	const nsgif_info_t *info = nsgif_get_info(gif);
	if (!index) {
		if (info->frame_count > 1)
			img->kernel = gif_kernel(info, pixels);
		else if (palette_art(pixels, info->width * info->height))
			img->kernel = KERNEL_AREA;
		int status = prepare(img, info->width, info->height, 1, 1);
		if (status)
			return status;
	}
	if (img->filter) {
		unsigned top = 0, bottom = info->height;
		if (index) {
			/* GIF disposal applies before the next subframe is drawn.
			 * Union the two strips when the old pixels are cleared or
			 * restored. The Rust filter accounts for kernel overlap.
			 */
			const nsgif_frame_info_t *current = nsgif_get_frame_info(gif, index);
			const nsgif_frame_info_t *previous = nsgif_get_frame_info(gif, index - 1);
			top = current->rect.y0;
			bottom = current->rect.y1;
			if (previous->disposal >= NSGIF_DISPOSAL_RESTORE_BG) {
				if (previous->rect.y0 < top)
					top = previous->rect.y0;
				if (previous->rect.y1 > bottom)
					bottom = previous->rect.y1;
			}
			if (top != 0 || bottom != info->height)
				memcpy(img->frame, img->scratch, img->width * img->height * 4);
		}
		if (top < bottom && !resize_frame(img->filter, pixels, img->frame, top, bottom))
			return 422;
	}
	else
		memcpy(img->frame, pixels, info->width * info->height * 4);

	return 0;
}

/* A frame comes from our own encoder. Keep only its image chunks.
 * The RIFF and optional VP8X wrapper describe the rectangle, not the
 * complete animation. No metadata is emitted by encode_rect(). */
static int
picture_chunks(const WebPData *frame, WebPData *chunks, uint8_t *flags)
{
	if (frame->size < 26 || (frame->size & 1))
		return 0;
	const uint8_t *p = frame->bytes + 12;
	size_t n = frame->size - 12;
	if (!memcmp(p, "VP8X", 4)) {
		if (n < 18 + 8 || p[8] != ALPHA_FLAG || memcmp(p + 18, "ALPH", 4))
			return 0;
		*flags |= ALPHA_FLAG;
		p += 18;
		n -= 18;
	}
	else if (!memcmp(p, "VP8L", 4))
		*flags |= p[12] & ALPHA_FLAG;
	else if (memcmp(p, "VP8 ", 4))
		return 0;
	if (n < PROXY_MIN_PAYLOAD)
		return 0;
	chunks->bytes = p;
	chunks->size = n;
	return 1;
}

static void
put24(uint8_t *p, unsigned x)
{
	p[0] = x;
	p[1] = x >> 8;
	p[2] = x >> 16;
}

enum { SLOTS = 8, OUTPUT_LIMIT = 12u << 20 };

typedef struct {
	int w, h;
	size_t offset, size;
} Recent;

typedef struct {
	uint8_t *data;
	size_t size, capacity;
	uint8_t *saved;
	int slots, next;
	Recent recent[SLOTS];
} Animation;

/* The encoding configuration is fixed after frame zero. Match all BGRA
 * samples, including hidden colors. Identical rectangles can reuse a
 * payload at different offsets or with different delays. Store offsets
 * into the output because its base address can change as it grows. */
static int
append_frame(Animation *a, const WebPConfig *config, const uint8_t *pixels,
	int stride, Rect r, int blend, unsigned duration, int canvas_bytes)
{
	WebPData encoded = { 0 }, payload = { 0 };
	size_t offset = 0;
	const int width = 4 * r.w;
	for (int i = 0; i < a->slots; ++i) {
		const Recent *old = &a->recent[i];
		if (old->w != r.w || old->h != r.h)
			continue;
		const uint8_t *copy = a->saved + i * canvas_bytes;
		int row = 0;
		while (row < r.h && !memcmp(copy + row * width, pixels + row * stride, width))
			row++;
		if (row == r.h) {
			offset = old->offset;
			payload.size = old->size;
			break;
		}
	}
	if (!offset) {
		int status = encode_rect(config, pixels, stride, r.w, r.h, NULL, &encoded);
		if (status)
			return status;
		if (!picture_chunks(&encoded, &payload, &a->data[20])) {
			WebPDataClear(&encoded);
			return 422;
		}
	}

	const size_t needed = a->size + 24 + payload.size;
	if (needed > a->capacity) {
		size_t cap = a->capacity + a->capacity / 2;
		if (cap < needed)
			cap = needed;
		if (cap > OUTPUT_LIMIT)
			cap = OUTPUT_LIMIT;
		/* The pinned libwebp uses the module's libc allocator, without
		 * PRINT_MEM_INFO. Grow in place when possible, especially near
		 * the proxy's memory limit. WebPFree releases this allocation. */
		uint8_t *more = cap >= needed ? realloc(a->data, cap) : NULL;
		if (!more) {
			WebPDataClear(&encoded);
			return 413;
		}
		a->data = more;
		a->capacity = cap;
	}
	uint8_t *dst = a->data + a->size;
	memcpy(dst, "ANMF", 4);
	/* Our output cap keeps each ANMF length below 2^24. */
	put24(dst + 4, payload.size + 16);
	dst[7] = 0;
	put24(dst + 8, r.x / 2);
	put24(dst + 11, r.y / 2);
	put24(dst + 14, r.w - 1);
	put24(dst + 17, r.h - 1);
	put24(dst + 20, duration);
	dst[23] = blend ? 0 : 2;
	memcpy(dst + 24, offset ? a->data + offset : payload.bytes, payload.size);
	if (!offset && a->slots) {
		int i = a->next;
		a->recent[i] = (Recent) { r.w, r.h, a->size + 24, payload.size };
		a->next = (i + 1) % a->slots;
		for (int j = 0; j < r.h; ++j)
			memcpy(a->saved + i * canvas_bytes + j * width, pixels + j * stride, width);
	}
	a->size = needed;
	WebPDataClear(&encoded);
	return 0;
}

static int
animation_begin(Image *img, Animation *a, int cache)
{
	const int stride = 4 * img->width, canvas = stride * img->height;
	img->scratch = calloc(canvas, 1);
	if (!img->scratch)
		return 413;
	*a = (Animation) { .size = 44, .capacity = 4096 };
	a->data = malloc(a->capacity);
	if (!a->data)
		return 413;
	/* The WebP container begins with RIFF, a 10-byte extended header
	 * and a 6-byte animation header with a transparent background.
	 * See https://developers.google.com/speed/webp/docs/riff_container
	 */
	memset(a->data, 0, a->size);
	memcpy(a->data, "RIFF", 4);
	memcpy(a->data + 8, "WEBPVP8X", 8);
	a->data[16] = 10;
	a->data[20] = ANIMATION_FLAG;
	put24(a->data + 24, img->width - 1);
	put24(a->data + 27, img->height - 1);
	memcpy(a->data + 30, "ANIM", 4);
	a->data[34] = 6;
	/* Limit the cache to 128 KiB for this request. It is optional. */
	if (cache) {
		int slots = (128 * 1024) / canvas;
		a->slots = slots > SLOTS ? SLOTS : slots;
		if (a->slots && !(a->saved = malloc(canvas * a->slots)))
			a->slots = 0;
	}
	return 0;
}

static int
animation_through(Image *img, nsgif_t *gif, WebPConfig *config, Animation *a, unsigned first)
{
	const nsgif_info_t *info = nsgif_get_info(gif);
	const int stride = 4 * img->width, canvas = stride * img->height;
	int status = 0;
	for (unsigned i = first; i < info->frame_count; i++) {
		/* All future frames must add an ANMF header and the minimum
		 * checked payload. A cache hit also copies the full payload. */
		if (proxy_cannot_win(img->budget, a->size, info->frame_count - i)) {
			status = 204;
			break;
		}
		status = gif_frame(img, gif, i);
		if (status)
			break;
		prepare_encoding(img, config, i);
#ifdef LIVE_OPACITY
		if (!config->lossless && config->quality == 90 && config->method == 2)
			config->alpha_filtering = 0;
#endif
		Rect r = changed_rect(img);
		int blend = i && blend_delta(img, r, config->lossless);
		const uint8_t *source = blend ? img->scratch : img->frame;
		const nsgif_frame_info_t *frame = nsgif_get_frame_info(gif, i);
		status = append_frame(a, config, source + r.y * stride + 4 * r.x,
			stride, r, blend, frame->delay * 10, canvas);
		if (status)
			break;
		uint8_t *tmp = img->frame;
		img->frame = img->scratch;
		img->scratch = tmp;
	}
	return status;
}

static void
animation_finish(Animation *a, WebPData *out, unsigned loops)
{
	put24(a->data + 4, a->size - 8);
	a->data[42] = loops;
	a->data[43] = loops >> 8;
	out->bytes = a->data;
	out->size = a->size;
	a->data = NULL;
}

static int
animate(Image *img, nsgif_t *gif, WebPConfig *config, WebPData *out)
{
	const nsgif_info_t *info = nsgif_get_info(gif);
	if (info->loop_max > 65535)
		return 415;
	Animation a = { 0 };
	int status = animation_begin(img, &a, info->frame_count > 3);
	if (!status)
		status = animation_through(img, gif, config, &a, 0);
	if (!status)
		animation_finish(&a, out, info->loop_max);
	free(a.saved);
	free(a.data);
	return status;
}

static const nsgif_bitmap_cb_vt callbacks = {
	.create = bitmap_create, .destroy = free, .get_buffer = bitmap_buffer,
};

static int
open_gif(Image *img, enum nsgif_bitmap_fmt fmt, nsgif_t **reader)
{
	GifScan scan = { 0 };
	int result = scan_gif(img, &scan);
	if (result || !scan.trailer)
		return result ? result : 422;

	nsgif_t *gif = NULL;
	if (nsgif_create(&callbacks, fmt, &gif) != NSGIF_OK)
		return 413;
	nsgif_error error = nsgif_data_scan(gif, img->len, img->src);
	const nsgif_info_t *info = nsgif_get_info(gif);
	if (error != NSGIF_OK || info->frame_count != scan.count ||
		info->width != little16(img->src + 6) || info->height != little16(img->src + 8)) {
		nsgif_destroy(gif);
		return error == NSGIF_ERR_OOM ? 413 : 422;
	}
	nsgif_data_complete(gif);
	*reader = gif;
	return 0;
}

typedef struct {
	GifScan scan;
	nsgif_t *gif;
	Animation animation;
} GifProgress;

void
drop_gif(void *decoder)
{
	GifProgress *d = decoder;
	nsgif_destroy(d->gif);
	free(d->animation.data);
	free(d->animation.saved);
	free(d);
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
	if (!s->trailer && (s->count < 2 || s->count == (unsigned) f->rows))
		return 0;
	if (!d->gif && nsgif_create(&callbacks, NSGIF_BITMAP_FMT_B8G8R8A8, &d->gif) != NSGIF_OK)
		return 413;
	if (nsgif_data_scan(d->gif, s->end, img->src) != NSGIF_OK)
		return 422;
	const nsgif_info_t *info = nsgif_get_info(d->gif);
	if (info->frame_count != s->count || info->width != img->source_w ||
		info->height != img->source_h || info->loop_max > 65535)
		return 415;
	if (s->trailer)
		nsgif_data_complete(d->gif);
	img->frames = s->count;
	img->animated = s->count > 1;
	if (img->animated) {
		if (!f->rows && (status = animation_begin(img, &d->animation, 1)))
			return status;
		/* Total length and frame count are unknown until EOF. Never
		 * prune based on a Content-Length hint or a partial prefix. */
		status = animation_through(img, d->gif, &f->config, &d->animation, f->rows);
		if (!status && s->trailer)
			animation_finish(&d->animation, &f->movie, info->loop_max);
	}
	else
		status = gif_frame(img, d->gif, 0);
	f->rows = s->count;
	f->ready = s->trailer && !status;
	return status;
}

/* A pull decoder for writers other than WebP. The current canvas
 * remains owned by the decoder and is invalidated by the next read. */
EMSCRIPTEN_KEEPALIVE
nsgif_t *
gif_open(uint8_t *src, size_t len, int x, int y, uint32_t *meta)
{
	Image img = { .src = src, .len = len, .bound_w = x, .bound_h = y };
	nsgif_t *gif = NULL;
	if (open_gif(&img, NSGIF_BITMAP_FMT_R8G8B8A8, &gif))
		return NULL;
	const nsgif_info_t *info = nsgif_get_info(gif);
	meta[0] = info->width;
	meta[1] = info->height;
	meta[2] = info->frame_count;
	meta[3] = info->loop_max;
	return gif;
}

EMSCRIPTEN_KEEPALIVE
void *
gif_next(nsgif_t *gif, unsigned index, uint32_t *time)
{
	nsgif_bitmap_t *pixels = NULL;
	if (nsgif_frame_decode(gif, index, &pixels) != NSGIF_OK)
		return NULL;
	time[0] = nsgif_get_frame_info(gif, index)->delay * 10;
	if (!index)
		time[1] = gif_kernel(nsgif_get_info(gif), pixels);
	return pixels;
}

EMSCRIPTEN_KEEPALIVE
void
gif_close(nsgif_t *gif)
{
	nsgif_destroy(gif);
}

int
convert_gif(Image *img, WebPConfig *config, WebPData *out)
{
	nsgif_t *gif = NULL;
	int result = open_gif(img, NSGIF_BITMAP_FMT_B8G8R8A8, &gif);
	if (result)
		return result;
	unsigned count = nsgif_get_info(gif)->frame_count;
	img->animated = count > 1;
	img->frames = count;
	if (img->animated && img->target != WEBP_OUT) {
		result = 409;
		goto done;
	}

	if (count == 1) {
		result = gif_frame(img, gif, 0);
		if (!result) {
			result = encode_still(img, config, out);
		}
	}
	else
		result = animate(img, gif, config, out);
done:
	nsgif_destroy(gif);
	return result;
}

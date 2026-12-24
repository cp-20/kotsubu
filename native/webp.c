/* WebP containers for stills and animations. See
 * https://developers.google.com/speed/webp/docs/riff_container */
#include "webp.h"
#include <stdlib.h>
#include <string.h>
#include <wasm_simd128.h>
#include "src/dsp/yuv.h"
#include "src/enc/vp8li_enc.h"
#include "careful.h"
#include "geometry.h"
#include "png-writer.h"
#include "simd.h"
#include "vp8/encoder.h"
#include "vp8l.h"

static void
put24(uint8_t *p, unsigned x)
{
	p[0] = x;
	p[1] = x >> 8;
	p[2] = x >> 16;
}

static void
put32(uint8_t *p, uint32_t x)
{
	put24(p, x);
	p[3] = x >> 24;
}

static size_t
chunk_size(size_t payload)
{
	return 8 + payload + (payload & 1);
}

/* Write the header and the padding. Returns where the payload goes. */
static uint8_t *
put_chunk(uint8_t *p, const char tag[4], size_t payload)
{
	memcpy(p, tag, 4);
	put32(p + 4, payload);
	if (payload & 1)
		p[8 + payload] = 0;
	return p + 8;
}

/* ---- Lossy pictures ---- */

typedef struct {
	Vp8 *vp8;
	Vp8l *vp8l;
	uint8_t *plane;              /* alpha of the current picture */
	size_t room;
	int opaque;                  /* it has none */
	Buffer alpha;                /* of all queued pictures */
	size_t ends[VP8_QUEUE];
	int count;
} Lossy;

static int
lossy_open(Lossy *l, int quality)
{
	Vp8Tuning tuning;
	vp8_tuning(&tuning, quality);
	*l = (Lossy) { .vp8 = vp8_new(&tuning), .vp8l = vp8l_new() };
	return l->vp8 && l->vp8l ? 0 : 413;
}

static void
lossy_close(Lossy *l)
{
	vp8_free(l->vp8);
	vp8l_free(l->vp8l);
	free(l->plane);
	free(l->alpha.data);
	*l = (Lossy) { 0 };
}

/* Whether all pixels are opaque */
STEP int
is_opaque(const uint8_t *bgra, int stride, int w, int h)
{
	for (int y = 0; y < h; y++, bgra += stride) {
		v128_t all = wasm_i32x4_splat(-1);
		int x = 0;
		for (; x + 16 <= w; x += 16)
			all = wasm_v128_and(all, wasm_v128_and(
				wasm_v128_and(wasm_v128_load(bgra + 4 * x), wasm_v128_load(bgra + 4 * x + 16)),
				wasm_v128_and(wasm_v128_load(bgra + 4 * x + 32), wasm_v128_load(bgra + 4 * x + 48))));
		unsigned rest = 255;
		for (; x < w; x++)
			rest &= bgra[4 * x + 3];
		if (rest != 255 || !wasm_i32x4_all_true(wasm_i32x4_eq(wasm_u32x4_shr(all, 24), wasm_i32x4_splat(255))))
			return 0;
	}
	return 1;
}

STEP void
copy_alpha(const uint8_t *bgra, int stride, int w, int h, uint8_t *out)
{
	for (int y = 0; y < h; y++, bgra += stride, out += w) {
		int x = 0;
		for (; x + 16 <= w; x += 16) {
			const v128_t a = wasm_u32x4_shr(wasm_v128_load(bgra + 4 * x), 24);
			const v128_t b = wasm_u32x4_shr(wasm_v128_load(bgra + 4 * x + 16), 24);
			const v128_t c = wasm_u32x4_shr(wasm_v128_load(bgra + 4 * x + 32), 24);
			const v128_t d = wasm_u32x4_shr(wasm_v128_load(bgra + 4 * x + 48), 24);
			wasm_v128_store(out + x, wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d)));
		}
		for (; x < w; x++)
			out[x] = bgra[4 * x + 3];
	}
}

/* Queue the colors of a picture, and copy its alpha. */
static int
lossy_add(Lossy *l, const uint8_t *bgra, int stride, int w, int h)
{
	const size_t n = (size_t) w * h;
	l->opaque = is_opaque(bgra, stride, w, h);
	if (!l->opaque) {
		if (n > l->room) {
			free(l->plane);
			l->plane = malloc(n);
			l->room = l->plane ? n : 0;
			if (!l->plane)
				return 413;
		}
		copy_alpha(bgra, stride, w, h, l->plane);
	}
	return vp8_add(l->vp8, bgra, stride, w, h, l->opaque ? NULL : l->plane) ? 0 : 413;
}

/* Then code its alpha, which doesn't need the pixels. With search, this
 * takes more time and less space. */
static int
lossy_alpha(Lossy *l, int w, int h, int search)
{
	const int status = l->opaque ? 0 : vp8l_alpha(l->vp8l, l->plane, w, h, search, &l->alpha);
	l->ends[l->count++] = l->alpha.size;
	return status;
}

/* Zero for an opaque picture. */
static size_t
alpha_size(const Lossy *l, int i)
{
	return l->ends[i] - (i ? l->ends[i - 1] : 0);
}

static size_t
lossy_size(const Lossy *l, int i)
{
	const size_t alpha = alpha_size(l, i);
	return (alpha ? chunk_size(alpha) : 0) + chunk_size(vp8_size(l->vp8, i));
}

/* The header of a chunk. A padding of zero or one byte follows the payload. */
static int
write_head(Output *out, const char tag[4], size_t payload)
{
	const uint8_t size[4] = { payload, payload >> 8, payload >> 16, payload >> 24 };
	return output_write(out, tag, 4) && output_write(out, size, 4);
}

/* Append the chunks of a queued picture. Returns 0 if memory runs out. */
static int
lossy_write(const Lossy *l, int i, Output *out)
{
	const size_t alpha = alpha_size(l, i), size = vp8_size(l->vp8, i);
	if (alpha && !(write_head(out, "ALPH", alpha) &&
			output_write(out, l->alpha.data + l->ends[i] - alpha, alpha) && output_write(out, "", alpha & 1)))
		return 0;
	return write_head(out, "VP8 ", size) && vp8_write(l->vp8, i, out) && output_write(out, "", size & 1);
}

/* ---- Stills ---- */

static void
put_extended(uint8_t *p, unsigned flags, int w, int h)
{
	p = put_chunk(p, "VP8X", VP8X_CHUNK_SIZE);
	put32(p, flags);
	put24(p + 4, w - 1);
	put24(p + 7, h - 1);
}

/* The start of a file with this size */
static void
put_file(uint8_t *p, size_t size)
{
	memcpy(put_chunk(p, "RIFF", size - 8), "WEBP", 4);
}

/* After a failure, the pixels or planes are still there. */
static int
encode_lossy(int quality, Image *img, Output *out)
{
	const int w = img->width, h = img->height;
	Lossy l;
	int status = lossy_open(&l, quality);
	if (!status)
		status = !img->planes ? lossy_add(&l, img->frame, 4 * w, w, h)
			: vp8_add_planes(l.vp8, img->planes, w, h) ? 0 : 413;
	if (!status && !vp8_flush(l.vp8))
		status = 413;
	if (!status) {
		/* What follows almost never needs more memory than this. */
		const int alpha = !img->planes && !l.opaque;
		free_frame(img);
		free(img->planes);
		img->planes = NULL;
		if (alpha)
			status = lossy_alpha(&l, w, h, 1);
		free(l.plane);
		l.plane = NULL;
		const size_t head = alpha ? 12 + 8 + VP8X_CHUNK_SIZE : 12;
		uint8_t *const p = status ? NULL : output_add(out, head);
		if (p) {
			put_file(p, head + lossy_size(&l, 0));
			if (alpha)
				put_extended(p + 12, ALPHA_FLAG, w, h);
		}
		status = p && lossy_write(&l, 0, out) ? 0 : 413;
	}
	lossy_close(&l);
	return status;
}

/* ---- Lossless pictures ---- */

/* libwebp writes a file in three parts. The first one has the headers, which
 * tell the size, and one byte. The last one is a byte of padding, which doesn't
 * belong to the payload. */
static int
add_part(const uint8_t *data, size_t size, const WebPPicture *pic)
{
	enum { HEADERS = 12 + 8 };
	Buffer *const out = pic->custom_ptr;
	if (size > HEADERS && !memcmp(data, "RIFF", 4)) {
		uint32_t payload;
		memcpy(&payload, data + HEADERS - 4, 4);
		if (!buffer_reserve(out, payload + 1))
			return 0;
		data += HEADERS;
		size -= HEADERS;
	} else if (size == 1)
		return 1;
	memcpy(out->data + out->size, data, size);
	out->size += size;
	return 1;
}

/* BGRA is libwebp's native layout on wasm32. An exact encode can borrow the
 * original canvas or a rectangle of it. */
static int
encode_any(const WebPConfig *config, const uint8_t *bgra, int stride, int w, int h, Buffer *out)
{
	const size_t start = out->size;
	WebPPicture pic;
	if (!WebPPictureInit(&pic))
		return 500;
	pic.width = w;
	pic.height = h;
	pic.use_argb = 1;
	pic.argb = (uint32_t *) bgra;
	pic.argb_stride = stride / 4;
	pic.writer = add_part;
	pic.custom_ptr = out;
	/* WebPEncode would also link libwebp's lossy encoder. */
	const int encoded = VP8LEncodeImage(config, &pic);
	WebPPictureFree(&pic);
	if (!encoded)
		out->size = start;
	return encoded ? 0 : 413;
}

/* Append a chunk with its header and padding. At most 256 colors have an own
 * coder. After a failure, all memory for these coders is free again. */
static int
add_picture(Vp8l *v, const WebPConfig *config, const uint8_t *bgra, int stride, int w, int h, int search, Buffer *out)
{
	const size_t start = out->size, head = start + 8;
	if (!buffer_reserve(out, 8))
		return 413;
	out->size = head;
	int status = config->method > 1 ? 415
		: vp8l_colors(v, (const uint32_t *) bgra, stride / 4, w, h, search, out);
	if (status) {
		vp8l_trim(v);
		status = encode_any(config, bgra, stride, w, h, out);
	}
	const size_t payload = out->size - head;
	if (!status && !buffer_reserve(out, payload & 1))
		status = 413;
	if (!status) {
		put_chunk(out->data + start, "VP8L", payload);
		out->size = start + chunk_size(payload);
	}
	return status;
}

/* The same if there is not enough memory for these coders. This only needs
 * room for the chunk. */
static int
write_plain(const Plain *p, const uint8_t *bgra, int stride, int w, int h, Output *out)
{
	return write_head(out, "VP8L", p->size) && vp8l_write_plain(p, (const uint32_t *) bgra, stride / 4, w, h, out) &&
		output_write(out, "", p->size & 1) ? 0 : 413;
}

/* Replace the planes by pixels. */
static int
planes_to_frame(Image *img)
{
	const int w = img->width, h = img->height, stride = vp8_stride(w);
	const uint8_t *y = img->planes, *u = y + (size_t) stride * vp8_rows(h);
	uint8_t *const to = malloc((size_t) 4 * w * h);
	if (!to)
		return 0;
	for (int row = 0; row < h; row++, y += stride) {
		const uint8_t *const v = u + stride / 2 * (vp8_rows(h) / 2);
		for (int x = 0; x < w; x++)
			VP8YuvToBgra(y[x], u[x / 2], v[x / 2], to + 4 * ((size_t) row * w + x));
		u += row & 1 ? stride / 2 : 0;
	}
	free(img->planes);
	img->planes = NULL;
	img->frame = to;
	return 1;
}

static int
encode_lossless(const WebPConfig *config, const Image *img, Output *out)
{
	const int w = img->width, h = img->height;
	Vp8l *v = vp8l_new();
	Buffer file = { 0 };
	int status = 413;
	if (v && buffer_reserve(&file, 12)) {
		file.size = 12;
		status = add_picture(v, config, img->frame, 4 * w, w, h, 1, &file);
	}
	vp8l_free(v);
	if (status) {
		free(file.data);
		return status;
	}
	put_file(file.data, file.size);
	return output_take(out, file.data, file.size) ? 0 : 413;
}

int
encode_webp(const WebPConfig *config, Image *img, Output *out)
{
	const int status = img->careful ? 413 : config->lossless ? encode_lossless(config, img, out)
		: encode_lossy((int) config->quality, img, out);
	if (status != 413 || (img->planes && !planes_to_frame(img)) || !img->frame)
		return status;
	/* A few pictures take too many bits, or more memory than there is. The
	 * simple way always fits: its file is not larger than the pixels. */
	const int w = img->width, h = img->height;
	Plain p;
	vp8l_plan_plain(&p, (const uint32_t *) img->frame, w, w, h);
	uint8_t *const head = output_add(out, 12);
	if (!head || write_plain(&p, img->frame, 4 * w, w, h, out))
		return 413;
	put_file(head, out->size);
	return 0;
}

/* Insert a profile after the extended header, which stills may lack. */
int
add_rgb_profile(const WebPData *profile, int w, int h, Output *file)
{
	const uint8_t *const old = file->first->data;
	const size_t header = 8 + VP8X_CHUNK_SIZE;
	const int extended = !memcmp(old + 12, "VP8X", 4);
	unsigned flags = ICCP_FLAG;
	if (extended)
		flags |= old[20];
	else if (!memcmp(old + 12, "VP8L", 4))
		flags |= old[24] & ALPHA_FLAG;
	uint8_t *const p = output_replace(file, extended ? 12 + header : 12, 12 + header + chunk_size(profile->size));
	if (!p)
		return 413;
	put_file(p, file->size);
	put_extended(p + 12, flags, w, h);
	memcpy(put_chunk(p + 12 + header, "ICCP", profile->size), profile->bytes, profile->size);
	return 0;
}

/* ---- Animations ---- */

/* What a frame shows, somewhere in the output */
typedef struct {
	Place start;
	size_t size;
	int alpha;                   /* does it have transparent pixels? */
} Payload;

/* A frame which waits for the lossy encoder. */
typedef struct {
	Rect rect;
	uint32_t duration;
	int blend;
	int same;                    /* an earlier frame with this payload */
} Queued;

enum {
	PICTURE = -1, HOLD = -2,     /* no earlier frame, or no change at all */
	SLOTS = 8, SAVED = 128 * 1024,
	FRAME = 8 + ANMF_CHUNK_SIZE,
	HEADER = 12 + 8 + VP8X_CHUNK_SIZE + 8 + ANIM_CHUNK_SIZE,
};
_Static_assert(FRAME_HEADER == FRAME, "check least_file");
_Static_assert(PLAIN_HEAD == VP8L_MORE, "check largest_frame");

struct Movie {
	Image *img;
	PngMovie *png;               /* for this format, only this and the output are used */
	WebPConfig config;
	uint32_t background;
	uint32_t *before;            /* the last canvas, if the frames are lossless */
	int brief;                   /* movie_remember() makes this copy */
	Vp8l *vp8l;
	Buffer coded;                /* the chunk of a lossless frame */
	Output out;
	uint8_t *head;               /* its first bytes */
	Payload payloads[MOST_FRAMES];
	int frames;                  /* written or queued */
	size_t most;                 /* the sum of largest_frame() for those that are written */
	Lossy lossy;                 /* opened when it is needed */
	Queued queue[VP8_QUEUE];
	int waiting;
	/* Recent rectangles. Later frames often repeat one of them. */
	uint8_t *saved;
	int slots, next;
	struct {
		int w, h, frame;
	} recent[SLOTS];
};

Movie *
movie_new(Image *img, const WebPConfig *config, uint32_t background)
{
	const int canvas = 4 * img->width * img->height;
	Movie *m = calloc(1, sizeof(*m));
	if (!m)
		return NULL;
	m->img = img;
	m->config = *config;
	m->background = background;
	if (img->target == PNG_OUT)
		return m;
	/* The cache is optional. */
	m->slots = SAVED / canvas < SLOTS ? SAVED / canvas : SLOTS;
	if (m->slots && !(m->saved = malloc(canvas * m->slots)))
		m->slots = 0;
	return m;
}

void
movie_free(Movie *m)
{
	if (!m)
		return;
	png_movie_free(m->png);
	lossy_close(&m->lossy);
	vp8l_free(m->vp8l);
	free(m->coded.data);
	free(m->before);
	output_clear(&m->out);
	free(m->saved);
	free(m);
}

/* Animated WebP can keep a pixel by alpha-blending transparent black.
 * Use this for lossless opaque replacements. An erasure or a partial alpha
 * must be stored as it is. Build the difference in the old canvas. */
static int
blend_delta(Movie *m, Rect r)
{
	const Image *img = m->img;
	int reused = 0;
	/* Adding transparent black as a 257th color disables VP8L palette
	 * coding. The palette of a GIF which is not resized may be full. */
	if (!img->resized && palette_count(img->frame + 4 * (r.y * img->width + r.x), r.w, r.h,
			4 * img->width, 255, 0) == 256)
		return 0;
	for (int y = r.y; y < r.y + r.h; y++) {
		const uint32_t *src = (const uint32_t *) img->frame + y * img->width + r.x;
		uint32_t *dst = m->before + y * img->width + r.x;
		for (int x = 0; x < r.w; x++) {
			if (src[x] == dst[x]) {
				reused += src[x] != 0;
				dst[x] = 0;
			}
			else if (src[x] >> 24 == 255)
				dst[x] = src[x];
			else
				return 0;
		}
	}
	return reused > r.w * r.h / 8;
}

/* The header of a frame, whose payload has an even size */
static void
put_frame(uint8_t *p, const Queued *q, size_t payload)
{
	p = put_chunk(p, "ANMF", ANMF_CHUNK_SIZE + payload);
	put24(p, q->rect.x / 2);
	put24(p + 3, q->rect.y / 2);
	put24(p + 6, q->rect.w - 1);
	put24(p + 9, q->rect.h - 1);
	put24(p + 12, q->duration);
	p[15] = q->blend ? 0 : 2;
}

/* A transparent pixel, which leaves the canvas as it is */
static const uint8_t hold[16] = {
	'V', 'P', '8', 'L', 8, 0, 0, 0, 0x2f, 0, 0, 0, ALPHA_FLAG, 0x88, 0x88, 0x08,
};

/* Start a frame whose payload has this size, and note where that begins. */
static int
start_frame(Movie *m, const Queued *q, size_t size, Payload *p)
{
	uint8_t head[FRAME];
	const size_t profile = m->img->profile.size ? chunk_size(m->img->profile.size) : 0;
	m->most += largest_frame(q->rect.w, q->rect.h);
	if (m->out.size + FRAME + size + profile > MOST_MOVIE) {
		/* Frames that waited for the encoder can be larger than largest_frame(). Those
		 * of a careful attempt can't. */
		if (HEADER + m->most + profile <= MOST_MOVIE)
			need_care();
		return 413;
	}
	put_frame(head, q, size);
	if (!output_write(&m->out, head, FRAME))
		return 413;
	*p = (Payload) { .start = output_end(&m->out), .size = size };
	return 0;
}

static void
end_frame(Movie *m, int index, const Payload *p)
{
	if (p->alpha)
		m->head[20] |= ALPHA_FLAG;
	m->payloads[index] = *p;
}

/* Append a frame to the output. It shows the same as an earlier one, nothing
 * new, the given chunk of a lossless picture, or a queued one. */
static int
write_frame(Movie *m, const Queued *q, int index, const Buffer *chunk, int picture)
{
	const Payload *const same = q->same >= 0 ? &m->payloads[q->same] : NULL;
	const int nothing = q->same == HOLD;
	Payload p;
	const int status = start_frame(m, q, same ? same->size : nothing ? sizeof(hold) :
		chunk ? chunk->size : lossy_size(&m->lossy, picture), &p);
	if (status)
		return status;
	if (!(same ? output_copy(&m->out, same->start, p.size)
			: nothing ? output_write(&m->out, hold, p.size)
			: chunk ? output_write(&m->out, chunk->data, p.size)
			: lossy_write(&m->lossy, picture, &m->out)))
		return 413;
	p.alpha = same ? same->alpha : nothing || (chunk ? chunk->data[12] & ALPHA_FLAG : alpha_size(&m->lossy, picture) > 0);
	end_frame(m, index, &p);
	return 0;
}

/* Code the queued pictures, then write their frames in order. */
static int
flush(Movie *m)
{
	int status = m->lossy.count && !vp8_flush(m->lossy.vp8) ? 413 : 0;
	for (int i = 0, picture = 0; i < m->waiting && !status; i++) {
		const Queued *q = &m->queue[i];
		status = write_frame(m, q, m->frames - m->waiting + i, NULL, picture);
		picture += q->same == PICTURE;
	}
	m->lossy.count = m->lossy.alpha.size = 0;
	m->waiting = 0;
	return status;
}

/* Match all BGRA samples, including hidden colors. Identical rectangles
 * can reuse a payload at different offsets or with different delays. */
static int
find_recent(const Movie *m, const uint8_t *pixels, int stride, Rect r)
{
	const int width = 4 * r.w;
	for (int i = 0; i < m->slots; ++i) {
		if (m->recent[i].w != r.w || m->recent[i].h != r.h)
			continue;
		const uint8_t *copy = m->saved + i * stride * m->img->height;
		int row = 0;
		while (row < r.h && !memcmp(copy + row * width, pixels + row * stride, width))
			row++;
		if (row == r.h)
			return m->recent[i].frame;
	}
	return PICTURE;
}

static void
save_recent(Movie *m, const uint8_t *pixels, int stride, Rect r)
{
	if (!m->slots)
		return;
	uint8_t *copy = m->saved + m->next * stride * m->img->height;
	for (int y = 0; y < r.h; y++)
		memcpy(copy + y * 4 * r.w, pixels + y * stride, 4 * r.w);
	m->recent[m->next].w = r.w;
	m->recent[m->next].h = r.h;
	m->recent[m->next].frame = m->frames;
	m->next = (m->next + 1) % m->slots;
}

/* A frame in the simple way, for which there is always enough memory */
static int
add_plain(Movie *m, const Queued *q, const uint8_t *pixels, int stride)
{
	const int w = q->rect.w, h = q->rect.h;
	Plain plain;
	vp8l_plan_plain(&plain, (const uint32_t *) pixels, stride / 4, w, h);
	Payload p;
	int status = start_frame(m, q, chunk_size(plain.size), &p);
	if (!status)
		status = write_plain(&plain, pixels, stride, w, h, &m->out);
	if (status)
		return status;
	p.alpha = plain.alpha;
	end_frame(m, m->frames, &p);
	return 0;
}

/* Whether the simple way needs less than these chunks. This happens with noise. */
static int
too_large(const Queued *q, size_t size)
{
	return FRAME + size > (size_t) largest_frame(q->rect.w, q->rect.h);
}

static int
add_lossless(Movie *m, const Queued *q, const uint8_t *pixels, int stride)
{
	m->coded.size = 0;
	const int w = q->rect.w, h = q->rect.h;
	if (q->same == PICTURE && (add_picture(m->vp8l, &m->config, pixels, stride, w, h, 0, &m->coded) ||
			too_large(q, m->coded.size))) {
		free(m->coded.data);
		m->coded = (Buffer) { 0 };
		return add_plain(m, q, pixels, stride);
	}
	return write_frame(m, q, m->frames, &m->coded, 0);
}

static int
add_lossy(Movie *m, const Queued *q, const uint8_t *pixels, int stride)
{
	/* The memory for a large picture is only bounded at the start of the
	 * queue. Smaller ones together stay below a similar limit. */
	enum { SYMBOLS = 1 << 19 };
	const size_t area = q->same == PICTURE ? q->rect.w * q->rect.h : 0;
	const int alone = area > SYMBOLS || m->img->careful;
	int status = 0;
	if (alone || m->waiting == VP8_QUEUE || (m->lossy.count && vp8_symbols(m->lossy.vp8) + area > SYMBOLS))
		status = flush(m);
	if (!status && area) {
		if (!m->lossy.vp8)
			status = lossy_open(&m->lossy, (int) m->config.quality);
		if (!status)
			status = lossy_add(&m->lossy, pixels, stride, q->rect.w, q->rect.h);
		if (!status)
			status = lossy_alpha(&m->lossy, q->rect.w, q->rect.h, 0);
		/* This one can need too much memory. Its pixels are still there. */
		if (alone && (status || !vp8_flush(m->lossy.vp8) || too_large(q, lossy_size(&m->lossy, 0)))) {
			lossy_close(&m->lossy);
			return add_plain(m, q, pixels, stride);
		}
	}
	if (status)
		return status;
	if (!alone) {
		m->queue[m->waiting++] = *q;
		return 0;
	}
	status = write_frame(m, q, m->frames, NULL, 0);
	m->lossy.count = m->lossy.alpha.size = 0;
	return status;
}

/* With one place for the whole output, all memory that a frame needs for a while is
 * free again after it, in one piece. Next to a very large canvas, there is only room
 * for shorter files. */
static void
make_room(Movie *m)
{
	size_t most = m->img->careful ? MOST_MOVIE : HEADER, room;
	while (!output_space(&m->out, most, &room) && most > HEADER)
		most /= 2;
}

static int
begin(Movie *m)
{
	const Image *img = m->img;
	prepare_encoding(img, &m->config);
	if (m->config.lossless) {
		if (!m->brief)
			m->before = calloc(img->width * img->height, 4);
		m->vp8l = vp8l_new();
		if ((!m->before && !m->brief) || !m->vp8l)
			return 413;
	}
	make_room(m);
	if (!(m->head = output_add(&m->out, HEADER)))
		return 413;
	put_file(m->head, HEADER);
	put_extended(m->head + 12, ANIMATION_FLAG, img->width, img->height);
	put32(put_chunk(m->head + 12 + 8 + VP8X_CHUNK_SIZE, "ANIM", ANIM_CHUNK_SIZE), m->background);
	return 0;
}

int
movie_remember(Movie *m)
{
	const Image *img = m->img;
	const size_t size = (size_t) 4 * img->width * img->height;
	m->brief = img->careful;
	if (!m->brief || !m->frames || !m->config.lossless)
		return 1;
	if ((m->before = malloc(size)))
		memcpy(m->before, img->frame, size);
	return m->before != NULL;
}

static int
add_png(Movie *m, unsigned duration, Rect r)
{
	const Image *img = m->img;
	if (!m->png) {
		const PngPicture canvas = { .pixels = img->frame, .w = img->width, .h = img->height };
		make_room(m);
		m->png = png_movie_new(&canvas, &m->out);
	}
	const int good = m->png && png_movie_add(m->png, duration, r);
	/* Leave the memory for the next frame. */
	if (good && img->careful)
		png_movie_trim(m->png);
	return good ? 0 : 413;
}

int
movie_add(Movie *m, unsigned duration, Rect r, unsigned left)
{
	const Image *img = m->img;
	if (img->target == PNG_OUT)
		return add_png(m, duration, r);
	const int stride = 4 * img->width, first = !m->frames;
	/* Every frame which is not written yet adds at least a header and the
	 * smallest payload. A repeated payload is copied in full. */
	if (left && img->budget && least_file(first ? HEADER : m->out.size, m->waiting + left) >= (int) img->budget)
		return 204;
	int status = m->frames == MOST_FRAMES ? 413 : first ? begin(m) : 0;
	if (status)
		return status;
	Queued q = { .rect = { 0, 0, 1, 1 }, .duration = duration, .blend = 1, .same = HOLD };
	const uint8_t *pixels = NULL;
	if (!rect_empty(r)) {
		/* WebP stores offsets in units of two pixels. */
		r = (Rect) { r.x & ~1, r.y & ~1, r.w + (r.x & 1), r.h + (r.y & 1) };
		/* The canvas is transparent around the first frame. Some programs only
		 * see that if the file says so. */
		if (first && (r.w < img->width || r.h < img->height))
			m->head[20] |= ALPHA_FLAG;
		q.rect = r;
		q.blend = !first && m->config.lossless && blend_delta(m, r);
		pixels = (q.blend ? (const uint8_t *) m->before : img->frame) + r.y * stride + 4 * r.x;
		q.same = find_recent(m, pixels, stride, r);
		if (q.same == PICTURE)
			save_recent(m, pixels, stride, r);
	}
	/* A careful attempt can do without the memory of the encoders. */
	if (img->careful)
		optional_requests(1);
	status = m->config.lossless ? add_lossless(m, &q, pixels, stride) : add_lossy(m, &q, pixels, stride);
	if (m->brief) {
		free(m->before);
		m->before = NULL;
	}
	for (int y = r.y; pixels && m->before && y < r.y + r.h; y++) {
		const size_t at = y * img->width + r.x;
		memcpy(m->before + at, (const uint32_t *) img->frame + at, 4 * r.w);
	}
	m->frames++;
	if (img->careful) {
		/* Leave the memory for the next frame in one piece. */
		lossy_close(&m->lossy);
		if (m->vp8l)
			vp8l_trim(m->vp8l);
		free(m->coded.data);
		m->coded = (Buffer) { 0 };
		optional_requests(0);
	}
	return status;
}

int
movie_finish(Movie *m, unsigned loops, Output *out)
{
	const int status = m->png ? png_movie_finish(m->png, loops) ? 0 : 413 : flush(m);
	if (status)
		return status;
	if (!m->png) {
		put32(m->head + 4, m->out.size - 8);
		/* There are 16 bits for this number. */
		loops = loops < 65535 ? loops : 65535;
		m->head[HEADER - 2] = loops;
		m->head[HEADER - 1] = loops >> 8;
	}
	*out = m->out;
	m->out = (Output) { 0 };
	return 0;
}

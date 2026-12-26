/* WebP containers for stills and animations. See
 * https://developers.google.com/speed/webp/docs/riff_container */
#include "webp.h"
#include <stdlib.h>
#include <string.h>
#include <wasm_simd128.h>
#include "alpha-mask.h"
#include "careful.h"
#include "geometry.h"
#include "marks.h"
#include "png-writer.h"
#include "shrink.h"
#include "simd.h"
#include "vp8/encoder.h"
#include "vp8l.h"
#include "webp-choice.h"

/* The bytes of these chunks, the last one without its picture, and the flags in the first one */
enum { VP8X_CHUNK_SIZE = 10, ANIM_CHUNK_SIZE = 6, ANMF_CHUNK_SIZE = 16 };
enum { ANIMATION_FLAG = 2, ALPHA_FLAG = 16, ICCP_FLAG = 32 };

static void
put16(uint8_t *p, unsigned x)
{
	p[0] = x;
	p[1] = x >> 8;
}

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

/* Returns where the payload goes. */
static uint8_t *
put_head(uint8_t *p, const char tag[4], size_t payload)
{
	memcpy(p, tag, 4);
	put32(p + 4, payload);
	return p + 8;
}

/* The same, and the padding */
static uint8_t *
put_chunk(uint8_t *p, const char tag[4], size_t payload)
{
	if (payload & 1)
		p[8 + payload] = 0;
	return put_head(p, tag, payload);
}

/* ---- Pictures in memory ---- */

/* In promises: a picture of BGRA pixels, whose rows are so many bytes apart,
 * up to the last pixel of the last one */
#define PIXEL_SIDES(stride, w, h) (VP8L_SIDES(w, h) && (stride) % 4 == 0 && (stride) >= 4 * (w) && (stride) <= 1 << 15)
#define PIXELS(p, stride, w, h) (PIXEL_SIDES(stride, w, h) && PRODUCT((h) - 1, stride) <= 1 << 28 && object(p, PRODUCT((h) - 1, stride) + 4 * (w)))

/* Its size in the forms that the encoders have in their promises. These are
 * facts for the proofs. */
/* Proof: products */
static inline void
rows_as_product(int stride, int h)
PROMISE(
	needs(h >= 1 && h <= 8192 && stride >= 0 && stride <= 1 << 15)
	writes()
	gives((size_t) stride * (h - 1) == PRODUCT(h - 1, stride) && PRODUCT(h - 1, stride) <= 1 << 28)
)
{
	(void) stride, (void) h;
}

/* Proof: products */
static inline void
area_as_product(int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h))
	writes()
	gives((size_t) w * h == PRODUCT(h, w) && PRODUCT(h, w) >= 1 && PRODUCT(h, w) <= VP8L_AREA)
)
{
	(void) w, (void) h;
}

/* Proof: products */
static inline void
words_as_product(int words, int h)
PROMISE(
	needs(h >= 1 && h <= 8192 && words >= 0 && words <= 8192)
	writes()
	gives(((size_t) h - 1) * words == PRODUCT(h - 1, words))
)
{
	(void) words, (void) h;
}

/* Proof: products */
static inline void
words_as_bytes(int rows, int words)
PROMISE(
	needs(rows >= 0 && rows <= 8192 && words >= 0 && words <= 8192)
	writes()
	gives(4 * PRODUCT(rows, words) == PRODUCT(rows, 4 * words) && PRODUCT(rows, words) <= 1 << 26)
)
{
	(void) rows, (void) words;
}

/* Proof: separate */
static inline void
reach_as_product(int stride, int w, int h)
PROMISE(
	needs(PIXEL_SIDES(stride, w, h))
	writes()
	gives(sizeof(uint32_t) * VP8L_REACH(stride / 4, w, h) == PRODUCT(h - 1, stride) + 4 * w)
)
{
	area_as_product(w, h);
	(void) picture_size(w, h);
	words_as_product(stride / 4, h);
	words_as_bytes(h - 1, stride / 4);
}

static inline void
picture_facts(int stride, int w, int h)
{
	rows_as_product(stride, h);
	area_as_product(w, h);
	reach_as_product(stride, w, h);
}

/* ---- Lossy pictures ---- */

typedef struct {
	int open;                    /* are the encoders there? */
	Vp8 *vp8;
	Vp8l *vp8l;
	uint8_t *plane;              /* alpha of the current picture */
	size_t room;
	int opaque;                  /* it has none */
	Buffer alpha;                /* of all queued pictures */
	size_t ends[VP8_QUEUE];
	int count;
} Lossy;

/* What the proofs have to know about it, if its encoders are there or not */
#define LOSSY_COUNT(l) ((l)->count >= 0 && (l)->count <= VP8_QUEUE && (l)->room <= VP8L_AREA && \
	((l)->open || ((l)->room == 0 && (l)->alpha.room == 0)))
#define LOSSY_STATE(say, l) say(LOSSY_COUNT(l)) \
	say(growing((l)->vp8, (l)->open, vp8_bytes)) say(growing((l)->vp8l, (l)->open, sizeof(Vp8l))) \
	VP8L_STATE(say, (l)->open, (l)->vp8l) \
	say(growing((l)->plane, (l)->room, (l)->room)) say(BUFFER(&(l)->alpha))
/* An encoder for lossless pictures, if it's there. say is needs or gives. */
#define VP8L_STATE(say, there, v) say(!(there) || VP8L_COUNT(v)) say(!(there) || VP8L_TOKENS(v)) say(!(there) || VP8L_SCRATCH(v)) \
	say(!(there) || VP8L_MASK(v, above)) say(!(there) || VP8L_MASK(v, left))

/* Returns an HTTP status, or 0. */
static int
lossy_open(Lossy *l, int quality)
PROMISE(
	needs(object(l, sizeof(Lossy)))
	writes(*l, heap)
	gives(returned == 0 || returned == 413)
	gives(l->open == !returned && LOSSY_COUNT(l) && l->count == 0)
	gives(growing(l->vp8, l->open, vp8_bytes))
	gives(growing(l->vp8l, l->open, sizeof(Vp8l)))
	gives(!l->open || VP8L_EMPTY(l->vp8l))
	gives(missing(l->plane) && l->room == 0 && missing(l->alpha.data) && l->alpha.size == 0 && l->alpha.room == 0)
)
{
	Vp8Tuning tuning;
	vp8_tuning(&tuning, quality);
	Vp8 *const vp8 = vp8_new(&tuning);
	Vp8l *const vp8l = vp8 ? vp8l_new(0) : NULL;
	*l = (Lossy) { 0 };
	if (!vp8l) {
		vp8_free(vp8);
		return 413;
	}
	l->vp8 = vp8;
	l->vp8l = vp8l;
	l->open = 1;
	return 0;
}

static void
lossy_close(Lossy *l)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->room <= VP8L_AREA && VP8(l->vp8))
	VP8L_NEEDS(l->vp8l)
	needs(growing(l->plane, l->room, l->room)) needs(BUFFER(&l->alpha))
	writes(*l, whole(l->vp8), whole(l->vp8l), heap)
	frees(l->vp8, l->vp8l, l->plane, l->alpha.data, l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left)
	gives(!l->open && l->count == 0 && l->room == 0 && l->alpha.size == 0 && l->alpha.room == 0)
	gives(missing(l->vp8) && missing(l->vp8l) && missing(l->plane) && missing(l->alpha.data))
)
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
PROMISE(needs(PIXELS(bgra, stride, w, h)) writes())
{
	for (int y = 0; y < h; y++)
	COUNTS(y, h)
	{
		const uint8_t *const row = bgra + row_offset(y, h, stride);
		v128_t all = wasm_i32x4_splat(-1);
		int x = 0;
		for (; x + 16 <= w; x += 16)
		COUNTS(x, w, all)
			all = wasm_v128_and(all, wasm_v128_and(
				wasm_v128_and(wasm_v128_load(row + 4 * x), wasm_v128_load(row + 4 * x + 16)),
				wasm_v128_and(wasm_v128_load(row + 4 * x + 32), wasm_v128_load(row + 4 * x + 48))));
		unsigned rest = 255;
		for (; x < w; x++)
		COUNTS(x, w, rest)
			rest &= row[4 * x + 3];
		if (rest != 255 || !wasm_i32x4_all_true(wasm_i32x4_eq(wasm_u32x4_shr(all, 24), wasm_i32x4_splat(255))))
			return 0;
	}
	return 1;
}

STEP void
copy_alpha(const uint8_t *bgra, int stride, int w, int h, uint8_t *plane)
PROMISE(
	needs(PIXELS(bgra, stride, w, h))
	needs(PRODUCT(h, w) <= VP8L_AREA && object(plane, PRODUCT(h, w)))
	writes(whole(plane))
)
{
	for (int y = 0; y < h; y++)
	COUNTS(y, h, whole(plane))
	{
		const uint8_t *const row = bgra + row_offset(y, h, stride);
		uint8_t *const out = plane + line_start(y, h, w);
		int x = 0;
		for (; x + 16 <= w; x += 16)
		COUNTS(x, w, whole(plane))
		{
			const v128_t a = wasm_u32x4_shr(wasm_v128_load(row + 4 * x), 24);
			const v128_t b = wasm_u32x4_shr(wasm_v128_load(row + 4 * x + 16), 24);
			const v128_t c = wasm_u32x4_shr(wasm_v128_load(row + 4 * x + 32), 24);
			const v128_t d = wasm_u32x4_shr(wasm_v128_load(row + 4 * x + 48), 24);
			wasm_v128_store(out + x, wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d)));
		}
		for (; x < w; x++)
		COUNTS(x, w, whole(plane))
			out[x] = row[4 * x + 3];
	}
}

/* What nobody sees of a picture, or NULL */
#define HIDDEN(unseen, w, h) (missing(unseen) || object(unseen, sizeof(Unseen) * VP8_MACROBLOCKS(w, h)))

/* Queue the colors of a picture, and copy its alpha. If `unseen` is there, all
 * pixels are opaque, but nobody sees these squares. */
static int
lossy_add(Lossy *l, const uint8_t *bgra, int stride, int w, int h, const Unseen *unseen, int moving)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->room <= VP8L_AREA && VP8(l->vp8))
	needs(growing(l->plane, l->room, l->room))
	needs(PIXELS(bgra, stride, w, h))
	needs(HIDDEN(unseen, w, h))
	writes(l->opaque, pointer(l->plane), l->room, whole(l->vp8), heap; IF_ANY(l->plane))
	frees(l->plane)
	gives(returned == 0 || returned == 413)
	gives(renewed(l->plane, l->room, l->room) && l->room <= VP8L_AREA)
	gives(returned || unseen || l->opaque || l->room >= (size_t) w * h)
)
{
	picture_facts(stride, w, h);
	const size_t n = (size_t) w * h;
	if (unseen)
		return vp8_add_visible(l->vp8, bgra, stride, w, h, unseen) ? 0 : 413;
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
	return vp8_add(l->vp8, bgra, stride, w, h, l->opaque ? NULL : l->plane, moving) ? 0 : 413;
}

/* Then write its alpha: that of these squares, or else of `visible` if it is there, or its own.
 * With search, this takes more time and less space. Proof: parts 2 */
static int
lossy_alpha(Lossy *l, const Unseen *unseen, uint8_t *visible, int w, int h, int search)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->open && l->count < VP8_QUEUE && VP8L_SIDES(w, h))
	LOSSY_STATE(needs, l)
	needs(HIDDEN(unseen, w, h))
	needs(missing(visible) || object(visible, (size_t) w * h))
	needs(unseen || visible || l->opaque || l->room >= (size_t) w * h)
	writes(heap, l->count, l->ends, VP8L_ALL(l->vp8l); IF_ANY(l->plane); IF_ANY(visible); l->alpha.data != NULL: whole(l->alpha.data); l->alpha)
	frees(l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left, l->alpha.data)
	VP8L_GIVES(l->vp8l)
	gives(BUFFER_THEN(&l->alpha) && (returned == 0 || returned == 413) && l->count == before(l->count) + 1)
)
{
	(void) macroblocks(w, h);
	picture_facts(4 * w, w, h);
	int status = 0;
	if (unseen)
		status = mask_write(unseen, w, h, &l->alpha) ? 0 : 413;
	else if (visible)
		status = vp8l_alpha(l->vp8l, visible, w, h, search, &l->alpha);
	else if (!l->opaque)
		status = vp8l_alpha(l->vp8l, l->plane, w, h, search, &l->alpha);
	l->ends[l->count++] = l->alpha.size;
	return status;
}

/* Where the alpha of a queued picture ends. It never needs these limits. */
static size_t
alpha_end(const Lossy *l, int i)
{
	return i < 0 || i >= VP8_QUEUE ? 0 : l->ends[i] < l->alpha.size ? l->ends[i] : l->alpha.size;
}

/* Zero for an opaque picture. */
static size_t
alpha_size(const Lossy *l, int i)
{
	const size_t start = i > 0 ? alpha_end(l, i - 1) : 0, end = alpha_end(l, i);
	return start < end ? end - start : 0;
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
PROMISE(needs(object(out, sizeof(Output)) && object(tag, 4)) writes(*out, heap))
{
	const uint8_t size[4] = { payload, payload >> 8, payload >> 16, payload >> 24 };
	return output_write(out, tag, 4) && output_write(out, size, 4);
}

/* Append the chunks of a queued picture. Returns 0 if memory runs out. */
static int
lossy_write(const Lossy *l, int i, Output *out)
PROMISE(
	needs(object(l, sizeof(Lossy)) && VP8(l->vp8) && object(out, sizeof(Output)))
	needs(BUFFER(&l->alpha))
	writes(whole(l->vp8), *out, heap)
)
{
	const size_t alpha = alpha_size(l, i), size = vp8_size(l->vp8, i);
	if (alpha && !(write_head(out, "ALPH", alpha) &&
			output_write(out, l->alpha.data + alpha_end(l, i) - alpha, alpha) && output_write(out, "", alpha & 1)))
		return 0;
	return write_head(out, "VP8 ", size) && vp8_write(l->vp8, i, out) && output_write(out, "", size & 1);
}

/* ---- Stills ---- */

static void
put_extended(uint8_t *p, unsigned flags, unsigned w, unsigned h)
{
	p = put_head(p, "VP8X", VP8X_CHUNK_SIZE);
	put32(p, flags);
	put24(p + 4, w - 1);
	put24(p + 7, h - 1);
}

/* The start of a file with this size */
static void
put_file(uint8_t *p, size_t size)
{
	memcpy(put_head(p, "RIFF", size - 8), "WEBP", 4);
}

/* The bytes of planes, in the ways of codec.h and of the encoder. The brightness has four
 * times as many as each color. Proof: products */
static inline void
planes_as_products(int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h))
	writes()
	gives(VP8_PLANES(w, h) == PRODUCT((h + 15) & ~15, (w + 15) & ~15) / 2 * 3)
	gives(PRODUCT((h + 15) & ~15, (w + 15) & ~15) == 4 * PRODUCT(((h + 15) & ~15) / 2, ((w + 15) & ~15) / 2))
)
{
	(void) w, (void) h;
}

/* The bytes of a still in front of its picture */
#define STILL_HEAD(alpha) ((alpha) ? 12 + 8 + VP8X_CHUNK_SIZE : 12)

/* Append the file of the only queued picture, whose colors and alpha are coded. What nobody needs any
 * more is free before the output grows. */
static int
write_still(Lossy *l, int alpha, int w, int h, Output *out)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->room <= VP8L_AREA && growing(l->plane, l->room, l->room) && VP8(l->vp8))
	needs(BUFFER(&l->alpha) && VP8L_SIDES(w, h) && object(out, sizeof(Output)))
	writes(heap, pointer(l->plane), l->room, *out, whole(l->vp8); IF_ANY(l->plane))
	frees(l->plane)
	gives(returned == 0 || returned == 413)
	gives(missing(l->plane) && l->room == 0)
)
{
	free(l->plane);
	l->plane = NULL;
	l->room = 0;
	const size_t head = STILL_HEAD(alpha);
	uint8_t *const p = output_add(out, head);
	if (!p)
		return 413;
	put_file(p, head + lossy_size(l, 0));
	if (alpha)
		put_extended(p + 12, ALPHA_FLAG, w, h);
	return lossy_write(l, 0, out) ? 0 : 413;
}

/* ---- Lossless pictures ---- */

/* In promises: append something for a picture */
#define ADDS_PICTURE(v, bgra, stride, w, h, out) \
	VP8L_NEEDS(v) \
	needs(object(out, sizeof(Buffer)) && BUFFER(out)) \
	needs(PIXELS(bgra, stride, w, h)) \
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out)) \
	frees((v)->tokens, (v)->scratch, (v)->above, (v)->left, (out)->data) \
	VP8L_GIVES(v) \
	gives(BUFFER_THEN(out))

/* The payload with at most 256 colors, or 415 */
static int
add_few_colors(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int search, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(out->size >= before(out->size))
)
{
	picture_facts(stride, w, h);
	return vp8l_colors(v, (const uint32_t *) bgra, stride / 4, w, h, search, out);
}

static int
add_many_colors(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(out->size >= before(out->size))
)
{
	picture_facts(stride, w, h);
	return vp8l_any(v, (const uint32_t *) bgra, stride / 4, w, h, out);
}

/* Append the payload of a lossless picture. */
static int
add_payload(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int search, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(out->size >= before(out->size))
)
{
	const int status = add_few_colors(v, bgra, stride, w, h, search, out);
	return status == 415 ? add_many_colors(v, bgra, stride, w, h, out) : status;
}

/* Append a chunk with its header and padding. After a failure, all memory for
 * the encoder is free again. */
static int
add_chunk(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int search, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(returned || out->size >= before(out->size) + 8)
)
{
	const size_t start = out->size, head = start + 8;
	if (!buffer_reserve(out, 8))
		return 413;
	out->size = head;
	const int status = add_payload(v, bgra, stride, w, h, search, out);
	const size_t payload = out->size - head;
	if (status || !buffer_reserve(out, payload & 1)) {
		vp8l_trim(v);
		out->size = start;
		return 413;
	}
	put_chunk(out->data + start, "VP8L", payload);
	out->size = start + chunk_size(payload);
	return 0;
}

/* The same if there is not enough memory for these coders. This only needs
 * room for the chunk. */
static int
write_plain(const Plain *p, const uint8_t *bgra, int stride, int w, int h, Output *out)
PROMISE(
	needs(object(p, sizeof(Plain)) && PLAIN(p) && object(out, sizeof(Output)))
	needs(PIXELS(bgra, stride, w, h))
	writes(*out, heap)
)
{
	picture_facts(stride, w, h);
	return write_head(out, "VP8L", p->size) && vp8l_write_plain(p, (const uint32_t *) bgra, stride / 4, w, h, out) &&
		output_write(out, "", p->size & 1) ? 0 : 413;
}

/* ---- The simple way for stills ---- */

static uint32_t
nearest_level(float v)
{
	return v > 0 ? v < 255 ? v + 0.5f : 255 : 0;
}

/* What put_pixels() in vp8/pixels.c shows, for a single pixel */
static uint32_t
shown(int y, int u, int v)
PROMISE(needs(y >= 0 && y <= 255 && u >= 0 && u <= 255 && v >= 0 && v <= 255) writes())
{
	const float light = (y - 16) * (255 / 219.0f), blue = (u - 128) * (255 / 224.0f), red = (v - 128) * (255 / 224.0f);
	return nearest_level(light + 1.772f * blue) | nearest_level(light - 0.344136f * blue - 0.714136f * red) << 8 |
		nearest_level(light + 1.402f * red) << 16 | 255u << 24;
}

/* Replace the planes by pixels. */
static int
planes_to_frame(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && !img->whole_colors && img->frame == NULL && PLANES(img))
	writes(pointer(img->frame), pointer(img->planes), heap)
	frees(img->planes)
	gives(used_up(img->planes) && (img->planes == NULL) == !!returned)
	gives(returned ? FRAME(img) : missing(img->frame))
)
{
	const int w = img->width, h = img->height, stride = vp8_stride(w), rows = vp8_rows(h);
	const size_t brightness = product(rows, stride), color = product(rows / 2, stride / 2);
	const uint8_t *const planes = img->planes;
	uint32_t *const frame = malloc(picture_size(w, h));
	if (!frame)
		return 0;
	planes_as_products(w, h);
	exchanged(w, h);
	for (int row = 0; row < h; row++)
	COUNTS(row, h, whole(frame))
	{
		uint32_t *const to = frame + line_start(row, h, w);
		const uint8_t *const y = planes + line_start(row, rows, stride);
		const uint8_t *const u = planes + brightness + line_start(row / 2, rows / 2, stride / 2), *const v = u + color;
		for (int x = 0; x < w; x++)
		COUNTS(x, w, whole(frame))
			to[x] = shown(y[x], u[x / 2], v[x / 2]);
	}
	free(img->planes);
	img->planes = NULL;
	img->frame = (uint8_t *) frame;
	return 1;
}

/* A buffer without any memory */
#define NO_BUFFER(b) (missing((b)->data) && (b)->size == 0 && (b)->room == 0)
/* In gives(): it is empty, new, or as before */
#define BUFFER_AFTER(b) (((b)->room == 0 ? missing((b)->data) : before((b)->room) == 0 ? object((b)->data, (b)->room) \
	: !__CPROVER_was_freed(before((b)->data)) && (b)->room == before((b)->room) && points((b)->data, before((b)->data))) && \
	(b)->size <= (b)->room && (b)->room <= MOST_BUFFER)

/* The whole lossless file, or nothing if there is not enough memory */
static void
make_lossless(const Image *img, Buffer *file)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	writes(*file, heap)
	gives(BUFFER(file))
)
{
	const int w = img->width, h = img->height;
	(void) picture_size(w, h);
	Vp8l *v = vp8l_new(!img->lossless);
	Buffer b = { 0 };
	int status = 413;
	if (v && buffer_reserve(&b, 12)) {
		b.size = 12;
		status = add_chunk(v, img->frame, 4 * w, w, h, 1, &b);
	}
	vp8l_free(v);
	if (status) {
		free(b.data);
		return;
	}
	put_file(b.data, b.size);
	*file = b;
}

/* Append this file. The buffer is empty then. */
static int
take_file(Buffer *file, Output *out)
PROMISE(
	needs(object(file, sizeof(Buffer)) && BUFFER(file) && file->size > 0 && object(out, sizeof(Output)))
	writes(*file, *out, heap)
	frees(file->data)
	gives(NO_BUFFER(file))
)
{
	const Buffer b = *file;
	*file = (Buffer) { 0 };
	return output_take(out, b.data, b.size) ? 0 : 413;
}

/* There is a lossy file with so many bytes. Make a lossless one as well if that may pay.
 * The pixels are free after that. */
static void
try_lossless(Image *img, const Guess *guess, size_t lossy, Buffer *file)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && img->planes == NULL && object(guess, sizeof(Guess)))
	needs(object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	writes(pointer(img->frame), pointer(img->planes), *file, heap)
	frees(img->frame)
	gives(gone(before(img->frame)) && missing(img->frame) && missing(img->planes) && BUFFER(file))
)
{
	if (lossless_pays(guess, lossy))
		make_lossless(img, file);
	free_frame(img);
}

/* If there are pixels, `guess` is about them, and `file` can be their lossless file already. If the guess says
 * that it may pay, this makes one. The result is the lossless file if that isn't much larger than the lossy one.
 * If this fails for a lack of memory, the frame or the planes are often still there. Proof: parts 3 */
static int
encode_lossy(int quality, Image *img, const Guess *guess, Buffer *file, Output *out)
PROMISE(
	needs(object(img, sizeof(Image)) && !img->whole_colors && object(out, sizeof(Output)))
	needs(RESULT(img))
	needs(object(guess, sizeof(Guess)) && object(file, sizeof(Buffer)) && BUFFER(file))
	writes(pointer(img->frame), pointer(img->planes), *file, *out, heap)
	frees(img->frame, img->planes, file->data)
	gives(used_up(img->frame) && used_up(img->planes))
	gives(BUFFER_AFTER(file))
)
{
	const int w = img->width, h = img->height;
	(void) picture_size(w, h);
	planes_as_products(w, h);
	Lossy l;
	int status = lossy_open(&l, quality);
	if (!status)
		status = !img->planes ? lossy_add(&l, img->frame, 4 * w, w, h, NULL, 0)
			: vp8_add_planes(l.vp8, img->planes, w, h) ? 0 : 413;
	if (!status && !vp8_flush(l.vp8))
		status = 413;
	const int alpha = !status && !img->planes && !l.opaque;
	/* What follows almost never needs more memory than the pixels. */
	const int only = img->planes || guess->large || file->data || lossless_first(guess);
	if (!status && only)
		free_frame(img);
	if (alpha)
		status = lossy_alpha(&l, NULL, NULL, w, h, 1);
	if (!status) {
		const size_t size = STILL_HEAD(alpha) + lossy_size(&l, 0);
		if (!only)
			try_lossless(img, guess, size, file);
		status = file->size && lossless_wins(file->size, size) ? take_file(file, out) : write_still(&l, alpha, w, h, out);
	}
	if (l.open)
		lossy_close(&l);
	return status;
}

int
encode_webp(const Settings *config, Image *img, Output *out)
{
	int status = 413;
	if (!img->careful) {
		/* Planes are always lossy. */
		const int exact = config->lossless && !img->planes;
		Guess guess = { 0 };
		Buffer file = { 0 };
		if (!exact && !img->planes) {
			Vp8Tuning tuning;
			vp8_tuning(&tuning, config->quality);
			exchanged(img->width, img->height);
			(void) picture_size(img->width, img->height);
			guess_sizes(&guess, (const uint32_t *) img->frame, img->width, img->height, tuning.step);
			if (config->quality >= 90 && !lossless_first(&guess))
				guess.few = !!small_palette(img);
		}
		if (exact || (!img->planes && lossless_first(&guess)))
			make_lossless(img, &file);
		if (!exact && !(file.size && lossless_enough(&guess, file.size)))
			status = encode_lossy(config->quality, img, &guess, &file, out);
		/* It is also good if there was not enough memory for the lossy one. */
		if (status == 413 && file.size)
			status = take_file(&file, out);
		free(file.data);
	}
	if (status != 413 || (img->planes && !planes_to_frame(img)) || !img->frame)
		return status;
	/* A few pictures take too many bits, or more memory than there is. The simple way always
	 * fits: its file has four bytes for each pixel, and PLAIN_HEAD more, at most. */
	const int w = img->width, h = img->height;
	Plain p;
	(void) picture_size(w, h);
	picture_facts(4 * w, w, h);
	vp8l_plan_plain(&p, (const uint32_t *) img->frame, w, w, h);
	uint8_t *const head = output_add(out, 12);
	if (!head || write_plain(&p, img->frame, 4 * w, w, h, out))
		return 413;
	put_file(head, out->size);
	return 0;
}

/* Insert a profile after the extended header, which stills may lack. */
int
add_rgb_profile(const Profile *profile, int w, int h, Output *file)
{
	/* The first piece of a file always has these bytes. */
	const uint8_t *const old = output_start(file, 25);
	if (!old)
		return 500;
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
	PICTURE = -1, HOLD = -2, /* no earlier frame, or no change at all */
	TOO_LARGE = -1,              /* a status: the simple way has to write this frame */
	SLOTS = 8, SAVED = 128 * 1024,
	/* A mask takes about as many bytes as so many pixels. */
	LEAST_HIDDEN = 4 * 256,
	FRAME_HEAD = 8 + ANMF_CHUNK_SIZE,
	HEADER = 12 + 8 + VP8X_CHUNK_SIZE + 8 + ANIM_CHUNK_SIZE,
};
_Static_assert(FRAME_HEADER == FRAME_HEAD, "check least_file");
_Static_assert(PLAIN_HEAD == VP8L_MORE, "check largest_frame");

typedef struct {
	int w, h, frame;
} Recent;

struct Movie {
	int width, height, careful;  /* as in the Image */
	/* For this format, only `png` and the output are used. It is there since the first frame. */
	int is_png, has_png;
	PngMovie *png;
	Settings config;
	uint32_t background;
	int brief;                   /* movie_remember() makes the copy in `before` */
	size_t profile;              /* the bytes that the file needs for it later */
	int frames;                  /* written or queued */
	/* The first bytes of the output. They are there since the first frame. */
	int begun;
	uint8_t *head;
	Output out;
	Payload payloads[MOST_FRAMES];
	size_t most;                 /* the sum of largest_frame() for those that are written */
	/* If the frames are lossless: the last canvas, and the encoder */
	int remembers;
	uint32_t *before;
	int codes;
	Vp8l *vp8l;
	Buffer coded;                /* the chunk of a frame */
	Lossy lossy;                 /* opened when it is needed */
	Queued queue[VP8_QUEUE];
	int waiting;
	/* The squares of the rectangle where a lossy frame keeps what is on
	 * the screen. There are none between two frames. Without this memory,
	 * no frame does it. */
	int hides;
	Unseen *hidden;
	/* The alpha of a frame which keeps such squares, if some of its pixels are transparent */
	int shows;
	uint8_t *visible;
	/* What is on the screen: the last pictures without changes that nobody sees, and marks for what a
	 * frame changes there, see marks.h. Without this memory, a lossy frame has the exact picture. */
	int leaves;
	uint32_t *screen;
	uint16_t *seen;
	int step;                    /* of waves of brightness */
	/* Recent rectangles, with their hidden squares behind them. Later
	 * frames often repeat one of them. */
	int slots, next;
	uint8_t *saved;
	Recent recent[SLOTS];
};
#ifdef CBMC
const size_t movie_bytes = sizeof(Movie);
#endif

/* In promises: the bytes of m->hidden */
#define MASK_SIZE(m) (sizeof(Unseen) * VP8_MACROBLOCKS((m)->width, (m)->height))

/* ---- The pixels of a canvas ---- */

/* In promises: a rectangle which isn't empty, and a canvas of this size */
#define PART_OF(r, width_, height_) (IN_CANVAS(r, width_, height_) && (r).w >= 1 && (r).h >= 1)
#define CANVAS(p, w, h) (VP8L_SIDES(w, h) && PRODUCT(h, w) <= VP8L_AREA && object(p, 4 * PRODUCT(h, w)))
/* The marks of a canvas, and the word behind them */
#define MARKED(marks, w, h) (PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w)) + 2))

/* The first pixel of a rectangle in a canvas */
static inline uint32_t
part_start(Rect r, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && PART_OF(r, w, h))
	writes()
	gives(PRODUCT(h, w) <= VP8L_AREA && returned < PRODUCT(h, w) && PRODUCT(r.h - 1, 4 * w) <= 1 << 28)
	gives(PRODUCT(r.h - 1, 4 * w) + 4 * r.w <= 4 * PRODUCT(h, w) - 4 * returned)
)
{
	inside(r.y, r.h, h, w);
	(void) product(h, w);
	(void) picture_size(w, r.h);
	return line_start(r.y, h, w) + r.x;
}

/* A smaller picture has no more macroblocks. */
static inline void
fewer_macroblocks(int w, int h, int all_w, int all_h)
PROMISE(
	needs(VP8L_SIDES(w, h) && VP8L_SIDES(all_w, all_h) && w <= all_w && h <= all_h)
	writes()
	gives(VP8_MACROBLOCKS(w, h) <= VP8_MACROBLOCKS(all_w, all_h) && VP8_MACROBLOCKS(all_w, all_h) <= 1 << 18)
)
{
	const uint32_t columns = MARK_WORDS(w), rows = MARK_WORDS(h), all_columns = MARK_WORDS(all_w), all_rows = MARK_WORDS(all_h);
	(void) macroblocks(w, h);
	(void) macroblocks(all_w, all_h);
	inside(0, rows, all_rows, columns);
	exchanged(all_rows, columns);
	inside(0, columns, all_columns, all_rows);
	exchanged(all_rows, all_columns);
}

/* Animated WebP can keep a pixel by alpha-blending transparent black.
 * Use this for lossless opaque replacements. An erasure or a partial alpha
 * must be stored as it is. Build the difference in the old canvas. */
static int
blend_delta(const uint32_t *frame, uint32_t *before, int w, int h, Rect r, int resized)
PROMISE(
	needs(CANVAS(frame, w, h) && PART_OF(r, w, h))
	needs(object(before, 4 * PRODUCT(h, w)))
	writes(whole(before))
)
{
	const uint32_t start = part_start(r, w, h);
	int reused = 0;
	/* Adding transparent black as a 257th color disables VP8L palette
	 * coding. The palette of a GIF which is not resized may be full. */
	if (!resized && palette_count((const uint8_t *) (frame + start), r.w, r.h, 4 * w, 255, 0) == 256)
		return 0;
	for (int y = 0; y < r.h; y++)
	LOOP(
		writes(y, reused, whole(before))
		keeps(y >= 0 && y <= r.h && reused >= 0 && reused <= y << 13)
		lessens(r.h - y)
	)
	{
		const uint32_t at = line_start(r.y + y, h, w) + r.x;
		const uint32_t *const src = frame + at;
		uint32_t *const dst = before + at;
		for (int x = 0; x < r.w; x++)
		LOOP(
			writes(x, reused, whole(before))
			keeps(x >= 0 && x <= r.w && reused >= entered(reused) && reused <= entered(reused) + x)
			lessens(r.w - x)
		)
		{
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

/* The canvas before the next frame has these pixels of the last one. */
static void
copy_rect(uint32_t *dst, const uint32_t *src, int w, int h, Rect r)
PROMISE(
	needs(CANVAS(src, w, h) && PART_OF(r, w, h))
	needs(object(dst, 4 * PRODUCT(h, w)))
	writes(whole(dst))
)
{
	for (int y = 0; y < r.h; y++)
	COUNTS(y, r.h, whole(dst))
	{
		const uint32_t at = line_start(r.y + y, h, w) + r.x;
		memcpy(dst + at, src + at, 4 * r.w);
	}
}

/* ---- Lossy frames which keep a part of the screen ---- */

/* The marks of 16 pixels from column x on. Those behind the last column of the
 * picture are unknown. */
INLINE unsigned
marks_from(const uint16_t *row, int x)
{
	return (row[x >> 4] | (x & 15 ? (uint32_t) row[(x >> 4) + 1] << 16 : 0)) >> (x & 15) & 0xffff;
}

/* The alpha of 16 pixels of a frame that covers the last one: 255 for those that are opaque and
 * not in one of the four hidden squares. Returns the bits of the opaque ones. */
INLINE unsigned
visible_alpha(uint8_t *out, const uint32_t *src, unsigned hidden)
{
	const vec least = wasm_i32x4_const_splat(-0x1000000);
	const vec o0 = wasm_u32x4_ge(wasm_v128_load(src), least), o1 = wasm_u32x4_ge(wasm_v128_load(src + 4), least);
	const vec o2 = wasm_u32x4_ge(wasm_v128_load(src + 8), least), o3 = wasm_u32x4_ge(wasm_v128_load(src + 12), least);
	const vec opaque = wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(o0, o1), wasm_i16x8_narrow_i32x4(o2, o3));
	const vec squares = wasm_v128_and(wasm_i32x4_splat(hidden), wasm_i32x4_const(1, 2, 4, 8));
	wasm_v128_store(out, wasm_v128_and(opaque, wasm_i32x4_eq(squares, wasm_i32x4_const_splat(0))));
	return wasm_i8x16_bitmask(opaque);
}

/* The alpha of a frame which covers the last one. Its transparent pixels keep what is there: all
 * of a hidden square, and those which are not opaque in others. Returns how many opaque pixels
 * are hidden, or -1 if the mask could change the picture. Proof: parts 2 */
STEP int
find_visible(const uint32_t *frame, int w, int h, Rect r, const uint16_t *marks, const Unseen *hidden, uint8_t *alpha)
PROMISE(
	needs(CANVAS(frame, w, h) && PART_OF(r, w, h) && object(hidden, sizeof(Unseen) * VP8_MACROBLOCKS(r.w, r.h)))
	needs(MARKED(marks, w, h))
	needs(PRODUCT(r.h, r.w) <= VP8L_AREA && object(alpha, PRODUCT(r.h, r.w)))
	writes(whole(alpha))
	gives(returned >= -1)
)
{
	const int columns = MARK_WORDS(r.w), rows = MARK_WORDS(r.h), words = MARK_WORDS(w);
	uint16_t clear[MARK_WORDS(MOST_SAMPLES)];
	int saved = 0;
	(void) part_start(r, w, h);
	(void) macroblocks(r.w, r.h);
	for (int y = 0; y < r.h; y++)
	LOOP(
		writes(y, saved, whole(alpha), whole(clear))
		keeps(y >= 0 && y <= r.h && saved >= 0 && saved <= y << 13)
		lessens(r.h - y)
	)
	{
		const uint32_t *const src = frame + line_start(r.y + y, h, w) + r.x;
		const uint16_t *const row = marks + line_start(r.y + y, h, words);
		const Unseen *const hide = hidden + line_start(y >> 4, rows, columns);
		uint8_t *const out = alpha + line_start(y, r.h, r.w);
		for (int x = 0; x < r.w; x += 16)
		LOOP(
			writes(x, saved, whole(alpha), whole(clear))
			keeps(x >= 0 && x % 16 == 0 && x < r.w + 16 && saved >= entered(saved) && saved <= entered(saved) + x)
			lessens(r.w + 16 - x)
		)
		{
			const int n = r.w - x < 16 ? r.w - x : 16;
			const unsigned squares = hide[x >> 4] >> (y & 12) & 15;
			uint32_t last[16] = { 0 };
			uint8_t four[16];
			if (n < 16)
				memcpy(last, src + x, 4 * (n & 15));
			const unsigned opaque = visible_alpha(n < 16 ? four : out + x, n < 16 ? last : src + x, squares);
			if (n < 16)
				memcpy(out + x, four, n & 15);
			const unsigned inside = (1u << n) - 1;
			if (marks_from(row, r.x + x) & inside & ~opaque)
				return -1;
			/* A transparent group gets the mean color of the pixels it
			 * touches. Hiding some of them could change that mean. */
			const unsigned pairs = ~(opaque | opaque >> 1) & inside & 0x5555;
			if (!(y & 1))
				clear[x >> 4] = pairs;
			if (((y & 1) || y + 1 == r.h) && (pairs & clear[x >> 4]))
				return -1;
			/* Four bits for each square */
			const unsigned wide = (squares & 1) | (squares & 2) << 3 | (squares & 4) << 6 | (squares & 8) << 9;
			saved += __builtin_popcount(opaque & 15 * wide);
		}
	}
	return saved;
}

/* The header of a frame, whose payload has an even size */
static void
put_frame(uint8_t *p, Queued q, size_t payload)
{
	p = put_head(p, "ANMF", ANMF_CHUNK_SIZE + payload);
	put24(p, q.rect.x / 2);
	put24(p + 3, q.rect.y / 2);
	put24(p + 6, q.rect.w - 1);
	put24(p + 9, q.rect.h - 1);
	put24(p + 12, q.duration);
	p[15] = q.blend ? 0 : 2;
}

/* A transparent pixel, which leaves the canvas as it is */
static const uint8_t hold[16] = {
	'V', 'P', '8', 'L', 8, 0, 0, 0, 0x2f, 0, 0, 0, ALPHA_FLAG, 0x88, 0x88, 0x08,
};

/* In promises: what each function needs that writes to the output, and what
 * changes then */
#define WRITER(m) (object(m, sizeof(Movie)) && (m)->frames >= 0 && (m)->frames <= MOST_FRAMES && object((m)->head, HEADER))
#define WRITES_FRAME(m) (m)->most, (m)->out, bytes((m)->payloads, sizeof((m)->payloads)), whole((m)->head), heap
#define QUEUED(q) VP8L_SIDES((q).rect.w, (q).rect.h)

/* Start a frame whose payload has this size, and note where that begins. */
static int
start_frame(Movie *m, Queued q, size_t size, Payload *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(p, sizeof(Payload)) && QUEUED(q))
	writes(m->most, m->out, *p, heap)
)
{
	uint8_t head[FRAME_HEAD];
	m->most += largest_frame(q.rect.w, q.rect.h);
	if (m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE) {
		/* Frames that waited for the encoder can be larger than largest_frame(). Those
		 * of a careful attempt can't. */
		if (HEADER + m->most + m->profile <= MOST_MOVIE)
			need_care();
		return 413;
	}
	put_frame(head, q, size);
	if (!output_write(&m->out, head, FRAME_HEAD))
		return 413;
	*p = (Payload) { .start = output_end(&m->out), .size = size };
	return 0;
}

/* The limits of numbers are never reached. */
static void
end_frame(Movie *m, int index, const Payload *p)
{
	if (p->alpha)
		m->head[20] |= ALPHA_FLAG;
	m->payloads[between(0, index, MOST_FRAMES - 1)] = *p;
}

/* Write a frame which shows the same as an earlier one, or nothing new. */
static int
repeat_frame(Movie *m, Queued q, int index)
PROMISE(
	needs(WRITER(m) && QUEUED(q))
	writes(WRITES_FRAME(m))
)
{
	static const Payload nothing = { .size = sizeof(hold), .alpha = 1 };
	const Payload same = q.same >= 0 ? m->payloads[between(0, q.same, MOST_FRAMES - 1)] : nothing;
	Payload p;
	const int status = start_frame(m, q, same.size, &p);
	if (status)
		return status;
	if (!(q.same >= 0 ? output_copy(&m->out, same.start, same.size) : output_write(&m->out, hold, sizeof(hold))))
		return 413;
	p.alpha = same.alpha;
	end_frame(m, index, &p);
	return 0;
}

/* Write a frame with a picture that the lossy encoder has coded. */
static int
write_lossy(Movie *m, Queued q, int index, int picture)
PROMISE(
	needs(WRITER(m) && QUEUED(q) && VP8(m->lossy.vp8))
	needs(BUFFER(&m->lossy.alpha))
	writes(WRITES_FRAME(m), whole(m->lossy.vp8))
)
{
	Payload p;
	const int status = start_frame(m, q, lossy_size(&m->lossy, picture), &p);
	if (status)
		return status;
	if (!lossy_write(&m->lossy, picture, &m->out))
		return 413;
	p.alpha = alpha_size(&m->lossy, picture) > 0;
	end_frame(m, index, &p);
	return 0;
}

/* The queue is empty again, but not the memory of the encoders. */
static void
clear_queue(Movie *m)
{
	m->lossy.count = m->lossy.alpha.size = 0;
	m->waiting = 0;
}

/* The limits of its sides are never reached. */
static Queued
queued(const Movie *m, int i)
{
	Queued q = m->queue[i];
	q.rect.w = between(1, q.rect.w, MOST_SAMPLES);
	q.rect.h = between(1, q.rect.h, MOST_SAMPLES);
	return q;
}

/* Code the queued pictures, then write their frames in order. */
static int
flush(Movie *m)
PROMISE(
	needs(WRITER(m) && m->waiting >= 0 && m->waiting <= VP8_QUEUE)
	needs(growing(m->lossy.vp8, m->lossy.open, vp8_bytes))
	needs(BUFFER(&m->lossy.alpha))
	writes(WRITES_FRAME(m), m->waiting, m->lossy.count, m->lossy.alpha.size; m->lossy.open: whole(m->lossy.vp8))
	gives(m->waiting == 0 && m->lossy.count == 0 && m->lossy.alpha.size == 0)
)
{
	const int count = m->waiting;
	int status = m->lossy.open && m->lossy.count && !vp8_flush(m->lossy.vp8) ? 413 : 0;
	for (int i = 0, picture = 0; i < count && !status; i++)
	LOOP(
		writes(i, picture, status, WRITES_FRAME(m); m->lossy.open: whole(m->lossy.vp8))
		keeps(i >= 0 && i <= count && picture >= 0 && picture <= i)
		lessens(count - i)
	)
	{
		const Queued q = queued(m, i);
		const int index = m->frames - count + i;
		if (q.same != PICTURE || !m->lossy.open)
			status = repeat_frame(m, q, index);
		else
			status = write_lossy(m, q, index, picture++);
	}
	clear_queue(m);
	return status;
}

/* ---- Pictures that are the same ---- */

/* What a frame shows: one area of BGRA pixels, or one for the brightness and
 * two for the colors. An area without rows is empty. */
typedef struct {
	const uint8_t *p;
	int stride, width, rows;     /* in bytes */
} Area;
typedef struct {
	Area areas[3];
} Shown;

/* The bytes of its areas without anything between the rows */
#define AREA_SIZE(a) PRODUCT((a).rows, (a).width)
#define AREA(a) ((a).rows >= 0 && (a).rows <= MOST_SAMPLES && (a).width >= 0 && (a).width <= 4 * MOST_SAMPLES && \
	(a).stride >= (a).width && (a).stride <= 1 << 15 && AREA_SIZE(a) <= 1 << 28 && \
	((a).rows == 0 || (PRODUCT((a).rows - 1, (a).stride) <= 1 << 28 && object((a).p, PRODUCT((a).rows - 1, (a).stride) + (a).width))))
#define SHOWN(s) needs(object(s, sizeof(Shown)) && AREA((s)->areas[0])) needs(AREA((s)->areas[1])) needs(AREA((s)->areas[2]))
#define SHOWN_BYTES(s) (AREA_SIZE((s)->areas[0]) + AREA_SIZE((s)->areas[1]) + AREA_SIZE((s)->areas[2]))

static uint32_t
area_size(const Area *a)
{
	return product(a->rows, a->width);
}

/* Whether these bytes are the same as in a copy of the area */
static int
same_area(const uint8_t *copy, const Area *a)
PROMISE(
	needs(object(a, sizeof(Area)) && AREA(*a))
	needs(object(copy, AREA_SIZE(*a)))
	writes()
)
{
	for (int y = 0; y < a->rows; y++)
	COUNTS(y, a->rows)
		if (memcmp(copy + line_start(y, a->rows, a->width), a->p + row_offset(y, a->rows, a->stride), a->width))
			return 0;
	return 1;
}

static void
copy_area(uint8_t *copy, const Area *a)
PROMISE(
	needs(object(a, sizeof(Area)) && AREA(*a))
	needs(object(copy, AREA_SIZE(*a)))
	writes(bytes(copy, AREA_SIZE(*a)))
)
{
	for (int y = 0; y < a->rows; y++)
	COUNTS(y, a->rows, bytes(copy, AREA_SIZE(*a)))
		memcpy(copy + line_start(y, a->rows, a->width), a->p + row_offset(y, a->rows, a->stride), a->width);
}

/* The bytes for a recent rectangle, which can be as large as the canvas */
#define SLOT_BYTES(w, h) (4 * PRODUCT(h, w) + 4 * VP8_MACROBLOCKS(w, h))
static int
slot_bytes(int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h))
	writes()
	gives((uint32_t) returned == SLOT_BYTES(w, h) && returned >= 1 && returned <= (1 << 28) + (1 << 20))
)
{
	(void) picture_size(w, h);
	return 4 * product(h, w) + 4 * macroblocks(w, h);
}

/* In promises: the copies of recent pictures */
#define SLOTS_OF(m) (VP8L_SIDES((m)->width, (m)->height) && (m)->slots >= 0 && (m)->slots <= SLOTS && \
	(m)->next >= 0 && ((m)->slots == 0 ? (m)->next == 0 : (m)->next < (m)->slots) && \
	((m)->slots == 0 || PRODUCT((m)->slots, SLOT_BYTES((m)->width, (m)->height)) <= SAVED))
#define COPIES(m) growing((m)->saved, (m)->slots, PRODUCT((m)->slots, SLOT_BYTES((m)->width, (m)->height)))
/* All of a picture fits into the place for it. */
#define FITS(s, r, m) (PRODUCT((m)->height, (m)->width) <= VP8L_AREA && PART_OF(r, (m)->width, (m)->height) && SHOWN_BYTES(s) <= 4 * PRODUCT((m)->height, (m)->width))

/* Where one of these copies begins. Proof: products */
static inline uint32_t
slot_start(int i, int slots, uint32_t slot)
PROMISE(
	needs(i >= 0 && i < slots && slots <= SLOTS && slot >= 1 && slot < 1 << 29)
	writes()
	gives(returned <= PRODUCT(slots, slot) - slot && slot <= PRODUCT(slots, slot))
	gives(i != slots - 1 || returned + slot == PRODUCT(slots, slot))
)
{
	return i * slot;
}

static uint8_t *
copy_at(const Movie *m, int i)
{
	return m->saved + slot_start(i, m->slots, slot_bytes(m->width, m->height));
}

/* In promises: a copy with a mask of so many bytes behind it, if there is one */
#define COPY_OF(copy, s, hidden, mask) needs(mask >= 0 && mask <= 1 << 20 && (mask ? object(hidden, mask) : missing(hidden))) \
	SHOWN(s) needs(object(copy, SHOWN_BYTES(s) + mask))

static int
same_copy(const uint8_t *copy, const Shown *s, const Unseen *hidden, int mask)
PROMISE(
	COPY_OF(copy, s, hidden, mask)
	writes()
)
{
	const uint32_t first = area_size(&s->areas[0]), second = area_size(&s->areas[1]), third = area_size(&s->areas[2]);
	return same_area(copy, &s->areas[0]) && same_area(copy + first, &s->areas[1]) && same_area(copy + first + second, &s->areas[2]) &&
		(!mask || !memcmp(copy + first + second + third, hidden, mask));
}

static void
write_copy(uint8_t *copy, const Shown *s, const Unseen *hidden, int mask)
PROMISE(
	COPY_OF(copy, s, hidden, mask)
	writes(bytes(copy, SHOWN_BYTES(s) + mask))
)
{
	const uint32_t first = area_size(&s->areas[0]), second = area_size(&s->areas[1]), third = area_size(&s->areas[2]);
	copy_area(copy, &s->areas[0]);
	copy_area(copy + first, &s->areas[1]);
	copy_area(copy + first + second, &s->areas[2]);
	if (mask)
		memcpy(copy + first + second + third, hidden, mask);
}

/* Match all samples, including hidden colors. Identical rectangles
 * can reuse a payload at different offsets or with different delays. */
static int
find_recent(const Movie *m, const Shown *s, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && SLOTS_OF(m))
	needs(COPIES(m))
	SHOWN(s)
	needs(FITS(s, r, m))
	needs(growing(m->hidden, m->hides, MASK_SIZE(m)))
	writes()
)
{
	const int mask = m->hides ? 4 * macroblocks(r.w, r.h) : 0;
	fewer_macroblocks(r.w, r.h, m->width, m->height);
	for (int i = 0; i < m->slots; ++i)
	COUNTS(i, m->slots)
	{
		if (m->recent[i].w == r.w && m->recent[i].h == r.h && same_copy(copy_at(m, i), s, m->hidden, mask))
			return m->recent[i].frame;
	}
	return PICTURE;
}

static void
save_recent(Movie *m, const Shown *s, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && SLOTS_OF(m))
	needs(COPIES(m))
	SHOWN(s)
	needs(FITS(s, r, m))
	needs(growing(m->hidden, m->hides, MASK_SIZE(m)))
	writes(m->next, bytes(m->recent, sizeof(m->recent)); m->slots != 0: whole(m->saved))
	gives(SLOTS_OF(m))
)
{
	if (!m->slots)
		return;
	fewer_macroblocks(r.w, r.h, m->width, m->height);
	write_copy(copy_at(m, m->next), s, m->hidden, m->hides ? 4 * macroblocks(r.w, r.h) : 0);
	m->recent[m->next] = (Recent) { r.w, r.h, m->frames };
	m->next = m->next + 1 < m->slots ? m->next + 1 : 0;
}


/* ---- Frames for the encoders ---- */

/* A frame in the simple way, for which there is always enough memory */
static int
add_plain(Movie *m, Queued q, const uint8_t *pixels, int stride)
PROMISE(
	needs(WRITER(m))
	needs(PIXELS(pixels, stride, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m))
)
{
	const int w = q.rect.w, h = q.rect.h;
	Plain plain;
	picture_facts(stride, w, h);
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
too_large(Queued q, size_t size)
{
	return FRAME_HEAD + size > (size_t) largest_frame(q.rect.w, q.rect.h);
}

/* The encoder for lossless frames, and the place for its results */
#define LOSSLESS_NEEDS(m, v) VP8L_NEEDS(v) needs(BUFFER(&(m)->coded))
#define LOSSLESS_GIVES(m, v) VP8L_GIVES(v) gives(renewed((m)->coded.data, (m)->coded.room, (m)->coded.room) && \
	(m)->coded.size <= (m)->coded.room && (m)->coded.room <= MOST_BUFFER)

static int
add_lossless(Movie *m, Vp8l *v, Queued q, const uint8_t *pixels, int stride)
PROMISE(
	needs(WRITER(m))
	LOSSLESS_NEEDS(m, v)
	needs(PIXELS(pixels, stride, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m), VP8L_ALL(v); IF_ANY(m->coded.data); m->coded)
	frees(v->tokens, v->scratch, v->above, v->left, m->coded.data)
	LOSSLESS_GIVES(m, v)
)
{
	const int w = q.rect.w, h = q.rect.h;
	if (q.same != PICTURE)
		return repeat_frame(m, q, m->frames);
	m->coded.size = 0;
	picture_facts(stride, w, h);
	if (add_chunk(v, pixels, stride, w, h, 0, &m->coded) || too_large(q, m->coded.size)) {
		free(m->coded.data);
		m->coded = (Buffer) { 0 };
		return add_plain(m, q, pixels, stride);
	}
	Payload p;
	const int status = start_frame(m, q, m->coded.size, &p);
	if (status)
		return status;
	if (!output_write(&m->out, m->coded.data, m->coded.size))
		return 413;
	p.alpha = m->coded.size > 12 && m->coded.data[12] & ALPHA_FLAG;
	end_frame(m, m->frames, &p);
	return 0;
}

/* The pixels of all macroblocks which are not hidden */
static size_t
visible_area(const Unseen *hidden, int w, int h)
PROMISE(needs(VP8L_SIDES(w, h) && object(hidden, sizeof(Unseen) * VP8_MACROBLOCKS(w, h))) writes())
{
	const int all = macroblocks(w, h);
	int visible = 0;
	for (int i = 0; i < all; i++)
	LOOP(writes(i, visible) keeps(i >= 0 && i <= all && visible >= 0 && visible <= i) lessens(all - i))
		visible += (hidden[i] & UNSEEN_ALL) != UNSEEN_ALL;
	return 256 * visible;
}

/* The memory for a large picture is only bounded at the start of the queue.
 * Smaller ones together stay below a similar limit. */
enum { SYMBOLS = 1 << 19 };

/* In promises: the encoders of lossy frames are there, and the queue */
#define LOSSY_OPEN(m) \
	needs(WRITER(m) && (m)->waiting >= 0 && (m)->waiting <= VP8_QUEUE && (m)->lossy.open && LOSSY_COUNT(&(m)->lossy)) \
	needs(VP8((m)->lossy.vp8)) VP8L_NEEDS((m)->lossy.vp8l) \
	needs(growing((m)->lossy.plane, (m)->lossy.room, (m)->lossy.room)) needs(BUFFER(&(m)->lossy.alpha))
#define LOSSY_STAYS(m) VP8L_GIVES((m)->lossy.vp8l) \
	gives(LOSSY_COUNT(&(m)->lossy) && (m)->waiting >= 0 && (m)->waiting <= VP8_QUEUE) \
	gives(renewed((m)->lossy.plane, (m)->lossy.room, (m)->lossy.room)) gives(BUFFER_THEN(&(m)->lossy.alpha))
#define WRITES_LOSSY(m) (m)->lossy.opaque, pointer((m)->lossy.plane), (m)->lossy.room, (m)->lossy.alpha, (m)->lossy.count, \
	bytes((m)->lossy.ends, sizeof((m)->lossy.ends)), whole((m)->lossy.vp8), VP8L_ALL((m)->lossy.vp8l); \
	IF_ANY((m)->lossy.plane); IF_ANY((m)->lossy.alpha.data)
#define FREES_LOSSY(m) (m)->lossy.vp8l->tokens, (m)->lossy.vp8l->scratch, (m)->lossy.vp8l->above, (m)->lossy.vp8l->left, \
	(m)->lossy.plane, (m)->lossy.alpha.data

/* Make room in the queue for a picture with so many pixels, or none. */
static int
queue_room(Movie *m, size_t area, int alone)
PROMISE(
	needs(WRITER(m) && m->waiting >= 0 && m->waiting <= VP8_QUEUE && m->lossy.open && LOSSY_COUNT(&m->lossy))
	needs(VP8(m->lossy.vp8))
	needs(BUFFER(&m->lossy.alpha))
	writes(WRITES_FRAME(m), m->waiting, m->lossy.count, m->lossy.alpha.size, whole(m->lossy.vp8))
	gives(m->waiting >= 0 && m->waiting < VP8_QUEUE && m->lossy.count >= 0 && m->lossy.count < VP8_QUEUE && m->lossy.alpha.size <= m->lossy.alpha.room)
)
{
	/* A picture is never without its frame. */
	const int full = m->waiting == VP8_QUEUE || m->lossy.count == VP8_QUEUE;
	return alone || full || (m->lossy.count && vp8_symbols(m->lossy.vp8) + area > SYMBOLS) ? flush(m) : 0;
}

/* Queue the frame, or write it if it's alone. */
static int
finish_frame(Movie *m, Queued q, int alone)
PROMISE(
	needs(WRITER(m) && QUEUED(q) && m->waiting >= 0 && m->waiting < VP8_QUEUE && m->lossy.open && LOSSY_COUNT(&m->lossy))
	needs(VP8(m->lossy.vp8))
	needs(BUFFER(&m->lossy.alpha))
	writes(WRITES_FRAME(m), m->waiting, m->lossy.count, m->lossy.alpha.size, bytes(m->queue, sizeof(m->queue)), whole(m->lossy.vp8))
	gives(m->waiting >= 0 && m->waiting <= VP8_QUEUE && m->lossy.count >= 0 && m->lossy.count <= VP8_QUEUE && m->lossy.alpha.size <= m->lossy.alpha.room)
)
{
	if (!alone) {
		m->queue[m->waiting++] = q;
		return 0;
	}
	const int status = q.same == PICTURE ? write_lossy(m, q, m->frames, 0) : repeat_frame(m, q, m->frames);
	clear_queue(m);
	return status;
}

/* A frame of pixels. It keeps what is in the hidden squares, if there are any. With `visible`, that
 * is the alpha of the frame. Proof: parts 2 */
static int
add_pixels(Movie *m, Queued q, const uint8_t *pixels, int stride, const Unseen *hidden, uint8_t *visible)
PROMISE(
	LOSSY_OPEN(m)
	needs(QUEUED(q) && (q.same != PICTURE || PIXELS(pixels, stride, q.rect.w, q.rect.h)))
	needs(q.same != PICTURE || HIDDEN(hidden, q.rect.w, q.rect.h))
	needs(q.same != PICTURE || missing(visible) || object(visible, PRODUCT(q.rect.h, q.rect.w)))
	writes(WRITES_FRAME(m), m->waiting, bytes(m->queue, sizeof(m->queue)), WRITES_LOSSY(m); q.same == PICTURE && visible != NULL: whole(visible))
	frees(FREES_LOSSY(m))
	LOSSY_STAYS(m)
)
{
	const int w = q.rect.w, h = q.rect.h, picture = q.same == PICTURE;
	const size_t area = !picture ? 0 : hidden ? visible_area(hidden, w, h) : product(h, w);
	const int alone = area > SYMBOLS || m->careful;
	int status = queue_room(m, area, alone);
	if (status)
		return status;
	if (picture) {
		Lossy *const l = &m->lossy;
		if (visible) {
			picture_facts(stride, w, h);
			status = vp8_add(l->vp8, pixels, stride, w, h, visible, 1) ? 0 : 413;
		}
		else
			status = lossy_add(l, pixels, stride, w, h, hidden, 1);
		if (!status)
			status = lossy_alpha(l, visible ? NULL : hidden, visible, w, h, 0);
		/* This one can need too much memory. Its pixels are still there. */
		if (alone && (status || !vp8_flush(m->lossy.vp8) || too_large(q, lossy_size(&m->lossy, 0))))
			return TOO_LARGE;
	}
	return status ? status : finish_frame(m, q, alone);
}

/* The size in the form of the encoder */
static inline void
planes_facts(int stride, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && stride >= w && stride <= 1 << 13)
	writes()
	gives((size_t) stride * (h - 1) == PRODUCT(h - 1, stride) && PRODUCT(h - 1, stride) <= 1 << 26)
	gives((size_t) stride / 2 * ((h - 1) >> 1) == PRODUCT(PLANE_ROWS(h), stride / 2) && PRODUCT(PLANE_ROWS(h), stride / 2) <= 1 << 25)
)
{
	(void) w;
	rows_as_product(stride, h);
	(void) product(h - 1, stride);
	rows_as_product(stride / 2, PLANE_ROWS(h) + 1);
	(void) product(PLANE_ROWS(h), stride / 2);
}

/* A frame of planes. It keeps what is in the hidden squares, if there are any. */
static int
add_video(Movie *m, Queued q, const Vp8Planes *p, const Unseen *hidden)
PROMISE(
	LOSSY_OPEN(m)
	needs(QUEUED(q) && (q.same != PICTURE || CANVAS_PLANES(p, q.rect.w, q.rect.h)))
	needs(q.same != PICTURE || HIDDEN(hidden, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m), m->waiting, bytes(m->queue, sizeof(m->queue)), WRITES_LOSSY(m))
	frees(FREES_LOSSY(m))
	LOSSY_STAYS(m)
)
{
	const int w = q.rect.w, h = q.rect.h, picture = q.same == PICTURE;
	const size_t area = !picture ? 0 : hidden ? visible_area(hidden, w, h) : product(h, w);
	const int alone = area > SYMBOLS;
	int status = queue_room(m, area, alone);
	if (status)
		return status;
	if (picture) {
		planes_facts(p->stride, w, h);
		m->lossy.opaque = 1;
		status = vp8_add_visible_planes(m->lossy.vp8, p, w, h, hidden) ? lossy_alpha(&m->lossy, hidden, NULL, w, h, 0) : 413;
		if (alone && (status || !vp8_flush(m->lossy.vp8) || too_large(q, lossy_size(&m->lossy, 0))))
			return TOO_LARGE;
	}
	return status ? status : finish_frame(m, q, alone);
}

/* ---- Movies ---- */

/* In promises: what is true between two calls. All buffers belong to the
 * movie. say is needs or gives. */
#define MOVIE_SIZES(m) (VP8L_SIDES((m)->width, (m)->height) && (m)->frames >= 0 && (m)->frames <= MOST_FRAMES && \
	(m)->waiting >= 0 && (m)->waiting <= VP8_QUEUE && SLOTS_OF(m) && ONE_OR_NONE((m)->begun) && ONE_OR_NONE((m)->remembers) && \
	ONE_OR_NONE((m)->codes) && ONE_OR_NONE((m)->hides) && ONE_OR_NONE((m)->shows) && ONE_OR_NONE((m)->leaves) && ONE_OR_NONE((m)->has_png) && \
	(!(m)->begun || !(m)->config.lossless || (m)->codes) && (m)->step >= 0 && (m)->step <= 1000)
#define ONE_OR_NONE(flag) ((flag) == 0 || (flag) == 1)
#define VISIBLE_SIZE(m) PRODUCT((m)->height, (m)->width)
#define MOVIE_STATE(say, m) say(growing((m)->head, (m)->begun, HEADER)) \
	say(growing((m)->before, (m)->remembers, 4 * PRODUCT((m)->height, (m)->width))) \
	say(growing((m)->vp8l, (m)->codes, sizeof(Vp8l))) VP8L_STATE(say, (m)->codes, (m)->vp8l) \
	say(BUFFER(&(m)->coded)) LOSSY_STATE(say, &(m)->lossy) \
	say(growing((m)->hidden, (m)->hides, MASK_SIZE(m))) \
	say(growing((m)->visible, (m)->shows, VISIBLE_SIZE(m))) \
	say(growing((m)->screen, (m)->leaves, 4 * PRODUCT((m)->height, (m)->width))) \
	say(growing((m)->seen, (m)->leaves, 2 * PRODUCT((m)->height, MARK_WORDS((m)->width)) + 2)) \
	say(growing((m)->saved, (m)->slots, PRODUCT((m)->slots, SLOT_BYTES((m)->width, (m)->height)))) \
	say(growing((m)->png, (m)->has_png, png_movie_bytes))

/* Nobody else can see what is in a movie, so callers have no promise about it.
 * Each function that they call has two parts. First, this one tells the proof
 * what the last call has left behind. In the end, check_movie() proves the
 * same again, if the call changed anything.
 * Proof: trusted */
static inline void
open_movie(Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)))
	writes(pointer(m->head), pointer(m->before), pointer(m->vp8l), pointer(m->coded.data), pointer(m->lossy.vp8), pointer(m->lossy.vp8l),
		pointer(m->lossy.plane), pointer(m->lossy.alpha.data), pointer(m->hidden), pointer(m->visible), pointer(m->screen), pointer(m->seen), pointer(m->saved), pointer(m->png))
	gives(MOVIE_SIZES(m))
	MOVIE_STATE(gives, m)
)
{
	(void) m;
}

static inline void
check_movie(const Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)))
	needs(MOVIE_SIZES(m))
	MOVIE_STATE(needs, m)
	writes()
)
{
	(void) m;
}

/* How many slots of this size are small enough. Proof: products */
static int
slots_of(uint32_t slot)
PROMISE(
	needs(slot >= 1 && slot < 1 << 29)
	writes()
	gives(returned >= 0 && returned <= SLOTS && (returned == 0 || PRODUCT(returned, slot) <= SAVED))
)
{
	const int n = SAVED / slot;
	return n < SLOTS ? n : SLOTS;
}

Movie *
movie_new(const Image *img, const Settings *config, uint32_t background)
{
	Movie *const m = calloc(1, sizeof(*m));
	if (!m)
		return NULL;
	m->width = img->width;
	m->height = img->height;
	m->careful = img->careful;
	m->config = *config;
	m->background = background;
	m->is_png = img->target == PNG_OUT;
	/* The cache is optional. */
	const uint32_t slot = slot_bytes(m->width, m->height);
	const int slots = m->is_png ? 0 : slots_of(slot);
	if (slots)
		m->saved = malloc(slot_start(slots - 1, slots, slot) + slot);
	m->slots = m->saved ? slots : 0;
	check_movie(m);
	return m;
}

void
movie_free(Movie *m)
{
	if (!m)
		return;
	open_movie(m);
	png_movie_free(m->png);
	if (m->lossy.open)
		lossy_close(&m->lossy);
	if (m->codes)
		vp8l_free(m->vp8l);
	free(m->coded.data);
	free(m->before);
	output_clear(&m->out);
	free(m->saved);
	free(m->hidden);
	free(m->visible);
	free(m->screen);
	free(m->seen);
	free(m);
}

/* With one place for the whole output, all memory that a frame needs for
 * a while is free again after it, in one piece. Next to a very large
 * canvas, there is only room for shorter files. */
static void
place_output(Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)))
	writes(m->out, heap)
)
{
	size_t most = m->careful ? MOST_MOVIE : HEADER, room;
	while (!output_space(&m->out, most, &room) && most > HEADER)
	LOOP(writes(most, room, m->out, heap) keeps(most <= MOST_MOVIE) lessens(most))
		most /= 2;
}

/* Start with an empty screen. Without the memory for it, frames only get larger. */
static void
remember_screen(Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(m->width, m->height) && m->leaves == 0)
	writes(m->leaves, m->step, pointer(m->screen), pointer(m->seen), heap)
	gives(ONE_OR_NONE(m->leaves) && m->step >= 0 && m->step <= 1000)
	gives(growing(m->screen, m->leaves, 4 * PRODUCT(m->height, m->width)))
	gives(growing(m->seen, m->leaves, 2 * PRODUCT(m->height, MARK_WORDS(m->width)) + 2))
)
{
	const int w = m->width, h = m->height;
	m->step = vp8_step(m->config.quality);
	m->screen = calloc(product(h, w), 4);
	m->seen = calloc(product(h, MARK_WORDS(w)) + 1, sizeof(*m->seen));
	m->leaves = m->screen && m->seen;
	if (m->leaves)
		return;
	free(m->screen);
	free(m->seen);
	m->screen = NULL;
	m->seen = NULL;
}

/* What the first frame decides. Returns an HTTP status, or 0. */
static int
begin(Movie *m, const Image *img)
{
	const int w = m->width, h = m->height;
	const uint32_t size = picture_size(w, h);
	prepare_encoding(img, &m->config);
	if (m->config.lossless) {
		if (!m->brief) {
			m->before = calloc(size, 1);
			m->remembers = m->before != NULL;
		}
		m->vp8l = vp8l_new(!img->lossless);
		m->codes = m->vp8l != NULL;
		if (!m->codes || (!m->brief && !m->remembers))
			return 413;
	}
	else if (!m->careful) {
		m->hidden = calloc(sizeof(Unseen) * macroblocks(w, h), 1);
		m->hides = m->hidden != NULL;
	}
	place_output(m);
	uint8_t *const head = output_add(&m->out, HEADER);
	if (!head)
		return 413;
	put_file(head, HEADER);
	put_extended(head + 12, ANIMATION_FLAG, w, h);
	put32(put_head(head + 12 + 8 + VP8X_CHUNK_SIZE, "ANIM", ANIM_CHUNK_SIZE), m->background);
	put16(head + HEADER - 2, 0);
	m->head = head;
	if (img->frame && !m->config.lossless && !m->careful && !m->leaves)
		remember_screen(m);
	m->begun = 1;
	return 0;
}

int
movie_remember(Movie *m, const Image *img)
{
	m->brief = m->careful;
	if (!m->brief || !m->frames || !m->config.lossless)
		return 1;
	open_movie(m);
	if (img->width == m->width && img->height == m->height) {
		const uint32_t size = picture_size(m->width, m->height);
		exchanged(m->width, m->height);
		if (!m->remembers)
			m->before = malloc(size);
		m->remembers = m->before != NULL;
		if (m->remembers)
			memcpy(m->before, img->frame, size);
	}
	check_movie(m);
	return m->remembers;
}

/* In promises: the movie has the size of this picture, and it has begun. */
#define STARTED(m, img) ((m)->begun && (!(m)->config.lossless || (m)->codes) && (m)->width == (img)->width && (m)->height == (img)->height && (m)->frames < MOST_FRAMES)

/* Prepare for one more frame. */
static int
prepare_frame(Movie *m, const Image *img, unsigned left)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && (img->frame == NULL || FRAME(img)))
	writes(whole(m), heap)
	gives(returned || STARTED(m, img))
)
{
	open_movie(m);
	/* Every frame which is not written yet adds at least a header and the
	 * smallest payload. A repeated payload is copied in full. */
	const int written = !m->begun ? HEADER : m->out.size < MOST_MOVIE ? (int) m->out.size : MOST_MOVIE;
	const int more = left < MOST_FRAMES ? left : MOST_FRAMES;
	int status = 0;
	if (left && img->budget && least_file(written, m->waiting + more) >= (int) img->budget)
		status = 204;
	else if (m->is_png || img->width != m->width || img->height != m->height)
		status = 500;
	else if (m->frames == MOST_FRAMES)
		status = 413;
	else if (!m->begun)
		status = begin(m, img);
	m->profile = img->profile.size ? chunk_size(img->profile.size) : 0;
	check_movie(m);
	return status;
}

/* Fewer lines with fewer entries need less room. */
static inline void
smaller(int lines, int size, int all_lines, int all_size)
PROMISE(
	needs(lines >= 0 && lines <= all_lines && all_lines <= MOST_SAMPLES && size >= 0 && size <= all_size && all_size <= MOST_SAMPLES)
	writes()
	gives(PRODUCT(lines, size) <= PRODUCT(all_lines, all_size) && PRODUCT(all_lines, all_size) <= 1 << 26)
)
{
	inside(0, lines, all_lines, size);
	exchanged(all_lines, size);
	inside(0, size, all_size, all_lines);
	exchanged(all_size, all_lines);
	(void) product(all_lines, all_size);
}

/* A smaller picture needs no more bytes. */
static inline void
smaller_part(Rect r, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && PART_OF(r, w, h))
	writes()
	gives(PRODUCT(h, w) <= VP8L_AREA)
	gives(PRODUCT(r.h, 4 * r.w) <= 4 * PRODUCT(h, w) && PRODUCT(r.h, r.w) <= PRODUCT(h, w))
	gives(PRODUCT((r.h + 1) / 2, (r.w + 1) / 2) <= PRODUCT(r.h, r.w))
)
{
	smaller(r.h, r.w, h, w);
	smaller((r.h + 1) / 2, (r.w + 1) / 2, r.h, r.w);
	words_as_bytes(r.h, r.w);
}

/* WebP offsets are even. A frame with losses needs whole pairs at its
 * other edges too. A group of 2 x 2 pixels lends its color to one more
 * pixel on each side, so include the adjacent pairs when needed. */
#define EVEN_PART(r, width_, height_) (PART_OF(r, width_, height_) && (r).x % 2 == 0 && (r).y % 2 == 0)
static Rect
whole_pairs(Rect r, int w, int h, int reach)
PROMISE(
	needs(VP8L_SIDES(w, h) && PART_OF(r, w, h) && reach >= 0 && reach <= 4)
	writes()
	gives(EVEN_PART(returned, w, h))
)
{
	const int x = larger(0, r.x - reach) & ~1, y = larger(0, r.y - reach) & ~1;
	const int right = (r.x + r.w + reach + 1) & ~1, bottom = (r.y + r.h + reach + 1) & ~1;
	return (Rect) { x, y, between(1, right - x, w - x), between(1, bottom - y, h - y) };
}

/* Compare pixels as they are. For planes use the same rounding as
 * for the colors of neighboring groups in the GIF reader. */
static inline int
edge_change(const uint8_t *a, int distance, int n, int pixels)
PROMISE(needs(n >= 1 && n <= 1 << 15 && distance >= n && distance <= 1 << 16 && object(a, distance + n)) writes())
{
	const uint8_t *const b = a + distance;
	if (pixels)
		return memcmp(a, b, n);
	for (int i = 0; i < n; i++)
	COUNTS(i, n)
		if (((a[i] + 8) ^ (b[i] + 8)) >= 16)
			return 1;
	return 0;
}

/* At a cut, the decoder repeats the last color instead of taking the one
 * across the cut. Is there a difference, even at a corner? Columns here
 * are bytes: one per color in a plane, eight per pair of BGRA pixels. */
static int
cuts_color(const uint8_t *p, int stride, int w, int h, Rect r, int pixels)
PROMISE(
	needs(w >= 1 && w <= stride && stride <= 1 << 15 && h >= 1 && h <= MOST_SAMPLES && PART_OF(r, w, h))
	needs(PRODUCT(h - 1, stride) <= 1 << 28 && object(p, PRODUCT(h - 1, stride) + w))
	writes()
)
{
	const int dx = pixels ? 8 : 1, dy = pixels ? 2 : 1, right = r.x + r.w, bottom = r.y + r.h;
	if (!r.x && !r.y && right == w && bottom == h)
		return 0;
	/* There can be half a pair at the end of a side. */
	if (r.w < dx || r.h < dy || (r.x && r.x < dx) || (r.y && r.y < dy) ||
		(right < w && w - right < dx) || (bottom < h && h - bottom < dy))
		return 1;
	for (int i = 0; i < dy; i++)
	COUNTS(i, dy)
	{
		if (r.y && edge_change(p + lines_start(r.y - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, pixels))
			return 1;
		if (bottom < h && edge_change(p + lines_start(bottom - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, pixels))
			return 1;
	}
	if (r.x || right < w) {
		const int end = bottom < h ? bottom + dy : h;
		for (int y = r.y ? r.y - dy : 0; y < end; y++)
		COUNTS(y, end)
		{
			const uint8_t *const row = p + row_offset(y, h, stride);
			if ((r.x && edge_change(row + r.x - dx, dx, dx, pixels)) || (right < w && edge_change(row + right - dx, dx, dx, pixels)))
				return 1;
		}
	}
	return 0;
}

/* An empty group along a cut can borrow a different color from its
 * neighbors on either side, even when the pixels agree across the cut.
 * A row or column of empty groups alone lends no color across it. */
static int
mixed_edge(const uint8_t *p, int w, int h, Rect r)
PROMISE(
	needs(CANVAS(p, w, h) && PART_OF(r, w, h))
	writes()
)
{
	unsigned kinds = 0;
	for (int y = 0; y < r.h; y += 2)
	COUNTS(y, r.h + 1, kinds)
	{
		const uint8_t *const a = p + 4 * (line_start(r.y + y, h, w) + r.x);
		const uint8_t *const b = y + 1 < r.h ? p + 4 * (line_start(r.y + y + 1, h, w) + r.x) : a;
		for (int x = 0; x < r.w; x += 2)
		COUNTS(x, r.w + 1, kinds)
		{
			unsigned alpha = a[4 * x + 3] | b[4 * x + 3];
			if (x + 1 < r.w)
				alpha |= a[4 * x + 7] | b[4 * x + 7];
			kinds |= alpha ? 1 : 2;
			if (kinds == 3)
				return 1;
		}
	}
	return 0;
}

static int
cuts_pixels(const uint8_t *p, int w, int h, Rect r, int reach)
PROMISE(
	needs(CANVAS(p, w, h) && PART_OF(r, w, h))
	writes()
)
{
	if (r.w == w && r.h == h)
		return 0;
	(void) part_start((Rect) { 0, 0, w, h }, w, h);
	const Rect bytes = { 4 * r.x, r.y, 4 * r.w, r.h };
	if (r.w < 2 || r.h < 2 || cuts_color(p, 4 * w, 4 * w, h, bytes, 1))
		return 1;
	const int right = r.x + r.w, bottom = r.y + r.h;
	return reach == 4 && (
		(r.x && mixed_edge(p, w, h, (Rect) { r.x, r.y, 2, r.h })) ||
		(right < w && mixed_edge(p, w, h, (Rect) { right - 2, r.y, 2, r.h })) ||
		(r.y && mixed_edge(p, w, h, (Rect) { r.x, r.y, r.w, 2 })) ||
		(bottom < h && mixed_edge(p, w, h, (Rect) { r.x, bottom - 2, r.w, 2 })));
}

/* Give the decoder the real neighbors, but leave the outermost pixels
 * on the screen. The mask paints whole 4 x 4 squares, starting at x,y. */
static Rect
with_border(Rect r, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && EVEN_PART(r, w, h))
	writes()
	gives(EVEN_PART(returned, w, h))
)
{
	const int x = larger(0, r.x - 4), y = larger(0, r.y - 4);
	const int width = ((r.x + r.w - x + 3) & ~3) + 2, height = ((r.y + r.h - y + 3) & ~3) + 2;
	return (Rect) { x, y, between(1, width, w - x), between(1, height, h - y) };
}

/* Find what a lossy frame can and should keep of the screen. m->hidden then
 * has the squares which didn't change. If some pixels are transparent,
 * m->visible has the alpha of the frame. */
enum { KEEPS_NOTHING, KEEPS_HIDDEN, KEEPS_VISIBLE };
static int
keep_unchanged(Movie *m, const Image *img, Rect r, Rect changed, const uint16_t *marks, int reach, int border)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(m->width, m->height) && ONE_OR_NONE(m->shows) && object(m->hidden, MASK_SIZE(m)))
	needs(growing(m->visible, m->shows, VISIBLE_SIZE(m)))
	needs(object(img, sizeof(Image)) && CANVAS(img->frame, m->width, m->height) && PART_OF(r, m->width, m->height))
	needs(CHANGE_MAP(marks, m->width, m->height, changed, reach))
	writes(whole(m->hidden), pointer(m->visible), m->shows, heap; IF_ANY(m->visible))
	gives(ONE_OR_NONE(m->shows) && returned >= KEEPS_NOTHING && returned <= KEEPS_VISIBLE && (returned != KEEPS_VISIBLE || m->shows))
	gives(renewed(m->visible, m->shows, VISIBLE_SIZE(m)))
)
{
	const int w = m->width, h = m->height, all = macroblocks(r.w, r.h);
	const uint8_t *const frame = img->frame;
	fewer_macroblocks(r.w, r.h, w, h);
	smaller_part(r, w, h);
	if (unseen_marks(marks, w, h, r, changed, reach, m->hidden) >= LEAST_HIDDEN / 16 || border) {
		if (is_opaque(frame + 4 * part_start(r, w, h), 4 * w, r.w, r.h))
			return KEEPS_HIDDEN;
		/* A smaller GIF may have partial alpha. A neighbor lending it a
		 * different color needs a replacement, not a second coat of it. */
		if (marks && !img->resized && !border) {
			if (!m->shows) {
				m->visible = malloc(product(h, w));
				m->shows = m->visible != NULL;
			}
			if (m->shows && find_visible((const uint32_t *) frame, w, h, r, marks, m->hidden, m->visible) >= LEAST_HIDDEN)
				return KEEPS_VISIBLE;
		}
	}
	memset(m->hidden, 0, sizeof(Unseen) * all);
	return KEEPS_NOTHING;
}

/* The encoders of lossy frames. Returns an HTTP status, or 0. */
static int
open_encoders(Movie *m)
{
	return m->lossy.open ? 0 : lossy_open(&m->lossy, m->config.quality);
}

static void
close_encoders(Movie *m)
{
	if (m->lossy.open)
		lossy_close(&m->lossy);
}

/* Repeat what an earlier frame shows. */
static int
find_repeated(Movie *m, const Shown *s, Rect r)
{
	const int same = find_recent(m, s, r);
	if (same == PICTURE)
		save_recent(m, s, r);
	return same;
}

/* A frame on its way to the encoder, and which pixels it takes: those of the canvas, with
 * their own alpha or with m->visible, or m->before with the difference */
enum { ALL_PIXELS, DIFFERENCE, VISIBLE_ONLY };
typedef struct {
	Queued q;
	int from;
	int hides;                   /* the squares in m->hidden */
	int exact;                   /* a frame without losses in a lossy file */
} Picked;

static Picked
unchanged(unsigned duration)
{
	return (Picked) { .q = { .rect = { 0, 0, 1, 1 }, .duration = duration, .blend = 1, .same = HOLD } };
}

/* In promises: a frame whose pixels are there */
#define PICKED(m, p) ((p)->from >= ALL_PIXELS && (p)->from <= VISIBLE_ONLY && ((p)->from != DIFFERENCE || (m)->remembers) && \
	((p)->from != VISIBLE_ONLY || (m)->shows) && (!(p)->hides || (m)->hides) && PART_OF((p)->q.rect, (m)->width, (m)->height))

/* The first pixel of a frame, and the distance of its rows */
static const uint8_t *
picked_pixels(const Movie *m, const Image *img, const Picked *p, int *stride)
{
	const uint32_t start = part_start(p->q.rect, m->width, m->height);
	*stride = 4 * m->width;
	exchanged(m->width, m->height);
	smaller_part(p->q.rect, m->width, m->height);
	return p->from == DIFFERENCE ? (const uint8_t *) (m->before + start) : img->frame + 4 * start;
}

/* WebP stores offsets in units of two pixels. */
static Rect
even_corner(Rect r)
{
	return (Rect) { r.x & ~1, r.y & ~1, r.w + (r.x & 1), r.h + (r.y & 1) };
}

/* Choose what the frame for a rectangle stores. */
static void
pick_pixels(Movie *m, const Image *img, const uint16_t *marks, Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && PART_OF(p->q.rect, img->width, img->height))
	needs(marks == NULL || CANVAS_MARKS(marks, img->width, img->height))
	writes(whole(m), p->q.rect, p->q.blend, p->q.same, p->from, p->hides, p->exact, heap)
	gives(STARTED(m, img) && PICKED(m, p))
)
{
	const int w = img->width, h = img->height, first = !m->frames;
	const Rect changed = p->q.rect;
	Rect r = changed;
	open_movie(m);
	exchanged(w, h);
	p->from = ALL_PIXELS;
	p->hides = 0;
	p->exact = 0;
	if (m->config.lossless)
		r = even_corner(r);
	else {
		int reach = 2;
		r = whole_pairs(changed, w, h, reach);
		/* Groups without any visible pixel get their color from the
		 * next groups, so a change can reach one pair farther. */
		if ((r.w < w || r.h < h || marks) && !is_opaque(img->frame + 4 * part_start(r, w, h), 4 * w, r.w, r.h)) {
			reach = 4;
			r = whole_pairs(changed, w, h, reach);
		}
		const int border = !first && cuts_pixels(img->frame, w, h, r, reach);
		if (border)
			r = with_border(r, w, h);
		if (!first && m->hides && (marks || border)) {
			const int kept = keep_unchanged(m, img, r, changed, marks, reach, border);
			p->hides = kept != KEEPS_NOTHING;
			p->from = kept == KEEPS_VISIBLE ? VISIBLE_ONLY : ALL_PIXELS;
		}
		if (border && !p->hides) {
			/* The colors at the edges of a lossy rectangle would mix with others. Frames without losses
			 * don't have this problem, but need more bytes for each pixel: for photos, a tenth of the
			 * picture is as large as all of it with losses, and for screens a quarter. With 3/16, a whole
			 * picture takes at most four times as much work as it counts for the limits, see
			 * frame-sum.h. */
			smaller_part(changed, w, h);
			p->exact = product(changed.h, changed.w) < product(h, w) / 16 * 3;
			r = p->exact ? even_corner(changed) : (Rect) { 0, 0, w, h };
		}
	}
	p->q.rect = r;
	/* The canvas is transparent around the first frame. Some programs only
	 * see that if the file says so. */
	if (first && (r.w < w || r.h < h))
		m->head[20] |= ALPHA_FLAG;
	else if (!first && m->config.lossless) {
		if (m->remembers && blend_delta((const uint32_t *) img->frame, m->before, w, h, r, img->resized))
			p->from = DIFFERENCE;
	}
	p->q.blend = p->hides || p->from != ALL_PIXELS;
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	(void) product(0, 0);
	const Shown s = { .areas = { { pixels, stride, 4 * r.w, r.h } } };
	/* An earlier frame with the same pixels could have losses. */
	p->q.same = p->exact ? PICTURE : find_repeated(m, &s, r);
	check_movie(m);
}

/* In promises: what the functions that write a frame, or queue it, have in common */
#define ADDS_PICKED(m, img, p) \
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && object(p, sizeof(Picked))) \
	needs(STARTED(m, img) && PICKED(m, p)) \
	writes(whole(m), heap) \
	gives(STARTED(m, img) && (!(p)->hides || (m)->hides))

static int
add_picked_lossless(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	needs(m->codes)
)
{
	open_movie(m);
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	const int status = add_lossless(m, m->vp8l, p->q, pixels, stride);
	check_movie(m);
	return status;
}

/* Proof: parts 2 */
static int
add_picked_lossy(Movie *m, const Image *img, const Picked *p)
PROMISE(ADDS_PICKED(m, img, p))
{
	open_movie(m);
	int stride, status = open_encoders(m);
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	if (!status && p->exact) {
		status = flush(m);
		if (!status)
			status = add_lossless(m, m->lossy.vp8l, p->q, pixels, stride);
	}
	else if (!status)
		status = add_pixels(m, p->q, pixels, stride, p->hides ? m->hidden : NULL, p->from == VISIBLE_ONLY ? m->visible : NULL);
	else if (m->careful)
		status = TOO_LARGE;
	if (status == TOO_LARGE) {
		close_encoders(m);
		/* With all of its pixels, the frame replaces the last one. */
		Queued q = p->q;
		q.blend &= p->from != VISIBLE_ONLY;
		status = q.same == PICTURE ? add_plain(m, q, pixels, stride) : repeat_frame(m, q, m->frames);
	}
	check_movie(m);
	return status;
}

/* No other frame has these hidden squares. */
static void
leave_frame(Movie *m, const Picked *p)
{
	const Rect r = p->q.rect;
	if (p->hides) {
		fewer_macroblocks(r.w, r.h, m->width, m->height);
		memset(m->hidden, 0, sizeof(Unseen) * macroblocks(r.w, r.h));
	}
	m->frames++;
}

/* Prepare for the canvas after this frame. Proof: parts 2 */
static void
finish_picked(Movie *m, const Image *img, const Picked *p, int changed)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && (!p->hides || m->hides) && PART_OF(p->q.rect, img->width, img->height))
	writes(whole(m), heap)
)
{
	const int w = img->width, h = img->height;
	const Rect r = p->q.rect;
	open_movie(m);
	exchanged(w, h);
	(void) product(h, w);
	if (m->remembers && !m->brief && changed)
		copy_rect(m->before, (const uint32_t *) img->frame, w, h, r);
	if (m->brief) {
		free(m->before);
		m->before = NULL;
		m->remembers = 0;
	}
	if (m->careful) {
		/* Leave the memory for the next frame in one piece. */
		close_encoders(m);
		if (m->codes)
			vp8l_trim(m->vp8l);
		free(m->coded.data);
		m->coded = (Buffer) { 0 };
	}
	leave_frame(m, p);
	check_movie(m);
}

/* Add a frame to an animated PNG file. */
static int
add_png(Movie *m, const Image *img, unsigned duration, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && IN_CANVAS(r, img->width, img->height))
	writes(whole(m), heap)
)
{
	const PngPicture canvas = { .pixels = img->frame, .w = img->width, .h = img->height };
	exchanged(img->width, img->height);
	open_movie(m);
	if (!m->has_png) {
		place_output(m);
		m->png = png_movie_new(&canvas);
		m->has_png = m->png != NULL;
	}
	const int good = m->has_png && png_movie_add(m->png, &canvas, duration, r, &m->out);
	/* Leave the memory for the next frame. */
	if (good && m->careful)
		png_movie_trim(m->png);
	check_movie(m);
	return good ? 0 : 413;
}

static int
finish_png(Movie *m, unsigned loops, Output *out)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(out, sizeof(Output)))
	writes(whole(m), *out, heap)
)
{
	open_movie(m);
	/* Without a frame, there is nothing to show. */
	const int status = !m->has_png ? 422 : png_movie_finish(m->png, loops, &m->out) ? 0 : 413;
	if (!status) {
		*out = m->out;
		m->out = (Output) { 0 };
		png_movie_free(m->png);
		m->png = NULL;
		m->has_png = 0;
	}
	check_movie(m);
	return status;
}

/* Add a picture whose changes have marks, or are in all of this rectangle. */
static int
add_picture(Movie *m, const Image *img, unsigned duration, Rect r, const uint16_t *marks)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && STARTED(m, img))
	needs(IN_CANVAS(r, img->width, img->height))
	needs(marks == NULL || CANVAS_MARKS(marks, img->width, img->height))
	writes(whole(m), heap)
)
{
	Picked p = unchanged(duration);
	const int changed = !rect_empty(r);
	if (changed) {
		p.q.rect = r;
		pick_pixels(m, img, marks, &p);
	}
	/* A careful attempt can do without the memory of the encoders. */
	if (img->careful)
		optional_requests(1);
	const int status = m->config.lossless ? add_picked_lossless(m, img, &p) : add_picked_lossy(m, img, &p);
	finish_picked(m, img, &p, changed);
	if (img->careful)
		optional_requests(0);
	return status;
}

/* Bring a picture to the screen, but no change that nobody sees. The marks and the returned rectangle
 * are about what changes there. */
static Rect
update_screen(Movie *m, const Image *img, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && STARTED(m, img) && m->leaves)
	needs(IN_CANVAS(r, img->width, img->height))
	writes(whole(m), heap)
	gives(STARTED(m, img) && IN_CANVAS(returned, img->width, img->height))
	gives(object(m->screen, 4 * PRODUCT(img->height, img->width)))
	gives(CANVAS_MARKS(m->seen, img->width, img->height))
)
{
	open_movie(m);
	const int w = m->width, h = m->height;
	exchanged(w, h);
	(void) product(h, w);
	(void) product(h, MARK_WORDS(w));
	r = mark_update(img->frame, w, h, r, m->step, (uint8_t *) m->screen, m->seen);
	check_movie(m);
	return r;
}

int
movie_add(Movie *m, const Image *img, unsigned duration, Rect r, const uint16_t *marks, unsigned left)
{
	if (m->is_png)
		return add_png(m, img, duration, r);
	const int status = prepare_frame(m, img, left);
	exchanged(img->width, img->height);
	if (status || !m->leaves)
		return status ? status : add_picture(m, img, duration, r, marks);
	r = update_screen(m, img, r);
	exchanged(img->width, img->height);
	Image shown = *img;
	shown.frame = (uint8_t *) m->screen;
	return add_picture(m, &shown, duration, r, m->seen);
}

/* Where such a rectangle begins in the brightness and in the colors */
typedef struct {
	uint32_t light, colors;
} Corner;
static Corner
corner_of(Rect r, int w, int h, int stride)
PROMISE(
	needs(VP8L_SIDES(w, h) && EVEN_PART(r, w, h) && stride % 16 == 0 && stride >= w && stride <= 1 << 13)
	writes()
	gives(PRODUCT(h - 1, stride) <= 1 << 26 && PRODUCT(PLANE_ROWS(h), stride / 2) <= 1 << 25)
	gives(PRODUCT(r.h - 1, stride) <= 1 << 26 && PRODUCT(PLANE_ROWS(r.h), stride / 2) <= 1 << 25)
	gives(returned.light <= 1 << 27 && returned.light + PRODUCT(r.h - 1, stride) + r.w <= PRODUCT(h - 1, stride) + w)
	gives(returned.colors <= 1 << 26 && returned.colors + PRODUCT(PLANE_ROWS(r.h), stride / 2) + ((r.w + 1) >> 1) <=
		PRODUCT(PLANE_ROWS(h), stride / 2) + ((w + 1) >> 1))
)
{
	const int half = stride / 2, y = r.y / 2, rows = PLANE_ROWS(r.h), all = PLANE_ROWS(h);
	adds_up(r.y, r.h - 1, r.y + r.h - 1, stride);
	adds_up(r.y + r.h - 1, h - r.y - r.h, h - 1, stride);
	(void) product(h - r.y - r.h, stride);
	(void) product(h - 1, stride);
	(void) product(r.h - 1, stride);
	adds_up(y, rows, y + rows, half);
	adds_up(y + rows, all - y - rows, all, half);
	(void) product(all - y - rows, half);
	(void) product(all, half);
	(void) product(rows, half);
	return (Corner) { product(r.y, stride) + r.x, product(y, half) + r.x / 2 };
}

static Vp8Planes
part_of_planes(const Vp8Planes *p, Rect r, int w, int h)
{
	const Corner c = corner_of(r, w, h, p->stride);
	return (Vp8Planes) { p->y + c.light, p->u + c.colors, p->v + c.colors, p->stride };
}

/* The planes of a frame. Proof: separate */
static void
pick_planes(Movie *m, const Image *img, const Vp8Planes *planes, const uint16_t *marks, Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && PART_OF(p->q.rect, img->width, img->height))
	needs(CANVAS_PLANES(planes, img->width, img->height))
	needs(CANVAS_MARKS(marks, img->width, img->height))
	writes(whole(m), p->q.rect, p->q.blend, p->q.same, p->from, p->hides, heap)
	gives(STARTED(m, img) && PICKED(m, p) && EVEN_PART(p->q.rect, img->width, img->height))
)
{
	const int w = img->width, h = img->height;
	const Rect changed = p->q.rect;
	open_movie(m);
	Rect r = whole_pairs(changed, w, h, 0);
	p->from = ALL_PIXELS;
	p->hides = 0;
	const Rect colors = { r.x / 2, r.y / 2, (r.w + 1) / 2, (r.h + 1) / 2 };
	const int across = (w + 1) / 2, down = (h + 1) / 2;
	planes_facts(planes->stride, w, h);
	const int border = m->frames && (cuts_color(planes->u, planes->stride / 2, across, down, colors, 0) ||
		cuts_color(planes->v, planes->stride / 2, across, down, colors, 0));
	if (border)
		r = m->hides ? with_border(r, w, h) : (Rect) { 0, 0, w, h };
	p->q.rect = r;
	fewer_macroblocks(r.w, r.h, w, h);
	(void) macroblocks(r.w, r.h);
	if (m->hides && m->frames && (unseen_marks(marks, w, h, r, changed, 0, m->hidden) >= LEAST_HIDDEN / 16 || border))
		p->hides = 1;
	else if (m->hides)
		memset(m->hidden, 0, sizeof(Unseen) * macroblocks(r.w, r.h));
	p->q.blend = p->hides;
	const Vp8Planes part = part_of_planes(planes, r, w, h);
	smaller_part(r, w, h);
	const int half = part.stride / 2, columns = (r.w + 1) / 2, rows = (r.h + 1) / 2;
	const Shown s = { .areas = { { part.y, part.stride, r.w, r.h }, { part.u, half, columns, rows }, { part.v, half, columns, rows } } };
	p->q.same = find_repeated(m, &s, r);
	check_movie(m);
}

/* Proof: parts 2 */
static int
add_planes(Movie *m, const Image *img, const Vp8Planes *planes, const Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && PICKED(m, p) && EVEN_PART(p->q.rect, img->width, img->height))
	needs(CANVAS_PLANES(planes, img->width, img->height))
	writes(whole(m), heap)
	gives(STARTED(m, img) && (!p->hides || m->hides))
)
{
	open_movie(m);
	int status = open_encoders(m);
	if (!status) {
		const Vp8Planes part = part_of_planes(planes, p->q.rect, m->width, m->height);
		status = add_video(m, p->q, &part, p->hides ? m->hidden : NULL);
	}
	if (status == TOO_LARGE) {
		/* There are only planes. A careful attempt has the pixels. */
		close_encoders(m);
		need_care();
		status = 413;
	}
	check_movie(m);
	return status;
}

static void
finish_added_planes(Movie *m, const Image *img, const Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && (!p->hides || m->hides) && PART_OF(p->q.rect, img->width, img->height))
	writes(whole(m), heap)
)
{
	open_movie(m);
	leave_frame(m, p);
	check_movie(m);
}

int
movie_add_planes(Movie *m, const Image *img, unsigned duration, Rect r, const Vp8Planes *planes, const uint16_t *marks, unsigned left)
{
	int status = prepare_frame(m, img, left);
	if (status)
		return status;
	Picked p = unchanged(duration);
	if (!rect_empty(r)) {
		p.q.rect = r;
		pick_planes(m, img, planes, marks, &p);
	}
	status = add_planes(m, img, planes, &p);
	finish_added_planes(m, img, &p);
	return status;
}

int
movie_finish(Movie *m, unsigned loops, Output *out)
{
	if (m->is_png)
		return finish_png(m, loops, out);
	open_movie(m);
	const int status = m->begun ? flush(m) : 422;
	if (!status) {
		put32(m->head + 4, m->out.size - 8);
		/* There are 16 bits for this number. */
		put16(m->head + HEADER - 2, loops < 65535 ? loops : 65535);
		*out = m->out;
		m->out = (Output) { 0 };
		m->head = NULL;
		m->begun = 0;
	}
	check_movie(m);
	return status;
}

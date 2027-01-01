/* WebP containers for stills and animations. See
 * https://developers.google.com/speed/webp/docs/riff_container */
#ifdef CBMC
#define WEBP_MOVIE_PRIVATE
#endif
#include "webp.h"
#include <stdlib.h>
#include <string.h>
#include <wasm_simd128.h>
#include "alpha-mask.h"
#include "careful.h"
#include "format-choice.h"
#include "geometry.h"
#include "longer.h"
#include "look.h"
#include "marks.h"
#include "planned.h"
#include "png-writer.h"
#include "shrink.h"
#include "simd.h"
#include "vp8/encoder.h"
#include "vp8l.h"
#include "webp-choice.h"
#include "webp-near.h"
#ifdef CBMC
#include "proofs/memory/webp-written.h"
#endif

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
	/* Chunks of pictures without losses, for those that may be smaller like that */
	Buffer exact;
	size_t symbols;              /* of the last picture */
	int count;
} Lossy;

/* What the proofs have to know about it, if its encoders are there or not */
#define LOSSY_COUNT(l) ((l)->count >= 0 && (l)->count <= VP8_QUEUE && (l)->room <= VP8L_AREA && \
	((l)->open || ((l)->room == 0 && (l)->alpha.room == 0 && (l)->exact.room == 0)))
#define LOSSY_STATE(say, l) say(LOSSY_COUNT(l)) \
	say(growing((l)->vp8, (l)->open, vp8_bytes)) say(growing((l)->vp8l, (l)->open, sizeof(Vp8l))) \
	VP8L_STATE(say, (l)->open, (l)->vp8l) \
	say(growing((l)->plane, (l)->room, (l)->room)) say(BUFFER(&(l)->alpha)) say(BUFFER(&(l)->exact))
/* An encoder for lossless pictures, if it's there. say is needs or gives. */
#define VP8L_STATE(say, there, v) say(!(there) || VP8L_COUNT(v)) say(!(there) || VP8L_TOKENS(v)) say(!(there) || VP8L_SCRATCH(v)) \
	say(!(there) || VP8L_MASK(v, above)) say(!(there) || VP8L_MASK(v, left))

/* still: this isn't an animation. photo: such a picture whose planes come from a JPEG or a lossy WebP file. Returns an HTTP status, or 0. */
static int
lossy_open(Lossy *l, const Settings *config, int still, int photo)
PROMISE(
	needs(object(l, sizeof(Lossy)) && object(config, sizeof(Settings)))
	writes(*l, heap)
	gives(returned == 0 || returned == 413)
	gives(l->open == !returned && LOSSY_COUNT(l) && l->count == 0)
	gives(growing(l->vp8, l->open, vp8_bytes))
	gives(growing(l->vp8l, l->open, sizeof(Vp8l)))
	gives(!l->open || VP8L_EMPTY(l->vp8l))
	gives(missing(l->plane) && l->room == 0 && missing(l->alpha.data) && l->alpha.size == 0 && l->alpha.room == 0)
	gives(missing(l->exact.data) && l->exact.size == 0 && l->exact.room == 0)
)
{
	Vp8Tuning tuning;
	vp8_tuning(&tuning, config->quality);
	if (photo)
		vp8_tune_photo(&tuning);
	tuning.effort = config->effort;
	tuning.varied = still;
	Vp8 *const vp8 = vp8_new(&tuning);
	Vp8l *const vp8l = vp8 ? vp8l_new(0, config->effort) : NULL;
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
	needs(growing(l->plane, l->room, l->room)) needs(BUFFER(&l->alpha)) needs(BUFFER(&l->exact))
	writes(*l, whole(l->vp8), whole(l->vp8l), heap)
	frees(l->vp8, l->vp8l, l->plane, l->alpha.data, l->exact.data, l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left)
	gives(!l->open && l->count == 0 && l->room == 0 && l->alpha.size == 0 && l->alpha.room == 0 && l->exact.size == 0 && l->exact.room == 0)
	gives(missing(l->vp8) && missing(l->vp8l) && missing(l->plane) && missing(l->alpha.data) && missing(l->exact.data))
)
{
	vp8_free(l->vp8);
	vp8l_free(l->vp8l);
	free(l->plane);
	free(l->alpha.data);
	free(l->exact.data);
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
		WIDE_LOOP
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
		WIDE_LOOP
		for (; x < w; x++)
		COUNTS(x, w, whole(plane))
			out[x] = row[4 * x + 3];
	}
}

/* What nobody sees of a picture, or NULL */
#define UNSEEN_MAP(unseen, w, h) (missing(unseen) || object(unseen, sizeof(Unseen) * VP8_MACROBLOCKS(w, h)))

/* Queue the colors of a picture, and copy its alpha. If `unseen` is there, all
 * pixels are opaque, but nobody sees these squares. */
static int
lossy_add(Lossy *l, const uint8_t *bgra, int stride, int w, int h, const Unseen *unseen, int moving)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->room <= VP8L_AREA && VP8(l->vp8))
	needs(growing(l->plane, l->room, l->room))
	needs(PIXELS(bgra, stride, w, h))
	needs(UNSEEN_MAP(unseen, w, h))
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
	needs(UNSEEN_MAP(unseen, w, h))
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

/* Where the part of a queued picture ends. It never needs these limits. */
static size_t
part_end(const Buffer *all, const size_t ends[VP8_QUEUE], int i)
{
	return i < 0 || i >= VP8_QUEUE ? 0 : ends[i] < all->size ? ends[i] : all->size;
}

/* Zero if it has none */
static size_t
part_size(const Buffer *all, const size_t ends[VP8_QUEUE], int i)
{
	const size_t start = i > 0 ? part_end(all, ends, i - 1) : 0, end = part_end(all, ends, i);
	return start < end ? end - start : 0;
}

/* Zero for an opaque picture */
static size_t
alpha_size(const Lossy *l, int i)
{
	return part_size(&l->alpha, l->ends, i);
}

static size_t
lossy_size(const Lossy *l, int i)
{
	const size_t alpha = alpha_size(l, i);
	return (alpha ? chunk_size(alpha) : 0) + chunk_size(vp8_size(l->vp8, i));
}

/* The lossy file has so many bytes. If much of it is alpha without a filter, try another
 * way to write that. */
enum { LARGE_ALPHA = 128, ALPHA_PART = 6 };
static void
shorten_alpha(Lossy *l, int w, int h, size_t file)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->open && l->count == 1 && VP8L_SIDES(w, h) && l->room >= (size_t) w * h)
	LOSSY_STATE(needs, l)
	writes(heap, l->ends, VP8L_ALL(l->vp8l); IF_ANY(l->plane); l->alpha.data != NULL: whole(l->alpha.data); l->alpha)
	frees(l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left, l->alpha.data)
	VP8L_GIVES(l->vp8l)
	gives(BUFFER_THEN(&l->alpha))
)
{
	const size_t alpha = alpha_size(l, 0);
	if (alpha < LARGE_ALPHA || alpha < file / ALPHA_PART)
		return;
	picture_facts(4 * w, w, h);
	vp8l_alpha_again(l->vp8l, l->plane, w, h, &l->alpha);
	l->ends[0] = l->alpha.size;
}

/* The header of a chunk. A padding of zero or one byte follows the payload. */
static int
write_head(Output *out, const char tag[4], size_t payload)
PROMISE(
	needs(object(out, sizeof(Output)) && object(tag, 4))
	writes(*out, heap)
	gives(returned ? OUTPUT_MORE(out, 8) : heap_can_fail)
)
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
	gives(!returned || OUTPUT_LONGER(out, before))
)
{
	const size_t alpha = alpha_size(l, i), size = vp8_size(l->vp8, i);
	if (alpha && !(write_head(out, "ALPH", alpha) &&
			output_write(out, l->alpha.data + part_end(&l->alpha, l->ends, i) - alpha, alpha) && output_write(out, "", alpha & 1)))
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

/* The lossy file has `size` bytes. Try to shorten its alpha, and return the new size. This takes time, and doesn't
 * help if there is a lossless file that is smaller than all the rest. */
static size_t
shorten_still(Lossy *l, int w, int h, size_t size, size_t lossless)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->open && l->count == 1 && VP8L_SIDES(w, h) && l->room >= (size_t) w * h)
	LOSSY_STATE(needs, l)
	writes(heap, l->ends, VP8L_ALL(l->vp8l); IF_ANY(l->plane); l->alpha.data != NULL: whole(l->alpha.data); l->alpha)
	frees(l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left, l->alpha.data)
	VP8L_GIVES(l->vp8l)
	gives(BUFFER_THEN(&l->alpha))
)
{
	if (lossless && lossless <= size - alpha_size(l, 0))
		return size;
	shorten_alpha(l, w, h, size);
	return STILL_HEAD(1) + lossy_size(l, 0);
}

/* Append the file of the only queued picture, whose colors and alpha are coded. What nobody needs
 * any more is free before the output grows. */
static int
write_still(Lossy *l, int alpha, int w, int h, Output *out)
PROMISE(
	needs(object(l, sizeof(Lossy)) && l->open && VP8L_SIDES(w, h) && object(out, sizeof(Output)))
	needs(!alpha || (l->count == 1 && l->room >= (size_t) w * h))
	LOSSY_STATE(needs, l)
	writes(heap, pointer(l->plane), l->room, l->ends, *out, whole(l->vp8), VP8L_ALL(l->vp8l); IF_ANY(l->plane); l->alpha.data != NULL: whole(l->alpha.data); l->alpha)
	frees(l->plane, l->vp8l->tokens, l->vp8l->scratch, l->vp8l->above, l->vp8l->left, l->alpha.data)
	gives(returned == 0 || returned == 413)
	gives(missing(l->plane) && l->room == 0 && VP8L_EMPTY(l->vp8l) && BUFFER_THEN(&l->alpha))
)
{
	vp8l_trim(l->vp8l);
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
	gives(out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
)
{
	picture_facts(stride, w, h);
	return vp8l_colors(v, (const uint32_t *) bgra, stride / 4, w, h, search, out);
}

/* If a picture is known to be a drawing, `edges` says about how many pixels are not
 * like the one to their left. The others are one of these. */
enum { ANY_PICTURE = -1, ANY_FRAME = -2 };
static int
add_many_colors(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int edges, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
)
{
	picture_facts(stride, w, h);
	const uint32_t *const pixels = (const uint32_t *) bgra;
	return edges < 0 ? vp8l_any(v, pixels, stride / 4, w, h, edges == ANY_FRAME, out) : vp8l_drawing(v, pixels, stride / 4, w, h, edges, out);
}

/* Append the payload of a lossless picture. If it's known to be a drawing, `edges` says about how many
 * pixels are not like the one to their left. */
static int
add_payload(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int search, int edges, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	gives(out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
)
{
	const int status = add_few_colors(v, bgra, stride, w, h, search, out);
	return status == 415 ? add_many_colors(v, bgra, stride, w, h, edges, out) : status;
}

/* In promises: the header, the most that the encoder writes, and the padding. A frame with this is smaller than largest_frame(). */
#define CHUNK_FITS(out, w, h) ((out)->size - before((out)->size) <= 4 * ((size_t) (w) * (h)) + 8 + VP8L_MORE + 1)
_Static_assert(FRAME_HEADER + 8 + VP8L_MORE + 1 <= 128, "check largest_frame");

/* Append a chunk with its header and padding. After a failure, all memory for
 * the encoder is free again. */
static int
add_chunk(Vp8l *v, const uint8_t *bgra, int stride, int w, int h, int search, int edges, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, bgra, stride, w, h, out)
	/* It's never 415: that only says that the encoder should try another way. */
	gives(returned == 0 || returned == 413)
	gives(returned ? out->size == before(out->size) : out->size >= before(out->size) + 8 && CHUNK_FITS(out, w, h))
)
{
	const size_t start = out->size, head = start + 8;
	if (!buffer_reserve(out, 8))
		return 413;
	out->size = head;
	const int status = add_payload(v, bgra, stride, w, h, search, edges, out);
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
	gives(returned ? returned == 413 : OUTPUT_MORE(out, 8 + p->size + (p->size & 1)))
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
		WIDE_LOOP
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
#define BUFFER_AFTER(b) (((b)->room == 0 ? missing((b)->data) : __CPROVER_was_freed(before((b)->data)) ? object((b)->data, (b)->room) \
	: (b)->room == before((b)->room) && points((b)->data, before((b)->data))) && \
	(b)->size <= (b)->room && (b)->room <= MOST_BUFFER)

/* Nobody sees the colors of transparent pixels, but they change what the encoder does. Give them 0.
 * Returns whether any had another one. */
static int
clear_colors(uint32_t *pixels, uint32_t n)
PROMISE(needs(n >= 1 && n <= 1 << 26 && object(pixels, 4 * n)) writes(whole(pixels)))
{
	uint32_t all = 0;
	WIDE_LOOP
	for (uint32_t i = 0; i < n; i++)
	COUNTS(i, n, all, whole(pixels))
	{
		const uint32_t hidden = pixels[i] >> 24 ? 0 : pixels[i];
		all |= hidden;
		pixels[i] ^= hidden;
	}
	return all != 0;
}

/* The whole lossless file, or nothing if there is not enough memory. Returns whether colors that nobody
 * sees may have changed it, and in `longer` if it had more time than usual.
 * Proof: no-tables */
static int
lossless_file(const Image *img, Buffer *file, int *longer)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	needs(object(longer, sizeof(int)))
	writes(*file, *longer, heap)
	gives(BUFFER(file))
)
{
	const int w = img->width, h = img->height;
	(void) picture_size(w, h);
	Vp8l *v = vp8l_new(!img->lossless, img->effort);
	if (v)
		v->smooth = img->smooth, v->took = img->effort == EFFORT_FAST ? (Took) { 0 } : img->took;
	Buffer b = { 0 };
	int status = 413;
	if (v && buffer_reserve(&b, 12)) {
		b.size = 12;
		status = add_chunk(v, img->frame, 4 * w, w, h, 1, ANY_PICTURE, &b);
	}
	/* With so many colors, it may not have seen all of them. */
	const int hidden = v && (v->hidden || v->count == VP8L_COLORS);
	*longer = v && v->longer;
	vp8l_free(v);
	if (status) {
		free(b.data);
		return hidden;
	}
	put_file(b.data, b.size);
	*file = b;
	return hidden;
}

/* The same, but without the influence of these colors, unless they have to stay. Resizing removes them. The result is
 * whether it had more time than usual. */
static int
make_lossless(Image *img, Buffer *file)
PROMISE(
	needs(object(img, sizeof(Image)) && FRAME(img) && object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	writes(*file, whole(img->frame), heap)
	gives(BUFFER(file))
)
{
	int longer;
	const int hidden = lossless_file(img, file, &longer);
	exchanged(img->width, img->height);
	if (hidden && !img->lossless && !img->resized && clear_colors((uint32_t *) img->frame, product(img->height, img->width))) {
		free(file->data);
		*file = (Buffer) { 0 };
		(void) lossless_file(img, file, &longer);
	}
	return longer;
}

/* About how large this file would be without a longer search. Whether to try other files as well was tuned with such ones. */
static inline size_t
usual_size(size_t size, int longer)
{
	return longer ? size + size / 16 : size;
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

/* What a conversion takes, for the choice of files. A fast one has no time for more of them. */
static Took
time_so_far(const Image *img)
PROMISE(needs(object(img, sizeof(Image))) writes())
{
	return img->effort == EFFORT_FAST ? (Took) { 0 } : img->took;
}

/* Whether a file with these fewer colors is worth its time next to those with so many bytes, or before there is any */
static int
is_simpler(const Image *img, const Guess *guess, int quality, size_t lossy, size_t exact, Guess *simpler)
PROMISE(needs(object(img, sizeof(Image)) && FRAME(img) && object(guess, sizeof(Guess)) && quality >= 1 && quality <= 100 && object(simpler, sizeof(Guess))) writes(*simpler))
{
	Vp8Tuning tuning;
	vp8_tuning(&tuning, quality);
	exchanged(img->width, img->height);
	guess_sizes(simpler, (const uint32_t *) img->frame, img->width, img->height, tuning.step);
	return simpler_is_smaller(guess, simpler, lossy, exact);
}

/* Make the lossless file with fewer colors after simplify_colors() has `changed` the pixels. If alpha has moved, the file is mostly smaller, but
 * not always: even slopes of alpha take few bytes as they are. So this also makes the one where alpha stays, from the `old` pixels, and
 * keeps the smaller one. Returns whether it had more time than usual. */
static int
make_fewer(Settings *config, Image *img, int changed, const uint32_t *old, Buffer *file)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(object(img, sizeof(Image)) && FRAME(img) && !img->whole_colors && img->planes == NULL)
	needs(changed != ALPHA_MOVED || object(old, 4 * RESULT_PIXELS(img)))
	needs(object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	writes(config->quality, config->look, *file, whole(img->frame), heap)
	gives(BUFFER(file) && config->quality >= 1 && config->quality <= 100)
)
{
	const int longer = make_lossless(img, file);
	if (changed != ALPHA_MOVED || !file->size)
		return longer;
	exchanged(img->width, img->height);
	memcpy(img->frame, old, 4 * (size_t) product(img->height, img->width));
	(void) simplify_colors(img, config, 0, 0, NULL);
	Buffer same = { 0 };
	const int again = make_lossless(img, &same);
	if (!same.size || same.size > file->size) {
		free(same.data);
		return longer;
	}
	free(file->data);
	*file = same;
	return again;
}

/* Before there is any file, make the lossless one with fewer colors if it is probably smaller. The pixels are as before after that,
 * for a lossy file. Returns whether it had more time than usual. */
static int
make_simpler(Settings *config, Image *img, Guess *guess, Buffer *file)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(object(img, sizeof(Image)) && FRAME(img) && !img->whole_colors && img->planes == NULL && object(guess, sizeof(Guess)))
	needs(object(file, sizeof(Buffer)) && file->data == NULL && file->size == 0 && file->room == 0)
	writes(config->quality, config->look, *file, *guess, whole(img->frame), heap)
	gives(BUFFER(file) && config->quality >= 1 && config->quality <= 100)
)
{
	if (!may_simplify(guess, time_so_far(img), 0, 0))
		return 0;
	exchanged(img->width, img->height);
	const size_t size = 4 * (size_t) product(img->height, img->width);
	uint32_t *const old = try_malloc(planned_first(size));
	if (!old)
		return 0;
	int longer = 0;
	const int changed = simplify_colors(img, config, 1, simplifies_from(guess), old);
	if (changed) {
		Guess simpler;
		if (is_simpler(img, guess, config->quality, 0, 0, &simpler))
			longer = make_fewer(config, img, changed, old, file);
		if (file->size)
			take_simpler(guess, &simpler);
		memcpy(img->frame, old, size);
	}
	free(old);
	return longer;
}

/* There is a lossy file with so many bytes. Make a lossless one as well if that may pay.
 * The pixels are free after that. */
static void
try_lossless(Settings *config, Image *img, const Guess *guess, size_t lossy, Buffer *file)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(object(img, sizeof(Image)) && FRAME(img) && !img->whole_colors && img->planes == NULL && object(guess, sizeof(Guess)))
	needs(object(file, sizeof(Buffer)) && BUFFER(file))
	writes(config->quality, config->look, whole(img->frame), pointer(img->frame), pointer(img->planes), *file, heap)
	frees(img->frame, file->data)
	gives(gone(before(img->frame)) && missing(img->frame) && missing(img->planes))
	gives(BUFFER_AFTER(file))
)
{
	/* The rules for these guesses were found when lossy files had about 2 % more bytes at the same look. */
	const size_t usual = lossy + lossy / 50;
	const Took took = time_so_far(img);
	if (!file->data && lossless_pays(guess, usual) && !may_simplify(guess, took, usual, 0))
		(void) make_lossless(img, file);
	/* One with fewer colors is almost always smaller than one with all of them, and has sharper edges than a lossy one. */
	if (may_simplify(guess, took, usual, file->size)) {
		exchanged(img->width, img->height);
		Guess simpler;
		uint32_t *const old = guess->transparent ? try_malloc(planned_first(4 * (size_t) product(img->height, img->width))) : NULL;
		const int changed = simplify_colors(img, config, !!old, 0, old);
		if (changed && is_simpler(img, guess, config->quality, usual, file->size, &simpler)) {
			Buffer fewer = { 0 };
			(void) make_fewer(config, img, changed, old, &fewer);
			if (fewer.size && (!file->size || fewer.size < file->size)) {
				free(file->data);
				*file = fewer;
			} else
				free(fewer.data);
		}
		free(old);
	}
	if (!file->data && lossless_pays(guess, usual))
		(void) make_lossless(img, file);
	free_frame(img);
}

/* Prove the two alternatives of RESULT separately. With planes there is no alpha or lossless file to make. */
#ifdef LOSSY_PLANES
#define LOSSY_INPUT(img) (LOSSY_PLANES ? PLANES(img) && missing((img)->frame) : missing((img)->planes) && FRAME(img))
#else
#define LOSSY_INPUT(img) RESULT(img)
#endif

/* Whether a lossy file of this size is hardly longer than that of a single color, which takes about 2 bytes for 1000 pixels. Then a lossless one is probably
 * much shorter. Of 518 public JPEG files, this is so for two, both of empty pages, and for no other one. */
static int
is_blank(int w, int h, size_t size)
PROMISE(needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192) writes())
{
	return size < 120 + (size_t) product(h, w) / 400;
}

/* There is a lossy file with so many bytes, from planes. Make a lossless one as well if the picture is nearly empty and there is time.
 * The planes are free after that. */
static void
try_blank(const Settings *config, Image *img, size_t lossy, Buffer *file)
PROMISE(
	needs(object(config, sizeof(Settings)))
	needs(object(img, sizeof(Image)) && !img->whole_colors && missing(img->frame) && PLANES(img))
	needs(object(file, sizeof(Buffer)) && BUFFER(file))
	writes(pointer(img->frame), pointer(img->planes), *file, heap)
	frees(img->planes)
	gives(gone(before(img->planes)) && missing(img->frame) && missing(img->planes))
	gives(BUFFER_AFTER(file))
)
{
	if (!file->data && config->exactness != LOSSLESS_NEVER && is_blank(img->width, img->height, lossy) && has_time_for_blank(time_so_far(img), img->width, img->height) &&
		planes_to_frame(img))
		(void) make_lossless(img, file);
	free_frame(img);
}

/* If alpha moves, its part of the file gets up to a third smaller. */
#define MOVED_SAVES 2

/* If there are pixels, `guess` is about them, and `file` can be their lossless file already. If the guess says
 * that it may pay, this makes one. Planes only get one if there is hardly anything in the picture.
 * The result is the lossless file if that isn't larger than the lossy one.
 * If this fails for a lack of memory, the frame or the planes are often still there. Proof: cases LOSSY_PLANES; parts 6; separate; no-tables */
static int
encode_lossy(Settings *config, Image *img, const Guess *guess, Buffer *file, Output *out)
PROMISE(
	needs(object(config, sizeof(Settings)) && config->quality >= 1 && config->quality <= 100)
	needs(object(img, sizeof(Image)) && !img->whole_colors && object(out, sizeof(Output)))
	needs(LOSSY_INPUT(img))
	needs(object(guess, sizeof(Guess)) && object(file, sizeof(Buffer)) && BUFFER(file))
	writes(config->quality, config->look, pointer(img->frame), pointer(img->planes), *file, *out, heap; IF_ANY(img->frame))
	frees(img->frame, img->planes, file->data)
	gives(used_up(img->frame) && used_up(img->planes))
	gives(BUFFER_AFTER(file))
)
{
	const int w = img->width, h = img->height;
	(void) picture_size(w, h);
	planes_as_products(w, h);
	Lossy l;
	int status = lossy_open(&l, config, 1, !!img->planes);
	if (!status)
		status = !img->planes ? lossy_add(&l, img->frame, 4 * w, w, h, NULL, 0)
			: vp8_add_planes(l.vp8, img->planes, w, h) ? 0 : 413;
	if (!status && !vp8_flush(l.vp8))
		status = 413;
	const int alpha = !status && !img->planes && !l.opaque;
	/* What follows almost never needs more memory than the pixels. */
	/* The pixels stay if a file with fewer colors may follow. */
	const int only = img->planes || ((guess->huge || file->data || lossless_first(guess)) && !may_simplify(guess, time_so_far(img), guess->lossy, file->size) &&
		(guess->simpler || !fewer_colors_pay(guess, guess->lossy, file->size)));
	const uint32_t moved = alpha ? simplify_alpha(img, config, l.plane) : 0;
	if (!status && img->planes)
		try_blank(config, img, STILL_HEAD(0) + lossy_size(&l, 0), file);
	else if (!status && only)
		free_frame(img);
	if (alpha)
		status = lossy_alpha(&l, NULL, NULL, w, h, 1);
	if (!status) {
		/* With a profile, a lossless file gets the extended header, too. So it doesn't count for a comparison. */
		const size_t both = alpha && img->profile.size ? STILL_HEAD(1) - STILL_HEAD(0) : 0;
		size_t size = STILL_HEAD(alpha) + lossy_size(&l, 0) - both;
		/* The rules for other files were found when alpha stayed as it is. */
		if (!only) {
			Guess now = *guess;
			now.saved = moved ? alpha_size(&l, 0) / MOVED_SAVES : 0;
			try_lossless(config, img, &now, size + now.saved, file);
		}
		if (alpha)
			size = shorten_still(&l, w, h, size + both, file->size ? file->size + both : 0) - both;
		status = file->size && lossless_wins(file->size, size, moved) ? take_file(file, out) : write_still(&l, alpha, w, h, out);
	}
	if (l.open)
		lossy_close(&l);
	return status;
}

void
settle_quality(Settings *config, const Image *img)
{
	if (config->look != 1)
		return;
	config->look = LOOK_DONE;
	/* A file from a JPEG picture starts with this byte. */
	const Looks l = { img->planes ? img->planes : img->frame, img->planes ? LOOK_WEBP_PLANES : LOOK_BGRA, img->width, img->height, img->type == 0xff };
	if (img->planes)
		is_product((img->height + 15) & ~15, (img->width + 15) & ~15, LOOKS_BLOCKS(&l));
	config->quality = webp_quality(&l, config->quality, 0);
}

/* Only the promises of the other encoders mention table entries. Proof: no-tables */
int
encode_webp(const Settings *wanted, Image *img, Output *out)
{
	int status = 413;
	Settings own = *wanted;
	Settings *const config = &own;
	img->effort = config->effort;
	img->smooth = 0;
	if (!img->careful) {
		/* Planes are always lossy. */
		const int exact = config->lossless && !img->planes, never = config->exactness == LOSSLESS_NEVER;
		Guess guess = { 0 };
		Buffer file = { 0 };
		if (!exact && !img->planes) {
			/* Whether to try a lossless file doesn't depend on a quality that was chosen here. Otherwise, some files would get larger. */
			Vp8Tuning tuning;
			vp8_tuning(&tuning, wanted->quality);
			exchanged(img->width, img->height);
			const uint32_t pixels = product(img->height, img->width);
			guess_sizes(&guess, (const uint32_t *) img->frame, img->width, img->height, tuning.step);
			if (guess.hidden)
				settle_quality(config, img);
			if (guess.hidden && clear_colors((uint32_t *) img->frame, pixels))
				guess_sizes(&guess, (const uint32_t *) img->frame, img->width, img->height, tuning.step);
			img->smooth = guess.smooth;
			if (never)
				guess.huge = 1;
			else if (keeps_palettes(config) && !lossless_first(&guess))
				guess.few = !!small_palette(img);
		}
		int longer = 0;
		const int first = !img->planes && !never && lossless_first(&guess);
		if (!exact && first)
			longer = make_simpler(config, img, &guess, &file);
		if ((exact || first) && !file.data)
			longer = make_lossless(img, &file);
		if (!exact && !(file.size && lossless_enough(&guess, usual_size(file.size, longer)))) {
			settle_quality(config, img);
			status = encode_lossy(config, img, &guess, &file, out);
		}
		/* It is also good if there was not enough memory for the lossy one. */
		if (status == 413 && file.size)
			status = take_file(&file, out);
		free(file.data);
	}
	if (status != 413 || (img->planes && !planes_to_frame(img)) || !img->frame)
		return status;
	/* A few pictures take too many bits, or more memory than there is. The simple way always
	 * fits: its file has four bytes for each pixel, and PLAIN_HEAD more, at most. */
	writing_starts();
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

/* The guess for a frame. Colors that nobody sees are gone then. */
static void
guess_frame(const Settings *config, Image *img, Guess *guess)
{
	Vp8Tuning tuning;
	vp8_tuning(&tuning, config->quality);
	uint32_t *const pixels = (uint32_t *) img->frame;
	guess_sizes(guess, pixels, img->width, img->height, tuning.step);
	if (guess->hidden && clear_colors(pixels, product(img->height, img->width)))
		guess_sizes(guess, pixels, img->width, img->height, tuning.step);
	img->effort = config->effort;
	img->smooth = guess->smooth;
}

/* What the color profile adds to a WebP file: its chunk, and the extended header. An AVIF file has numbers for the usual ones. */
static size_t
profile_bytes(const Image *img)
{
	return img->profile.size ? chunk_size(img->profile.size) + 8 + VP8X_CHUNK_SIZE : 0;
}

/* The same settings, but the quality was found for an AVIF file, which stays */
static Settings
known_quality(const Settings *config)
{
	Settings own = *config;
	own.look = own.look ? LOOK_DONE : 0;
	return own;
}

int
encode_if_smaller(const Settings *config, Image *img, Output *out)
{
	Guess guess;
	Buffer file = { 0 };
	guess_frame(config, img, &guess);
	const Took took = img->took;
	const int type = img->type, area = guess.area;
	/* With more time than usual, there are all files, and the smallest one wins. The AVIF file comes first, so that none has to be made twice. */
	if (time_so_far(img).more > 0 && (took.ms > 0 || took.more == INFINITY) && has_time_for_files(type, took, area, guess.lossless, 3)) {
		img->most = 1;
		return 0;
	}
	const int late = avif_is_late(type, took, area, guess.lossless);
	guess.few = !late && small_palette(img);
	if (lossless_before_avif(&guess, late)) {
		Settings own = known_quality(config);
		make_simpler(&own, img, &guess, &file);
		if (!file.size)
			make_lossless(img, &file);
		const size_t size = file.size + profile_bytes(img);
		if (file.size && (lossless_beats_avif(&guess, size, late) || (!late && lossless_will_do(&guess, size) && !has_time_for_files(type, took, area, size, 1)))) {
			free_frame(img);
			return take_file(&file, out);
		}
	}
	const uint32_t most = late || has_time_for_files(type, took, area, guess.lossless, 1 + !!file.size) ? avif_pays_until(&guess, file.size) : 0;
	img->most = most ? most + profile_bytes(img) : 0;
	free(file.data);
	return 0;
}

/* Make a lossless file with fewer colors, and keep it if it's shorter than the one that there may be. */
static void
try_simpler(const Settings *config, Image *img, const Guess *guess, Buffer *file)
{
	Settings own = known_quality(config);
	uint32_t *const old = guess->transparent ? try_malloc(planned_first(4 * (size_t) product(img->height, img->width))) : NULL;
	const int changed = simplify_colors(img, &own, !!old, 0, old);
	Buffer fewer = { 0 };
	if (changed)
		make_fewer(&own, img, changed, old, &fewer);
	free(old);
	if (fewer.size && (!file->size || fewer.size < file->size)) {
		free(file->data);
		*file = fewer;
	} else
		free(fewer.data);
}

int
encode_below(const Settings *config, Image *img, size_t avif, Output *out)
{
	Guess guess;
	Buffer file = { 0 };
	guess_frame(config, img, &guess);
	const int more = img->took.more > 0;
	const size_t extra = profile_bytes(img), all = more ? avif : (size_t) (DEARER * avif), room = all > extra ? all - extra : 0;
	if (more ? lossless_may_be_smaller(&guess, room) : lossless_pays(&guess, room))
		make_lossless(img, &file);
	if (more ? fewer_colors_may_be_smaller(&guess, room, file.size) : !(file.size && file.size <= room) && fewer_colors_beat_avif(&guess, room, file.size))
		try_simpler(config, img, &guess, &file);
	free_frame(img);
	const int status = file.size && file.size <= room ? take_file(&file, out) : 0;
	free(file.data);
	return status;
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
	only_proof(output_begins(file, p, 12 + header + chunk_size(profile->size));)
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
	Rect exact;                  /* its place without losses */
	int blends;                  /* there, it's transparent where nothing changes */
	size_t chunk, chunk_size;    /* and where it is in m->lossy.exact. Without such a chunk, its size is 0. */
	int sure;                    /* That chunk is taken without looking at the other way. */
	int only;                    /* There is no other way: the lossy encoder doesn't know this picture. */
	size_t guess;                /* If so, about how many bytes that would take. Otherwise, the encoder says it. */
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
_Static_assert(FRAME_HEADER == FRAME_HEAD, "check plainFrame");
_Static_assert(PLAIN_HEAD == VP8L_MORE, "check largest_frame");
_Static_assert(sizeof(void *) != 4 || (MOST_PIECE == sizeof(Piece) + MOST_ADDED && MOST_ADDED >= USUAL_ROOM), "check the plans for writing");

typedef struct {
	int w, h, frame;
} Recent;

#ifdef CBMC
/* Only for proofs: any one of the frames in a file. What they prove about it is true for each of them. */
anything(any_frame);
/* What they follow of the frames that are written already */
typedef struct {
	int written;                 /* so many */
	/* A frame has begun, but it isn't complete. If the next one begins then, a part of it stays in the file for ever. */
	int partly, broken;
	/* The frame any_frame: what is in its header, where that begins, and where its payload ends */
	Rect rect;
	uint32_t duration, begins, ends;
	int blend, alpha;            /* alpha: does its payload have transparent pixels? */
	uint32_t next;               /* where the frame behind it begins */
	uint32_t last;               /* where the last one begins, whose header is at m->last */
} Written;
/* The calls of movie_add() and movie_add_planes() that took a frame. Functions that write frames don't change this. */
typedef struct {
	int count;
	uint32_t asked;              /* the time that the one with the number any_frame has asked for, and those behind it that got none */
	int inside;                  /* the last one isn't done yet */
} Calls;
#endif

struct Movie {
	only_proof(uint8_t ready;)
#ifdef CLOSED_TABLES
	_Bool encoders;
#endif
	int width, height, careful;  /* as in the Image */
	/* For this format, only `png`, the output, `screen` and `seen` are used. It is there since the first frame. */
	int is_png, has_png;
	PngMovie *png;
	Settings config;
	int brief;                   /* movie_remember() makes the copy in `before` */
	size_t profile;              /* the bytes that the file needs for it later */
	int frames;                  /* written or queued */
	/* The first bytes of the output. They are there since the first frame. */
	int begun;
	uint8_t *head;
	Output out;
	only_proof(Written file; Calls calls;)
	Payload payloads[MOST_FRAMES];
	/* The header of the last frame that is written. It is in the output, and stays there. */
	uint8_t *last;
	uint32_t time;               /* of this frame */
	uint64_t most;               /* the sum of largest_frame() for those that are written. 2^30 pixels already need more than 32 bits. */
	/* If the frames are lossless: the last canvas, and the encoder */
	int remembers;
	uint32_t *before;
	int codes;
	Vp8l *vp8l;
	Buffer coded;                /* the chunk of a frame */
	Lossy lossy;                 /* opened when it is needed */
	Queued queue[VP8_QUEUE];
	int waiting;
	int longer;                  /* how often the last frame of the queue, or the one before it, got longer instead of another one */
	/* The squares of the rectangle where a lossy frame keeps what is on
	 * the screen. There are none between two frames. Without this memory,
	 * no frame does it. */
	int hides;
	Unseen *hidden;
	/* The alpha of a frame which keeps such squares, if some of its pixels are transparent */
	int shows;
	uint8_t *visible;
	/* What is on the screen: the last pictures without changes that nobody sees, and marks for what a
	 * frame changes there, see marks.h. Without this memory, a lossy frame has the exact picture. For a PNG
	 * file, this is the last canvas, if its source has no marks. */
	int leaves;
	uint32_t *screen;
	uint16_t *seen;
	int step;                    /* of waves of brightness */
	/* How often choose_quality() has looked at a canvas, and how much changed since the last time, in 64ths of the canvas */
	int looks, changed;
	/* The bytes of the first frame if it has losses, or 0, those of the later ones, and how many more these would need if all of them had
	 * losses, too */
	size_t first, later, spared;
	/* Marks for the pixels that may show a frame with losses. All others have their exact color. It's optional. */
	int mixes;
	uint16_t *mixed;
	int solid;                   /* Is all of the screen opaque? */
	int alone;                   /* the queue only has a large picture, whose colors are coded */
	/* Room for the pixels of a frame without losses. It's optional. */
	int room;
	uint32_t *pixels;
	/* The pixels that all frames together may still have more than they count for the limits */
	int spare;
	/* The last frame that has all of its pixels, in a file without losses */
	size_t whole_bytes;
	int whole_area;
	int rate;                    /* the bytes that such frames needed for 256 units of work, see row_work() */
	unsigned lost;               /* the last pictures that were larger like that */
	/* What a few squares said about the bytes of this picture with losses, or 0, and the part of such a number, in 256ths,
	 * that pictures without losses may need if nobody looks at the other way. */
	size_t squares;
	int share;
	/* The same for the usual quality, if choose_quality() found a lower one for the first picture, or 0 */
	size_t usual;
	size_t refused;              /* This picture needs more bytes than this without losses. */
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

/* In promises: any pixel of a row, and what keep_same() makes of it if all new ones are opaque, or if `some` aren't */
anything(any_pixel);
#define PIXEL_OF(n) (any_pixel < 0 || any_pixel >= (n) ? 0 : any_pixel)
#define DIFFERENT(now, old, changed, some) ((now) == (old) ? (changed) == 0 : (changed) == (now) && ((some) || (now) >> 24 == 255))

/* The same as keep_same() for the pixels from x on, of which there are at most three. Adds those that stay, and returns 0 if a new one
 * isn't opaque. Proof: unwind keep_last.0:4 */
INLINE int
keep_last(const uint32_t *src, uint32_t *dst, int x, int n, uint32_t *count)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && x >= 0 && x < n && n - x <= 3 && object(src, 4 * n) && object(dst, 4 * n) && object(count, 4))
	writes(bytes(dst + x, 4 * (n - x)), *count)
	gives(returned == 0 || returned == 1)
	gives(PIXEL_OF(n) < x || DIFFERENT(src[PIXEL_OF(n)], before(dst[PIXEL_OF(n)]), dst[PIXEL_OF(n)], !returned))
)
{
	int opaque = 1;
	_Pragma("clang loop vectorize(disable) unroll(disable)")
	for (; x < n; x++) {
		const uint32_t now = src[x];
		const int same = now == dst[x];
		opaque &= same | (now >> 24 == 255);
		*count += same & (now != 0);
		dst[x] = same ? 0 : now;
	}
	return opaque;
}

/* Clear the pixels of a row that are the same as in the last canvas, and store the others there. Returns how many of
 * those that stay aren't transparent, or -1 if a new one isn't opaque: it couldn't hide the old one. */
STEP int
keep_same(const uint32_t *src, uint32_t *dst, int n)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && object(src, 4 * n) && object(dst, 4 * n))
	writes(whole(dst))
	gives(returned >= -1 && returned <= n)
	gives(DIFFERENT(src[PIXEL_OF(n)], before(dst[PIXEL_OF(n)]), dst[PIXEL_OF(n)], returned < 0))
)
{
	const vec zero = SPLAT32(0), least = wasm_i32x4_const_splat(-0x1000000);
	vec fine = SPLAT32(-1), kept = zero;
	int x = 0;
	for (; x + 4 <= n; x += 4)
	LOOP(
		writes(x, fine, kept, whole(dst))
		keeps(x >= 0 && x % 4 == 0 && x <= n)
		keeps(PIXEL_OF(n) >= x ? dst[PIXEL_OF(n)] == entered(dst[PIXEL_OF(n)]) :
			DIFFERENT(src[PIXEL_OF(n)], entered(dst[PIXEL_OF(n)]), dst[PIXEL_OF(n)], !((const uint32_t *) &fine)[PIXEL_OF(n) % 4]))
		lessens(n - x)
	)
	{
		const vec now = wasm_v128_load(src + x), same = wasm_i32x4_eq(now, wasm_v128_load(dst + x));
		fine = wasm_v128_and(fine, wasm_v128_or(same, wasm_u32x4_ge(now, least)));
		kept = wasm_i32x4_sub(kept, wasm_v128_andnot(same, wasm_i32x4_eq(now, zero)));
		wasm_v128_store(dst + x, wasm_v128_andnot(now, same));
	}
	int opaque = wasm_i32x4_all_true(fine);
	uint32_t count = (uint32_t) wasm_i32x4_extract_lane(kept, 0) + (uint32_t) wasm_i32x4_extract_lane(kept, 1) +
		(uint32_t) wasm_i32x4_extract_lane(kept, 2) + (uint32_t) wasm_i32x4_extract_lane(kept, 3);
	if (x < n)
		opaque &= keep_last(src, dst, x, n, &count);
	return !opaque ? -1 : count < (uint32_t) n ? (int) count : n;
}

/* Animated WebP can keep a pixel by alpha-blending transparent black.
 * Use this for lossless opaque replacements. An erasure or a partial alpha
 * must be stored as it is. Build the difference in the old canvas. */
static int
blend_delta(const uint32_t *frame, uint32_t *before, int w, int h, Rect r, int eighths)
PROMISE(
	needs(CANVAS(frame, w, h) && PART_OF(r, w, h) && eighths >= 1 && eighths <= 7)
	needs(object(before, 4 * PRODUCT(h, w)))
	writes(whole(before))
)
{
	int reused = 0;
	for (int y = 0; y < r.h; y++)
	LOOP(
		writes(y, reused, whole(before))
		keeps(y >= 0 && y <= r.h && reused >= 0 && reused <= y << 14)
		lessens(r.h - y)
	)
	{
		const uint32_t at = line_start(r.y + y, h, w) + r.x;
		const int kept = keep_same(frame + at, before + at, r.w);
		if (kept < 0)
			return 0;
		reused += kept;
	}
	return reused > r.w * r.h / 8 * eighths;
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
#define WRITER(m) (object(m, sizeof(Movie)) && (m)->frames >= 0 && (m)->frames <= MOST_FRAMES && object((m)->head, HEADER) && FRAMES_RIGHT(m))
#define WRITES_FRAME(m) (m)->most, pointer((m)->last), (m)->time, (m)->first, (m)->later, (m)->spared, (m)->out, (m)->file, bytes((m)->payloads, sizeof((m)->payloads)), bytes((m)->head + 20, 1), heap
#define QUEUED(q) VP8L_SIDES((q).rect.w, (q).rect.h)

/* In promises: all frames in this output are complete. The first one follows the head, each other one the end of the one before, and nothing
 * is behind the last one. Each has the right header. That's all of what ../Spec/WebpWritten.lean needs to know about their places. */
#define COMPLETE(f) (!(f)->partly && !(f)->broken)
#define FRAMES_IN(f, o) ((f)->written >= 0 && (f)->written <= MOST_MOVIE / FRAME_HEAD && (!COMPLETE(f) || ( \
	(o)->size >= HEADER + FRAME_HEAD * (size_t) (f)->written && (o)->size <= MOST_MOVIE && ((f)->written > 0 || (o)->size == HEADER) && \
	(any_frame < 0 || any_frame >= (f)->written || (FRAME_IN(f, o) && \
		(any_frame + 1 < (f)->written ? (f)->next == (f)->ends : (f)->ends == (o)->size))))))
#define FRAME_IN(f, o) ((f)->begins >= HEADER && (f)->begins <= MOST_MOVIE && (f)->ends >= (f)->begins + FRAME_HEAD && (f)->ends <= (o)->size && \
	(any_frame > 0 || (f)->begins == HEADER) && ((uint32_t) output_place - (f)->begins >= FRAME_HEAD || (f)->rect.x < 0 || (f)->rect.y < 0 || \
		(o)->seen == WEBP_FRAME((uint32_t) output_place - (f)->begins, (f)->rect.x, (f)->rect.y, (uint32_t) (f)->rect.w, (uint32_t) (f)->rect.h, \
			(f)->duration, (f)->blend, (f)->ends - (f)->begins - FRAME_HEAD)))
/* The header of the last frame can still get another time, see show_longer(). */
#define LAST_RIGHT(m) (!COMPLETE(&(m)->file) || (m)->file.written == 0 || ((m)->last != NULL && \
	(any_frame != (m)->file.written - 1 || ((m)->time == (m)->file.duration && (m)->file.last == (m)->file.begins)) && \
	(any_frame < 0 || any_frame >= (m)->file.written - 1 || (m)->file.last >= (m)->file.ends)))
/* It is there. A loop can't say that about a pointer which it changes, so only functions do. A frame that can't be written leaves none. */
#define LAST_THERE(m) ((m)->last == NULL || object((m)->last, FRAME_HEAD))
/* In gives(): the same if some of these functions leave the last one as it was */
#define LAST_STAYS(m, size) ((m)->last == NULL || ((m)->last == before((m)->last) ? points((m)->last, before((m)->last)) : object((m)->last, size)))
#define LAST_WRITTEN(m, status) ((m)->last == NULL ? (status) != 0 : object((m)->last, FRAME_HEAD))
/* The queue has room for its frames, and for those that made another one longer. */
#define QUEUE_RIGHT(m) ((m)->waiting >= 0 && (m)->waiting <= VP8_QUEUE && (m)->longer >= 0 && (m)->longer <= VP8_QUEUE - (m)->waiting)
/* The flag for alpha is in the head if a payload has any, or if the canvas is transparent around the first frame. */
#define NEEDS_ALPHA(f, width, height) (any_frame >= 0 && any_frame < (f)->written && ((f)->alpha || (any_frame == 0 && ((f)->rect.w < (width) || (f)->rect.h < (height)))))
#define HEAD_FLAGS(m) ((m)->head[20] == ANIMATION_FLAG || (m)->head[20] == (ANIMATION_FLAG | ALPHA_FLAG))
#define FRAMES_RIGHT(m) (FRAMES_IN(&(m)->file, &(m)->out) && LAST_RIGHT(m) && HEAD_FLAGS(m) && \
	(!COMPLETE(&(m)->file) || !NEEDS_ALPHA(&(m)->file, (m)->width, (m)->height) || ((m)->head[20] & ALPHA_FLAG)))
/* There are n more than before, or a part of one if that can't be written. After that, nothing is right any more. */
#define WAS_COMPLETE(m) (!before((m)->file.partly) && !before((m)->file.broken))
#define FRAMES_MORE(m, status, n) (FRAMES_RIGHT(m) && ((status) || !WAS_COMPLETE(m) ? !COMPLETE(&(m)->file) : COMPLETE(&(m)->file) && (m)->file.written == before((m)->file.written) + (n)))

/* In promises: the frames are those of the calls, in their order. First come those that are written, then those in the queue. The last call can still
 * owe its frame, but never two of them. */
#define OWED(m) ((int64_t) (m)->calls.count - (m)->file.written - (m)->waiting)
/* m->frames counts a frame only at the end of its call. */
#define UNCOUNTED(m) ((int64_t) (m)->calls.count - (m)->frames)
#define TIME_OF(m, f, w) (any_frame < (w) ? (f)->duration : (m)->queue[any_frame - (w)].duration)
#define NUMBERS_RIGHT(m) (!COMPLETE(&(m)->file) || (UNCOUNTED(m) >= 0 && UNCOUNTED(m) <= 1 && OWED(m) >= 0 && OWED(m) <= 1 && \
	(!(m)->alone || ((m)->waiting == 1 && OWED(m) == 0 && UNCOUNTED(m) == 1)) && \
	(any_frame < 0 || any_frame >= (int64_t) (m)->file.written + (m)->waiting || (m)->calls.asked == TIME_OF(m, &(m)->file, (m)->file.written))))
/* This frame is the one that the last call owes. */
#define OWES_TIME(m, time) (!COMPLETE(&(m)->file) || (OWED(m) == 1 && UNCOUNTED(m) == 1 && (any_frame != (int64_t) (m)->calls.count - 1 || (m)->calls.asked == (time))))
#define OWES(m, q) OWES_TIME(m, (q).duration)
#define OWES_NOTHING(m) (!COMPLETE(&(m)->file) || (OWED(m) == 0 && UNCOUNTED(m) == 1))
/* No large picture waits for write_alone(). */
#define NOT_ALONE(m) (!COMPLETE(&(m)->file) || !(m)->alone)
/* Between two calls */
#define CALL_DONE(m) (!COMPLETE(&(m)->file) || (OWED(m) == 0 && UNCOUNTED(m) == 0 && !(m)->alone))
/* For functions that prepare a frame: nothing of this changes. */
#define CALL_STAYS(m) ((m)->calls.count == before((m)->calls.count) && (m)->calls.asked == before((m)->calls.asked) && (m)->calls.inside == before((m)->calls.inside) && \
	(m)->file.written == before((m)->file.written) && (m)->file.partly == before((m)->file.partly) && (m)->file.broken == before((m)->file.broken) && \
	(m)->waiting == before((m)->waiting) && (m)->alone == before((m)->alone))
/* The frame that a function writes has the next number and this time. */
#define NEXT_IS(m, index) (!COMPLETE(&(m)->file) || (index) == (m)->file.written)
#define HAS_TIME(m, q) (!COMPLETE(&(m)->file) || (m)->file.duration == (before((m)->file.written) == any_frame ? (q).duration : before((m)->file.duration)))

/* In promises: the 24 bytes in front of a payload are those that ../Spec/WebpWritten.lean asks for, in a frame whose corner isn't left of
 * the canvas or above it. The proofs look at any one of them, see output.h. */
#define FRAME_BYTES(o, q, bytes) (OUTPUT_NEXT(o) >= FRAME_HEAD || (q).rect.x < 0 || (q).rect.y < 0 || (o)->seen == \
	WEBP_FRAME(OUTPUT_NEXT(o), (q).rect.x, (q).rect.y, (q).rect.w, (q).rect.h, (q).duration, (q).blend, bytes))
/* Why a frame can't be written: there is no memory, or the careful attempt has to decide, or the file gets too large, and it would also
 * be too large if each frame had its largest size. */
#define FRAME_REFUSED(m) (heap_can_fail || care_is_needed || HEADER + (m)->most + (m)->profile > MOST_MOVIE)

/* The flags in the head only change by the one for alpha, which stays once it's there. */
#define ALPHA_STAYS(m) (m->head[20] == before(m->head[20]) || m->head[20] == (before(m->head[20]) | ALPHA_FLAG))

#define WRITTEN_AS(m, q) ((m)->file.rect.x == (q).rect.x && (m)->file.rect.y == (q).rect.y && (m)->file.rect.w == (q).rect.w && (m)->file.rect.h == (q).rect.h && \
	(m)->file.duration == (q).duration && (m)->file.blend == (q).blend)
#define FRAME_STAYS(m) ((m)->file.begins == before((m)->file.begins) && (m)->file.ends == before((m)->file.ends) && \
	(m)->file.rect.x == before((m)->file.rect.x) && (m)->file.rect.y == before((m)->file.rect.y) && (m)->file.rect.w == before((m)->file.rect.w) && \
	(m)->file.rect.h == before((m)->file.rect.h) && (m)->file.duration == before((m)->file.duration) && (m)->file.blend == before((m)->file.blend) && (m)->file.alpha == before((m)->file.alpha))

/* Start a frame whose payload has this size, and note where that begins. */
static int
start_frame(Movie *m, Queued q, size_t size, Payload *p)
PROMISE(
	needs(WRITER(m) && object(p, sizeof(Payload)) && QUEUED(q))
	writes(m->most, pointer(m->last), m->time, m->out, m->file, *p, bytes(m->head + 20, 1), heap)
	gives(returned == 0 || (returned == 413 && (heap_can_fail || (FRAME_REFUSED(m) && (uint64_t) m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE))))
	gives(returned || (OUTPUT_GROWS(&m->out, FRAME_HEAD) && FRAME_BYTES(&m->out, q, size) && SOURCE_STAYS(&m->out, FRAME_HEAD)))
	gives(returned || OUTPUT_NEXT(&m->out) < FRAME_HEAD || m->out.seen == before(m->out.seen))
	gives(returned || (p->size == size && p->start.number == m->out.size && (uint64_t) m->out.size + size + m->profile <= MOST_MOVIE))
	gives(m->file.written == before(m->file.written) && m->file.partly == 1 && m->file.broken == (before(m->file.partly) || before(m->file.broken)))
	gives(returned || (m->file.written == any_frame ? m->file.begins == before(m->out.size) && WRITTEN_AS(m, q) : FRAME_STAYS(m)))
	gives(returned || m->file.next == (m->file.written - 1 == any_frame ? before(m->out.size) : before(m->file.next)))
	gives(LAST_WRITTEN(m, returned))
	gives(returned || (m->time == q.duration && m->file.last == before(m->out.size)))
	gives(ALPHA_STAYS(m) && (returned || before(m->out.size) != HEADER || (q.rect.w >= m->width && q.rect.h >= m->height) || (m->head[20] & ALPHA_FLAG)))
)
{
	only_proof(m->file.broken = m->file.partly || m->file.broken; m->file.partly = 1;)
	m->last = NULL;
	m->most += largest_frame(q.rect.w, q.rect.h);
	if ((uint64_t) m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE) {
		/* Frames that waited for the encoder can be larger than largest_frame(). Those
		 * of a careful attempt can't. */
		if (HEADER + m->most + m->profile <= MOST_MOVIE)
			need_care();
		return 413;
	}
	/* The canvas is transparent around the first frame. Some programs only see that if the file
	 * says so. Its place is only known here, because it can be smaller without losses. */
	if (m->out.size == HEADER && (q.rect.w < m->width || q.rect.h < m->height))
		m->head[20] |= ALPHA_FLAG;
	uint8_t *const head = output_add(&m->out, FRAME_HEAD);
	if (!head)
		return 413;
	put_frame(head, q, size);
	only_proof(output_notes(&m->out, head, FRAME_HEAD);)
	m->last = head;
	m->time = q.duration;
	*p = (Payload) { .start = output_end(&m->out), .size = size };
	only_proof(
		if (m->file.written == any_frame) {
			m->file.begins = m->out.size - FRAME_HEAD;
			m->file.rect = q.rect;
			m->file.duration = q.duration;
			m->file.blend = q.blend;
		}
		if (m->file.written - 1 == any_frame)
			m->file.next = m->out.size - FRAME_HEAD;
		m->file.last = m->out.size - FRAME_HEAD;
	)
	return 0;
}

/* The payload of this frame is complete. The limits of numbers are never reached. */
static void
end_frame(Movie *m, int index, const Payload *p)
{
	if (p->alpha)
		m->head[20] |= ALPHA_FLAG;
	m->payloads[between(0, index, MOST_FRAMES - 1)] = *p;
	only_proof(
		if (m->file.written == any_frame) {
			m->file.ends = m->out.size;
			m->file.alpha = p->alpha != 0;
		}
		m->file.partly = 0;
		m->file.written += !m->file.broken;
	)
}

/* Write a frame which shows the same as an earlier one, or nothing new. */
static int
repeat_frame(Movie *m, Queued q, int index)
PROMISE(
	needs(WRITER(m) && QUEUED(q) && NEXT_IS(m, index))
	writes(WRITES_FRAME(m))
	gives(returned >= 0 && FRAMES_MORE(m, returned, 1) && (returned || HAS_TIME(m, q)))
	gives(LAST_WRITTEN(m, returned))
	gives(ALPHA_STAYS(m) && (returned || q.same != HOLD || (m->head[20] & ALPHA_FLAG)))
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

/* The bytes of the chunk without losses for a frame, or 0 if there is none. It is always inside of the others. */
static size_t
chunk_of(const Movie *m, const Queued *q)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(q, sizeof(Queued)))
	writes()
	gives(returned <= m->lossy.exact.size && (returned == 0 || q->chunk <= m->lossy.exact.size - returned))
)
{
	const size_t all = m->lossy.exact.size;
	return q->chunk <= all && q->chunk_size <= all - q->chunk ? q->chunk_size : 0;
}

/* Write a frame in the shorter way. If it has one with losses, that is this picture of the encoder. */
static int
write_lossy(Movie *m, Queued q, int index, int picture)
PROMISE(
	needs(WRITER(m) && QUEUED(q) && VP8(m->lossy.vp8) && NEXT_IS(m, index))
	needs(BUFFER(&m->lossy.alpha) && BUFFER(&m->lossy.exact))
	writes(WRITES_FRAME(m), whole(m->lossy.vp8))
	gives(returned >= 0 && FRAMES_MORE(m, returned, 1) && (returned || HAS_TIME(m, q)))
	gives(LAST_WRITTEN(m, returned))
)
{
	const Lossy *const l = &m->lossy;
	const size_t own = chunk_of(m, &q), exact = own && (q.sure || q.only || own < lossy_size(l, picture)) ? own : 0;
	const uint8_t *chunk = NULL;
	Payload p;
	if (exact) {
		chunk = l->exact.data + q.chunk;
		/* The limits of its sides are never reached. */
		q.rect = (Rect) { q.exact.x, q.exact.y, between(1, q.exact.w, MOST_SAMPLES), between(1, q.exact.h, MOST_SAMPLES) };
		q.blend = q.blends;
	}
	const int status = start_frame(m, q, exact ? exact : lossy_size(l, picture), &p);
	if (status)
		return status;
	const size_t end = m->out.size + p.size;
	if (!(exact ? output_write(&m->out, chunk, exact) : lossy_write(l, picture, &m->out)))
		return 413;
	/* The header of the frame already says how long it is. Nobody has proven yet that the encoder writes what
	 * vp8_size() counts. If it didn't, a reader would look for the next frame at the wrong place. */
	if (m->out.size != end)
		return 413;
	p.alpha = exact ? exact > 12 && chunk[12] & ALPHA_FLAG : alpha_size(l, picture) > 0;
	end_frame(m, index, &p);
	if (index) {
		const size_t other = !exact ? 0 : q.only ? q.guess : lossy_size(l, picture);
		m->later += p.size;
		m->spared += other > exact ? other - exact : 0;
	}
	else
		m->first = exact ? 0 : p.size;
	return 0;
}

/* The queue is empty again, but not the memory of the encoders. */
static void
clear_queue(Movie *m)
{
	m->lossy.count = m->lossy.alpha.size = m->lossy.exact.size = 0;
	m->waiting = m->longer = 0;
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

/* Write the frame at this place of the queue. If the encoder has a picture for it, that is this one. */
static inline int
write_queued(Movie *m, int i, int index, int picture)
{
	const Queued q = queued(m, i);
	return q.same != PICTURE || !m->lossy.open ? repeat_frame(m, q, index) : write_lossy(m, q, index, picture);
}

/* Does the encoder have a picture for this frame? */
static inline int
has_picture(const Movie *m, int i)
{
	const Queued q = queued(m, i);
	return q.same == PICTURE && !q.only;
}

/* Code the queued pictures, then write their frames in order. The first one has this number. */
static int
flush(Movie *m, int first)
PROMISE(
	needs(WRITER(m) && LAST_THERE(m) && m->waiting >= 0 && m->waiting <= VP8_QUEUE && NUMBERS_RIGHT(m) && NEXT_IS(m, first))
	needs(first >= -VP8_QUEUE && first <= MOST_FRAMES && NOT_ALONE(m))
	needs(growing(m->lossy.vp8, m->lossy.open, vp8_bytes))
	needs(BUFFER(&m->lossy.alpha)) needs(BUFFER(&m->lossy.exact))
	writes(WRITES_FRAME(m), m->waiting, m->longer, m->lossy.count, m->lossy.alpha.size, m->lossy.exact.size; m->lossy.open: whole(m->lossy.vp8))
	gives(m->waiting == 0 && m->longer == 0 && m->lossy.count == 0 && m->lossy.alpha.size == 0 && m->lossy.exact.size == 0)
	gives(returned >= 0 && FRAMES_MORE(m, returned, before(m->waiting)) && NUMBERS_RIGHT(m))
	gives(LAST_STAYS(m, FRAME_HEAD))
)
{
	const int count = m->waiting;
	int status = 0;
	if (m->lossy.open && m->lossy.count && !vp8_flush(m->lossy.vp8)) {
		/* Besides a lack of memory, a part of a picture can be too long for the format. The
		 * pixels are gone. In a careful attempt, no picture waits, so it has them. */
		need_care();
		status = 413;
	}
	if (count && !status) {
		int picture = 0;
		for (int i = 0; i < count - 1 && !status; i++)
		LOOP(
			writes(i, picture, status, WRITES_FRAME(m); m->lossy.open: whole(m->lossy.vp8))
			keeps(i >= 0 && i <= count - 1 && picture >= 0 && picture <= i && status >= 0)
			keeps(FRAMES_RIGHT(m) && ((entered(m->file.partly) || entered(m->file.broken)) ? !COMPLETE(&m->file) :
				status || (COMPLETE(&m->file) && m->file.written == entered(m->file.written) + i &&
					(any_frame < entered(m->file.written) ? m->file.duration == entered(m->file.duration) :
						any_frame >= m->file.written || m->file.duration == m->queue[any_frame - entered(m->file.written)].duration))))
			lessens(count - i)
		)
		{
			status = write_queued(m, i, first + i, picture);
			picture += has_picture(m, i);
		}
		/* The last one is on its own, because show_longer() needs its header, see LAST_THERE. */
		if (!status)
			status = write_queued(m, count - 1, first + count - 1, picture);
	}
	if (status)
		m->last = NULL;
	clear_queue(m);
	only_proof(m->file.broken |= status != 0;)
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
	needs(WRITER(m) && NUMBERS_RIGHT(m) && OWES(m, q) && m->waiting == 0)
	needs(PIXELS(pixels, stride, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m))
	gives(returned >= 0 && FRAMES_MORE(m, returned, 1))
	gives(LAST_WRITTEN(m, returned))
	gives(NUMBERS_RIGHT(m))
	gives(returned || OWES_NOTHING(m))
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

/* Whether the simple way needs less than these chunks. This happens with losses, for noise at a high quality. */
static int
too_large(Queued q, size_t size)
{
	return FRAME_HEAD + size > (size_t) largest_frame(q.rect.w, q.rect.h);
}

/* A search takes too long for each frame, unless the caller wants the smallest file. But the first one is often larger
 * than all others together. If there isn't enough memory for it, do without. And later frames don't need as much. */
static int
add_frame_chunk(Vp8l *v, const uint8_t *pixels, int stride, int w, int h, int search, Buffer *out)
PROMISE(
	ADDS_PICTURE(v, pixels, stride, w, h, out)
	gives(returned == 413 || (returned == 0 && out->size >= before(out->size) + 8 && CHUNK_FITS(out, w, h)))
)
{
	if (search) {
		const int failed = add_chunk(v, pixels, stride, w, h, 1, ANY_PICTURE, out);
		vp8l_trim(v);
		if (!failed)
			return 0;
	}
	return add_chunk(v, pixels, stride, w, h, 0, ANY_FRAME, out);
}

/* The encoder for lossless frames, and the place for its results */
#define LOSSLESS_NEEDS(m, v) VP8L_NEEDS(v) needs(BUFFER(&(m)->coded))
#define LOSSLESS_GIVES(m, v) VP8L_GIVES(v) gives(renewed((m)->coded.data, (m)->coded.room, (m)->coded.room) && \
	(m)->coded.size <= (m)->coded.room && (m)->coded.room <= MOST_BUFFER)

static int
add_lossless(Movie *m, Vp8l *v, Queued q, const uint8_t *pixels, int stride)
PROMISE(
	needs(WRITER(m) && NUMBERS_RIGHT(m) && OWES(m, q) && m->waiting == 0)
	LOSSLESS_NEEDS(m, v)
	needs(PIXELS(pixels, stride, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m), VP8L_ALL(v); IF_ANY(m->coded.data); m->coded)
	frees(v->tokens, v->scratch, v->above, v->left, m->coded.data)
	LOSSLESS_GIVES(m, v)
	gives(returned >= 0 && FRAMES_MORE(m, returned, 1))
	gives(LAST_WRITTEN(m, returned))
	gives(NUMBERS_RIGHT(m))
	gives(returned || OWES_NOTHING(m))
)
{
	const int w = q.rect.w, h = q.rect.h;
	if (q.same != PICTURE)
		return repeat_frame(m, q, m->frames);
	m->coded.size = 0;
	picture_facts(stride, w, h);
	const int search = v->effort == EFFORT_SMALL || (!m->frames && vp8l_repeats((const uint32_t *) pixels, stride / 4, w, h));
	if (add_frame_chunk(v, pixels, stride, w, h, search, &m->coded)) {
		free(m->coded.data);
		m->coded = (Buffer) { 0 };
		return add_plain(m, q, pixels, stride);
	}
	/* This is never larger than largest_frame(), see CHUNK_FITS. */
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
	WIDE_LOOP
	for (int i = 0; i < all; i++)
	LOOP(writes(i, visible) keeps(i >= 0 && i <= all && visible >= 0 && visible <= i) lessens(all - i))
		visible += (hidden[i] & UNSEEN_ALL) != UNSEEN_ALL;
	return 256 * visible;
}

/* The memory for a large picture is only bounded at the start of the queue.
 * Smaller ones together stay below a similar limit. */
enum { SYMBOLS = 1 << 19 };
/* Chunks without losses in the queue aren't written before they take so many bytes. */
enum { MOST_WAITING = 1 << 18 };

/* In promises: the encoders of lossy frames are there, and the queue */
#define LOSSY_OPEN(m) \
	needs(WRITER(m) && LAST_THERE(m) && NUMBERS_RIGHT(m) && QUEUE_RIGHT(m) && (m)->lossy.open && LOSSY_COUNT(&(m)->lossy)) \
	needs(VP8((m)->lossy.vp8)) VP8L_NEEDS((m)->lossy.vp8l) \
	needs(growing((m)->lossy.plane, (m)->lossy.room, (m)->lossy.room)) needs(BUFFER(&(m)->lossy.alpha)) needs(BUFFER(&(m)->lossy.exact))
#define LOSSY_STAYS(m) VP8L_GIVES((m)->lossy.vp8l) \
	gives(LOSSY_COUNT(&(m)->lossy) && QUEUE_RIGHT(m) && FRAMES_RIGHT(m) && NUMBERS_RIGHT(m)) gives(LAST_STAYS(m, FRAME_HEAD)) \
	gives(WAS_COMPLETE(m) || !COMPLETE(&(m)->file)) \
	gives(renewed((m)->lossy.plane, (m)->lossy.room, (m)->lossy.room)) gives(BUFFER_THEN(&(m)->lossy.alpha)) gives((m)->lossy.exact.size <= (m)->lossy.exact.room)
#define WRITES_LOSSY(m) (m)->lossy.opaque, pointer((m)->lossy.plane), (m)->lossy.room, (m)->lossy.alpha, (m)->lossy.count, (m)->lossy.symbols, (m)->lossy.exact.size, \
	bytes((m)->lossy.ends, sizeof((m)->lossy.ends)), whole((m)->lossy.vp8), VP8L_ALL((m)->lossy.vp8l); \
	IF_ANY((m)->lossy.plane); IF_ANY((m)->lossy.alpha.data)
#define FREES_LOSSY(m) (m)->lossy.vp8l->tokens, (m)->lossy.vp8l->scratch, (m)->lossy.vp8l->above, (m)->lossy.vp8l->left, \
	(m)->lossy.plane, (m)->lossy.alpha.data

/* Is there no room in the queue for another picture with so many pixels, or for one without any? A frame that got longer counts like another
 * one, because it was one before version 0.14.0: so the same pictures are coded together, and they look the same. */
static int
queue_full(const Movie *m, size_t area)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->waiting >= 0 && m->longer >= 0 && m->longer <= VP8_QUEUE - m->waiting && (!m->lossy.count || VP8(m->lossy.vp8)))
	writes()
	gives(returned || (m->waiting + m->longer < VP8_QUEUE && m->lossy.count != VP8_QUEUE))
)
{
	return m->waiting + m->longer == VP8_QUEUE || m->lossy.count == VP8_QUEUE || m->lossy.exact.size > MOST_WAITING ||
		(m->lossy.count && vp8_symbols(m->lossy.vp8) + area > SYMBOLS);
}

/* Make room in the queue for a picture with so many pixels, or none. */
static int
queue_room(Movie *m, size_t area, int alone)
PROMISE(
	needs(WRITER(m) && LAST_THERE(m) && NUMBERS_RIGHT(m) && (!COMPLETE(&m->file) || (OWED(m) == 1 && UNCOUNTED(m) == 1)) && QUEUE_RIGHT(m) && m->lossy.open && LOSSY_COUNT(&m->lossy))
	needs(VP8(m->lossy.vp8))
	needs(BUFFER(&m->lossy.alpha)) needs(BUFFER(&m->lossy.exact))
	writes(WRITES_FRAME(m), m->waiting, m->longer, m->lossy.count, m->lossy.alpha.size, m->lossy.exact.size, whole(m->lossy.vp8))
	gives(LAST_STAYS(m, FRAME_HEAD))
	gives(QUEUE_RIGHT(m) && m->longer < VP8_QUEUE - m->waiting && m->lossy.count >= 0 && m->lossy.count < VP8_QUEUE && m->lossy.alpha.size <= m->lossy.alpha.room && m->lossy.exact.size <= m->lossy.exact.room)
	gives(returned >= 0 && FRAMES_RIGHT(m) && NUMBERS_RIGHT(m) && (!alone || m->waiting == 0) && (WAS_COMPLETE(m) || !COMPLETE(&m->file)) && (returned || !COMPLETE(&m->file) || OWED(m) == 1))
)
{
	/* A picture is never without its frame. */
	return alone || queue_full(m, area) ? flush(m, m->frames - m->waiting) : 0;
}

/* Queue the frame, or write it if it's alone. */
static int
finish_frame(Movie *m, Queued q, int alone)
PROMISE(
	needs(WRITER(m) && NUMBERS_RIGHT(m) && OWES(m, q) && (!alone || m->waiting == 0) && QUEUED(q) && LAST_THERE(m) && QUEUE_RIGHT(m) && m->longer < VP8_QUEUE - m->waiting && m->lossy.open && LOSSY_COUNT(&m->lossy))
	needs(VP8(m->lossy.vp8))
	needs(BUFFER(&m->lossy.alpha)) needs(BUFFER(&m->lossy.exact))
	writes(WRITES_FRAME(m), m->waiting, m->longer, m->lossy.count, m->lossy.alpha.size, m->lossy.exact.size, bytes(m->queue, sizeof(m->queue)), whole(m->lossy.vp8))
	gives(LAST_STAYS(m, FRAME_HEAD))
	gives(QUEUE_RIGHT(m) && m->lossy.count >= 0 && m->lossy.count <= VP8_QUEUE && m->lossy.alpha.size <= m->lossy.alpha.room && m->lossy.exact.size <= m->lossy.exact.room)
	gives(returned >= 0 && FRAMES_RIGHT(m) && NUMBERS_RIGHT(m) && (returned || OWES_NOTHING(m)))
	gives(alone ? m->waiting == 0 : !returned && m->waiting == before(m->waiting) + 1)
	gives(WAS_COMPLETE(m) || !COMPLETE(&m->file))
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
 * is the alpha of the frame. A large one stays in the queue until write_alone(), because it can still be
 * smaller without losses. Proof: parts 2 */
static int
add_pixels(Movie *m, Queued q, const uint8_t *pixels, int stride, const Unseen *hidden, uint8_t *visible)
PROMISE(
	LOSSY_OPEN(m)
	needs(OWES(m, q) && (!m->careful || m->waiting == 0))
	needs(QUEUED(q) && (q.same != PICTURE || PIXELS(pixels, stride, q.rect.w, q.rect.h)))
	needs(q.same != PICTURE || UNSEEN_MAP(hidden, q.rect.w, q.rect.h))
	needs(q.same != PICTURE || missing(visible) || object(visible, PRODUCT(q.rect.h, q.rect.w)))
	writes(WRITES_FRAME(m), m->waiting, m->longer, m->alone, bytes(m->queue, sizeof(m->queue)), WRITES_LOSSY(m); q.same == PICTURE && visible != NULL: whole(visible))
	frees(FREES_LOSSY(m))
	LOSSY_STAYS(m)
	gives(returned == TOO_LARGE ? m->waiting == 0 && OWES(m, q) : returned || OWES_NOTHING(m))
	gives(!m->careful || m->waiting == 0)
)
{
	const int w = q.rect.w, h = q.rect.h, picture = q.same == PICTURE;
	const size_t area = !picture ? 0 : hidden ? visible_area(hidden, w, h) : product(h, w);
	const int alone = area > SYMBOLS || m->careful;
	int status = queue_room(m, area, alone);
	if (status)
		return status;
	/* If the queue is empty now, a chunk that was there before is gone. */
	q.chunk_size = chunk_of(m, &q);
	if (picture) {
		Lossy *const l = &m->lossy;
		/* The encoder still knows those of the pictures before, if they are written already. */
		const size_t before = l->count ? vp8_symbols(l->vp8) : 0;
		if (visible) {
			picture_facts(stride, w, h);
			status = vp8_add(l->vp8, pixels, stride, w, h, visible, 1) ? 0 : 413;
		}
		else
			status = lossy_add(l, pixels, stride, w, h, hidden, 1);
		if (!status)
			status = lossy_alpha(l, visible ? NULL : hidden, visible, w, h, 0);
		l->symbols = vp8_symbols(l->vp8) - before;
		/* This one can need too much memory. Its pixels are still there. */
		if (alone && (status || !vp8_flush(m->lossy.vp8) || too_large(q, lossy_size(&m->lossy, 0))))
			return TOO_LARGE;
	}
	if (!status)
		status = finish_frame(m, q, m->careful);
	m->alone = !status && alone && !m->careful;
	return status;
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
	needs(OWES(m, q) && (!m->careful || m->waiting == 0))
	needs(QUEUED(q) && (q.same != PICTURE || CANVAS_PLANES(p, q.rect.w, q.rect.h)))
	needs(q.same != PICTURE || UNSEEN_MAP(hidden, q.rect.w, q.rect.h))
	writes(WRITES_FRAME(m), m->waiting, m->longer, bytes(m->queue, sizeof(m->queue)), WRITES_LOSSY(m))
	frees(FREES_LOSSY(m))
	LOSSY_STAYS(m)
	gives(returned || OWES_NOTHING(m))
	gives(!m->careful || m->waiting == 0)
)
{
	const int w = q.rect.w, h = q.rect.h, picture = q.same == PICTURE;
	const size_t area = !picture ? 0 : hidden ? visible_area(hidden, w, h) : product(h, w);
	const int alone = area > SYMBOLS || m->careful;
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

/* The most pixels of a rectangle without losses in a lossy file */
enum { LEAST_SHARE = 80, MOST_SHARE = 170, MOST_EXACT = 1 << 19, MOST_WORK = 8 * MOST_EXACT, WHOLE_WORK = 1 << 26, LEAST_RATE = 32, START_RATE = 77, MOST_LOST = 8 };
#define ROOM(m) ((m)->room >= 0 && (m)->room <= MOST_EXACT && ((m)->room == 0 || ((m)->rate >= LEAST_RATE && (m)->rate <= 256 && (m)->share >= LEAST_SHARE && (m)->share <= MOST_SHARE)) && growing((m)->pixels, (m)->room, 4 * (m)->room))

/* In promises: byte i of what is in front of the first frame, without a profile. The proofs look at the one at output_place, see output.h. */
#define HEAD_BYTE(i, size, flags, w, h, loops) ((i) < 30 ? WEBP_CANVAS(i, size, flags, w, h) : WEBP_PLAYS((i) - 30, 0u, loops))
/* The head is right for a file without frames. Only the flag for alpha can be there already. */
#define HEAD_RIGHT(m) ((uint32_t) output_place >= HEADER || output_place == 20 || (m)->head[output_place] == HEAD_BYTE((uint32_t) output_place, HEADER, 0u, (m)->width, (m)->height, 0u))

/* In promises: what is true between two calls. All buffers belong to the
 * movie. say is needs or gives. */
#define MOVIE_SIZES(m) (VP8L_SIDES((m)->width, (m)->height) && (m)->frames >= 0 && (m)->frames <= MOST_FRAMES && \
	QUEUE_RIGHT(m) && SLOTS_OF(m) && ONE_OR_NONE((m)->begun) && ONE_OR_NONE((m)->remembers) && \
	ONE_OR_NONE((m)->codes) && ONE_OR_NONE((m)->hides) && ONE_OR_NONE((m)->shows) && ONE_OR_NONE((m)->leaves) && ONE_OR_NONE((m)->mixes) && ((m)->leaves || !(m)->mixes) && ONE_OR_NONE((m)->has_png) && \
	(!(m)->begun || !(m)->config.lossless || ((m)->codes && (m)->waiting == 0)) && (!(m)->careful || (m)->waiting == 0) && \
	((m)->begun ? !(m)->is_png : (m)->waiting == 0) && (m)->step >= 0 && (m)->step <= 1000 && \
	(m)->looks >= 0 && (m)->looks <= MOST_LOOKS && (m)->changed >= 0 && (m)->changed <= MOST_CHANGED)
/* After so many looks, the quality of an animation stays. */
enum { MOST_LOOKS = 12, LOOK_AGAIN = 13, MOST_CHANGED = LOOK_AGAIN << MOST_LOOKS };
#define ONE_OR_NONE(flag) ((flag) == 0 || (flag) == 1)
#define VISIBLE_SIZE(m) PRODUCT((m)->height, (m)->width)
#define SCREEN_BYTES(m) (4 * PRODUCT((m)->height, (m)->width))
#define SEEN_BYTES(m) (2 * PRODUCT((m)->height, MARK_WORDS((m)->width)) + 2)
#define SCREEN_BLOCKS(say, m) say(growing((m)->screen, (m)->leaves, SCREEN_BYTES(m))) \
	say(growing((m)->seen, (m)->leaves, SEEN_BYTES(m)))
#define MOVIE_STATE(say, m, running) say(MOVIE_SIZES(m)) say(growing((m)->head, (m)->begun, HEADER)) \
	say(!(m)->begun || (HEAD_RIGHT(m) && HEAD_FLAGS(m))) \
	say((m)->begun ? FRAMES_RIGHT(m) && LAST_THERE(m) && NUMBERS_RIGHT(m) && (running || CALL_DONE(m)) : (m)->last == NULL && ((m)->is_png || (m)->out.size == 0)) \
	say(!!(m)->calls.inside == running) \
	say(growing((m)->before, (m)->remembers, 4 * PRODUCT((m)->height, (m)->width))) \
	say(growing((m)->vp8l, (m)->codes, sizeof(Vp8l))) VP8L_STATE(say, (m)->codes, (m)->vp8l) \
	say(BUFFER(&(m)->coded)) LOSSY_STATE(say, &(m)->lossy) \
	say(growing((m)->hidden, (m)->hides, MASK_SIZE(m))) \
	say(growing((m)->visible, (m)->shows, VISIBLE_SIZE(m))) \
	SCREEN_BLOCKS(say, m) \
	say(growing((m)->mixed, (m)->mixes, 2 * PRODUCT((m)->height, MARK_WORDS((m)->width)) + 2)) \
	say(ROOM(m)) \
	say((m)->spare >= 0 && (m)->spare <= MOST_FRAME_RESULTS) \
	say(growing((m)->saved, (m)->slots, PRODUCT((m)->slots, SLOT_BYTES((m)->width, (m)->height)))) \
	say(growing((m)->png, (m)->has_png, png_movie_bytes)) \
	say(!(m)->has_png || PNG_CHECKED((m)->png))

/* For open_movie() and check_movie(): is one of the calls that ask for a frame running? The functions in such a call have to know that it is, from their
 * own needs(). All others begin and end between two calls. */
enum { BETWEEN_CALLS, IN_CALL };

/* The checked flag records whether a call is running as well. Every step
 * has the full state on entry and proves it again on exit. Only functions
 * that hand the movie from one step to another see just the flag. */
#define AND_MOVIE(condition) && (condition)
/* update_screen() can lend the movie its own screen in img->frame and
 * its own marks. In a PNG animation the marks may come from png_marks().
 * The steps accept these addresses as well as blocks from the caller. */
#define LENT(m, w, h) ((m)->leaves && (m)->width == (w) && (m)->height == (h))
#ifdef CLOSED_TABLES
#define ENTER_MOVIE(m, when) needs((m)->ready == 1 + (when) && CLOSED((m)->ready, 1 MOVIE_STATE(AND_MOVIE, m, when)))
#define INSIDE_MOVIE(...)
#define SHOW_CANVAS MOVIE_CANVAS
#define MOVIE_PIXELS(m, img) FRAME(img)
#define MOVIE_MARKS(m, p, w, h) CANVAS_MARKS(p, w, h)
#else
#define ENTER_MOVIE(m, when) needs((m)->ready == 1 + (when)) MOVIE_STATE(needs, m, when)
#define INSIDE_MOVIE(...) __VA_ARGS__
#define SHOW_CANVAS
#define MOVIE_PIXELS(m, img) ((LENT(m, (img)->width, (img)->height) && RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) <= 1 << 26 && \
	points((img)->frame, (uint8_t *) (m)->screen)) || FRAME(img))
#define MOVIE_MARKS(m, p, w, h) ((LENT(m, w, h) && PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && points(p, (m)->seen)) || CANVAS_MARKS(p, w, h))
#endif
#define RETURN_MOVIE(m, when) writes((m)->ready) gives((m)->ready == 1 + (when))
#define NEXT_MOVIE(m, when) ENTER_MOVIE(m, when) RETURN_MOVIE(m, when)

#ifdef CBMC
/* Only the writer can reach these buffers. Free also accepts a null movie. */
#define WHEN_MOVIE(condition) needs(m == NULL || (condition))
#define BETWEEN_MOVIE MOVIE_STATE(WHEN_MOVIE, m, BETWEEN_CALLS)
/* Two steps lend their caller the screen or the marks. These blocks are
 * visible even when the rest of the state passes under its flag alone. */
#define MOVIE_CANVAS needs(VP8L_SIDES(m->width, m->height) && ONE_OR_NONE(m->leaves)) SCREEN_BLOCKS(needs, m)
#define CHANGE_CANVAS writes(IF_ANY(m->screen); IF_ANY(m->seen))
#define FINISH_MOVIE needs(VP8L_SIDES(m->width, m->height))
#define BORROW_SCREEN (before(m->leaves) && before(m->width) == img->width && before(m->height) == img->height && points(returned, before(m->screen)))
#define DISCARD_MOVIE \
	writes(m != NULL && m->has_png: whole(m->png); m != NULL && m->codes: whole(m->vp8l); m != NULL && m->lossy.open: whole(m->lossy.vp8), whole(m->lossy.vp8l)) \
	frees(m != NULL: m->png, m->vp8l, m->coded.data, m->before, m->saved, m->hidden, m->visible, m->screen, m->seen, m->mixed, m->pixels; \
		m != NULL && m->codes: FREE_LOSSLESS(m->vp8l); m != NULL && m->lossy.open: FREE_ENCODERS(m))
#define FREE_LOSSLESS(v) (v)->tokens, (v)->scratch, (v)->above, (v)->left
#define FREE_ENCODERS(m) (m)->lossy.vp8, (m)->lossy.vp8l, (m)->lossy.exact.data, FREES_LOSSY(m)
#define CLOSE_ENCODERS(m) writes((m)->lossy.open: whole((m)->lossy.vp8), whole((m)->lossy.vp8l)) frees((m)->lossy.open: FREE_ENCODERS(m))
#define WRITE_CODED(v) writes(bytes(m->head + 20, 1), VP8L_ALL(v); IF_ANY(m->coded.data)) frees(FREE_LOSSLESS(v), m->coded.data)
#define WRITE_SCRATCH(v) writes((v) != NULL: whole(v); (v) != NULL && (v)->tokens != NULL: whole((v)->tokens); \
	(v) != NULL && (v)->scratch != NULL: whole((v)->scratch); (v) != NULL && (v)->above != NULL: whole((v)->above); (v) != NULL && (v)->left != NULL: whole((v)->left))
#define WRITE_EXACT(m) WRITE_SCRATCH((m)->lossy.vp8l) writes(IF_ANY((m)->pixels); IF_ANY((m)->lossy.exact.data)) \
	frees((m)->lossy.open: FREE_LOSSLESS((m)->lossy.vp8l), (m)->lossy.exact.data)
#define FEED_ENCODERS(m) WRITE_SCRATCH((m)->lossy.vp8l) writes(IF_ANY((m)->lossy.vp8); IF_ANY((m)->lossy.plane); IF_ANY((m)->lossy.alpha.data)) \
	frees((m)->lossy.open: FREE_ENCODERS(m))
#define REMEMBER_MOVIE writes(IF_ANY(m->before))
#define FLUSH_MOVIE writes(m->begun: bytes(m->head + 20, 1); m->lossy.open: whole(m->lossy.vp8))
#include "webp-movie.h"
#endif

static inline void
open_movie(int running, Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)) && (running == BETWEEN_CALLS || running == IN_CALL))
	MOVIE_STATE(needs, m, running)
	writes(m->ready)
	gives(m->ready == 0)
)
{
	(void) running, (void) m;
	only_proof(m->ready = 0;)
}

static inline void
check_movie(int running, Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)) && (running == BETWEEN_CALLS || running == IN_CALL))
	MOVIE_STATE(needs, m, running)
	RETURN_MOVIE(m, running)
)
{
	(void) running, (void) m;
	only_proof(m->ready = 1 + running;)
	only_proof(__CPROVER_assert(MOVIE_BETWEEN_CALLS(m) == (running == BETWEEN_CALLS), "a caller sees the checked byte of the movie");)
}

#ifdef CBMC
/* The frame that this call asks for is due until it is written or queued. */
static inline void
call_begins(Movie *m, unsigned duration)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->waiting >= 0 && m->waiting <= VP8_QUEUE && m->frames >= 0 && !m->calls.inside && NUMBERS_RIGHT(m) && CALL_DONE(m) && m->frames < MOST_FRAMES)
	ENTER_MOVIE(m, BETWEEN_CALLS) RETURN_MOVIE(m, IN_CALL)
	writes(m->calls.count, m->calls.asked, m->calls.inside)
	gives(m->calls.inside == 1 && NUMBERS_RIGHT(m) && OWES_TIME(m, duration))
)
{
	if (COMPLETE(&m->file)) {
		if (m->calls.count == any_frame)
			m->calls.asked = duration;
		m->calls.count++;
	}
	m->calls.inside = 1;
	check_movie(IN_CALL, m);
}

/* A failed call need not have written a frame. */
static inline void
call_status(Movie *m, int status)
PROMISE(
	needs(object(m, sizeof(Movie)))
	NEXT_MOVIE(m, IN_CALL)
	writes(m->file.broken)
	gives(m->file.broken == (before(m->file.broken) | (status != 0)))
)
{
	open_movie(IN_CALL, m);
	m->file.broken |= status != 0;
	check_movie(IN_CALL, m);
}

static inline void
call_ends(Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)) && CALL_DONE(m))
	ENTER_MOVIE(m, IN_CALL) RETURN_MOVIE(m, BETWEEN_CALLS)
	writes(m->calls.inside)
	gives(m->calls.inside == 0)
)
{
	m->calls.inside = 0;
	check_movie(BETWEEN_CALLS, m);
}
#endif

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
movie_new(const Image *img, const Settings *config)
{
	Movie *const m = calloc(1, planned_constant(sizeof(*m), PLAN_MOVIE));
	if (!m)
		return NULL;
	m->width = img->width;
	m->height = img->height;
	m->careful = img->careful;
	m->config = *config;
	m->is_png = img->target == PNG_OUT;
	/* The cache is optional. */
	const uint32_t slot = slot_bytes(m->width, m->height);
	const int slots = m->is_png ? 0 : slots_of(slot);
	if (slots)
		m->saved = malloc(slot_start(slots - 1, slots, slot) + slot);
	m->slots = m->saved ? slots : 0;
	check_movie(BETWEEN_CALLS, m);
	return m;
}

/* Proof: separate */
void
movie_free(Movie *m)
{
	if (!m)
		return;
	open_movie(BETWEEN_CALLS, m);
	/* An app without the writer for PNG files doesn't have this function. */
	if (m->png)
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
	free(m->mixed);
	free(m->pixels);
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
	gives(OUTPUT_STAYS(&m->out))
)
{
	size_t most = m->careful ? MOST_MOVIE : HEADER, room;
	while (!output_room(&m->out, most, USUAL_ROOM, &room) && most > HEADER)
	LOOP(writes(most, room, m->out, heap) keeps(most <= MOST_MOVIE && m->out.size == entered(m->out.size) && m->out.seen == entered(m->out.seen) && m->out.source == entered(m->out.source)) lessens(most))
		most /= 2;
}

/* Start with an empty screen. Without the memory for it, frames only get larger. */
static void
remember_screen(Movie *m)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(m->width, m->height) && m->leaves == 0 && m->mixes == 0)
	writes(m->leaves, m->mixes, m->step, pointer(m->screen), pointer(m->seen), pointer(m->mixed), heap)
	gives(ONE_OR_NONE(m->leaves) && ONE_OR_NONE(m->mixes) && (m->leaves || !m->mixes) && m->step >= 0 && m->step <= 1000)
	gives(growing(m->screen, m->leaves, 4 * PRODUCT(m->height, m->width)))
	gives(growing(m->seen, m->leaves, 2 * PRODUCT(m->height, MARK_WORDS(m->width)) + 2))
	gives(growing(m->mixed, m->mixes, 2 * PRODUCT(m->height, MARK_WORDS(m->width)) + 2))
)
{
	const int w = m->width, h = m->height;
	m->step = vp8_step(m->config.quality);
	m->screen = calloc(product(h, w), 4);
	m->seen = calloc(product(h, MARK_WORDS(w)) + 1, sizeof(*m->seen));
	m->leaves = m->screen && m->seen;
	if (m->leaves) {
		m->mixed = calloc(product(h, MARK_WORDS(w)) + 1, sizeof(*m->mixed));
		m->mixes = m->mixed != NULL;
		return;
	}
	free(m->screen);
	free(m->seen);
	m->screen = NULL;
	m->seen = NULL;
	m->mixed = NULL;
}

/* How long to look at each frame. More time also takes more memory, which a careful attempt may not have. */
static enum Effort
frame_effort(const Movie *m)
PROMISE(needs(object(m, sizeof(Movie))) writes())
{
	return m->careful && m->config.effort == EFFORT_SMALL ? EFFORT_BALANCED : m->config.effort;
}

/* What the first frame decides. Returns an HTTP status, or 0. */
static int
begin(Movie *m, const Image *img)
{
	const int w = m->width, h = m->height;
	const uint32_t size = picture_size(w, h);
	/* At a high quality, no frame has losses if the first one has few colors. The estimate in code_exact()
	 * isn't right for noise from a few colors, and it can't be tried on a large canvas. */
	prepare_encoding(img, &m->config);
	if (m->config.lossless) {
		if (!m->brief) {
			m->before = calloc(size, 1);
			m->remembers = m->before != NULL;
		}
		/* The quick way for frames has nothing to leave out. */
		m->vp8l = vp8l_new(!img->lossless, frame_effort(m) == EFFORT_SMALL ? EFFORT_SMALL : EFFORT_BALANCED);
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
	/* The background is transparent, also if that of the source has a color. Then a viewer that
	 * starts with it shows the right canvas around a first frame which is smaller. */
	put32(put_head(head + 12 + 8 + VP8X_CHUNK_SIZE, "ANIM", ANIM_CHUNK_SIZE), 0);
	put16(head + HEADER - 2, 0);
	m->head = head;
	/* If there are only planes, no frame can be compared with the screen, or be without losses. */
	if (img->frame && !m->config.lossless && !m->careful) {
		if (!m->leaves)
			remember_screen(m);
		const int most = 16 * MARK_WORDS(w) * h;
		m->room = most < MOST_EXACT ? most : MOST_EXACT;
		m->pixels = malloc(4 * m->room);
		m->room = m->pixels ? m->room : 0;
		m->rate = START_RATE;
		m->share = MOST_SHARE;
	}
	m->spare = MOST_FRAME_RESULTS;
	m->begun = 1;
	/* If this isn't the first file of the movie, the proofs say nothing about it. */
	only_proof(const int broken = m->frames || m->waiting || m->alone; m->file = (Written) { .broken = broken }; m->calls = (Calls) { .inside = m->calls.inside };)
	return 0;
}

int
movie_remember(Movie *m, const Image *img)
{
	m->brief = m->careful;
	if (!m->brief || !m->frames || !m->config.lossless)
		return 1;
	open_movie(BETWEEN_CALLS, m);
	if (img->width == m->width && img->height == m->height) {
		const uint32_t size = picture_size(m->width, m->height);
		exchanged(m->width, m->height);
		if (!m->remembers)
			m->before = malloc(size);
		m->remembers = m->before != NULL;
		if (m->remembers)
			memcpy(m->before, img->frame, size);
	}
	check_movie(BETWEEN_CALLS, m);
	return m->remembers;
}

/* In promises: the movie has the size of this picture, and it has begun. */
#define STARTED(m, img) ((m)->begun && (!(m)->config.lossless || (m)->codes) && (m)->width == (img)->width && (m)->height == (img)->height && (m)->frames < MOST_FRAMES)

/* Prepare for one more frame. */
static int
prepare_frame(Movie *m, const Image *img)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && (img->frame == NULL || FRAME(img)))
	NEXT_MOVIE(m, BETWEEN_CALLS) SHOW_CANVAS
	writes(whole(m), heap)
	gives(m->width == before(m->width) && m->height == before(m->height) && ONE_OR_NONE(m->leaves))
	gives(before(m->leaves) ? m->leaves && stayed(m->screen) : growing(m->screen, m->leaves, SCREEN_BYTES(m)))
	gives(before(m->leaves) ? m->leaves && stayed(m->seen) : growing(m->seen, m->leaves, SEEN_BYTES(m)))
	gives(returned || (STARTED(m, img) && m->frames >= 0 && m->waiting >= 0 && m->waiting <= VP8_QUEUE && !m->calls.inside && NUMBERS_RIGHT(m) && CALL_DONE(m)))
)
{
	open_movie(BETWEEN_CALLS, m);
	int status = 0;
	if (m->is_png || img->width != m->width || img->height != m->height)
		status = 500;
	else if (m->frames == MOST_FRAMES)
		status = 413;
	else if (!m->begun)
		status = begin(m, img);
	m->profile = img->profile.size ? chunk_size(img->profile.size) : 0;
	check_movie(BETWEEN_CALLS, m);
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

/* U and V of a pixel, in levels */
typedef struct {
	int u, v;
} Tint;
static inline Tint
tint_of(const uint8_t *pixel)
{
	const int blue = pixel[0], green = pixel[1], red = pixel[2];
	return (Tint) { (112 * blue - 74 * green - 38 * red) / 256, (112 * red - 94 * green - 18 * blue) / 256 };
}

/* Behind an edge, a decoder has a quarter of the color from the other side. So nobody sees a difference of the
 * colors up to the step for waves of brightness: a quarter of it is also what a pixel may differ by, see slack_of(). */
static inline int
far_tints(Tint a, Tint b, int step)
{
	return abs(a.u - b.u) > step || abs(a.v - b.v) > step;
}

/* Can somebody see a difference between the colors of visible pixels? `step` is zero to compare all bytes. For planes, whose
 * bytes are colors of groups, it's IN_PLANES(step). */
#define IN_PLANES(step) (-1 - (step))
static inline int
edge_change(const uint8_t *a, int distance, int n, int step)
PROMISE(needs(n >= 1 && n <= 1 << 15 && distance >= n && distance <= 1 << 16 && object(a, distance + n)) writes())
{
	const uint8_t *const b = a + distance;
	if (!step)
		return memcmp(a, b, n);
	if (step > 0) {
		if (!memcmp(a, b, n))
			return 0;
		for (int i = 0; i + 4 <= n; i += 4)
		COUNTS(i, n)
			if (a[i + 3] && b[i + 3] && far_tints(tint_of(a + i), tint_of(b + i), step))
				return 1;
		return 0;
	}
	for (int i = 0; i < n; i++)
	COUNTS(i, n)
		if (abs(a[i] - b[i]) > IN_PLANES(step))
			return 1;
	return 0;
}

/* Is a pair of pixels like the next one? */
static inline int
is_repeated(const uint8_t *pair)
PROMISE(needs(object(pair, 16)) writes())
{
	uint64_t both[2];
	memcpy(both, pair, 16);
	return both[0] == both[1];
}

/* At a cut, the decoder repeats the last color instead of taking the one
 * across the cut. Is there a difference, even at a corner? Columns here
 * are bytes: one per color in a plane, eight per pair of BGRA pixels. */
static int
cuts_color(const uint8_t *p, int stride, int w, int h, Rect r, int step)
PROMISE(
	needs(w >= 1 && w <= stride && stride <= 1 << 15 && h >= 1 && h <= MOST_SAMPLES && PART_OF(r, w, h))
	needs(PRODUCT(h - 1, stride) <= 1 << 28 && object(p, PRODUCT(h - 1, stride) + w))
	writes()
)
{
	const int dx = step < 0 ? 1 : 8, dy = step < 0 ? 1 : 2, right = r.x + r.w, bottom = r.y + r.h;
	if (!r.x && !r.y && right == w && bottom == h)
		return 0;
	/* There can be half a pair at the end of a side. */
	if (r.w < dx || r.h < dy || (r.x && r.x < dx) || (r.y && r.y < dy) ||
		(right < w && w - right < dx) || (bottom < h && h - bottom < dy))
		return 1;
	for (int i = 0; i < dy; i++)
	COUNTS(i, dy)
	{
		if (r.y && edge_change(p + lines_start(r.y - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, step))
			return 1;
		if (bottom < h && edge_change(p + lines_start(bottom - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, step))
			return 1;
	}
	if (r.x || right < w) {
		const int end = bottom < h ? bottom + dy : h;
		for (int y = r.y ? r.y - dy : 0; y < end; y++)
		COUNTS(y, end)
		{
			const uint8_t *const row = p + row_offset(y, h, stride);
			/* Most pairs of pixels are the same. */
			const int before = r.x && (step < 0 || !is_repeated(row + r.x - 8)), behind = right < w && (step < 0 || !is_repeated(row + right - 8));
			if ((before && edge_change(row + r.x - dx, dx, dx, step)) || (behind && edge_change(row + right - dx, dx, dx, step)))
				return 1;
		}
	}
	return 0;
}

/* The colors of the visible pixels between two corners, each as much as it's seen, and the sum of their alpha. What is
 * outside of the canvas doesn't count. */
#define TINT_SUM(s, pixels) ((s).alpha >= 0 && (s).alpha <= 255 * (pixels) && (s).u >= -65280 * (pixels) && (s).u <= 65280 * (pixels) && \
	(s).v >= -65280 * (pixels) && (s).v <= 65280 * (pixels))
typedef struct {
	int u, v, alpha;
} TintSum;
static TintSum
sum_tints(const uint8_t *p, int w, int h, int left, int top, int right, int bottom)
PROMISE(
	needs(CANVAS(p, w, h) && left >= -1 && left < w && top >= -1 && top < h)
	needs(right > left && right <= left + 4 && bottom > top && bottom <= top + 4)
	writes()
	gives(TINT_SUM(returned, 16))
)
{
	const int first = larger(0, left), last = right < w ? right : w, start = larger(0, top), end = bottom < h ? bottom : h;
	TintSum sum = { 0, 0, 0 };
	for (int y = start; y < end; y++)
	LOOP(writes(y, sum) keeps(y >= start && y <= end && TINT_SUM(sum, 4 * (y - start))) lessens(end - y))
	{
		const uint8_t *const row = p + 4 * line_start(y, h, w);
		for (int x = first; x < last; x++)
		LOOP(writes(x, sum) keeps(x >= first && x <= last && TINT_SUM(sum, 4 * (y - start) + x - first)) lessens(last - x))
		{
			const int alpha = row[4 * x + 3];
			if (!alpha)
				continue;
			const Tint t = tint_of(row + 4 * x);
			sum = (TintSum) { sum.u + alpha * t.u, sum.v + alpha * t.v, sum.alpha + alpha };
		}
	}
	return sum;
}

static inline TintSum
both_sums(TintSum a, TintSum b)
{
	return (TintSum) { a.u + b.u, a.v + b.v, a.alpha + b.alpha };
}

static inline int
far_sums(TintSum a, TintSum b, int step)
PROMISE(needs(TINT_SUM(a, 32) && TINT_SUM(b, 32) && step >= 0 && step <= 1000) writes())
{
	/* No mean is outside of these limits anyway. */
	return a.alpha && b.alpha && far_tints((Tint) { between(-256, a.u / a.alpha, 256), between(-256, a.v / a.alpha, 256) },
		(Tint) { between(-256, b.u / b.alpha, 256), between(-256, b.v / b.alpha, 256) }, step);
}

/* Is some pixel of a small rectangle visible? */
static inline int
some_visible(const uint8_t *p, int stride, int w, int h)
PROMISE(needs(PIXELS(p, stride, w, h) && w <= 6 && h <= 6) writes())
{
	unsigned alpha = 0;
	for (int y = 0; y < h; y++)
	COUNTS(y, h, alpha)
	{
		const uint8_t *const row = p + row_offset(y, h, stride);
		WIDE_LOOP
		for (int x = 0; x < w; x++)
		COUNTS(x, w, alpha)
			alpha |= row[4 * x + 3];
	}
	return alpha != 0;
}

/* Can pixels around a group show more of its color than its own four? Then it has the color of all 16, see FAINT. */
static int
is_faint(const uint8_t *p, int w, int h, int x, int y)
PROMISE(needs(CANVAS(p, w, h) && x >= 0 && x < w && y >= 0 && y < h) writes())
{
	const int right = x + 1 < w ? 1 : 0;
	int most = 0;
	for (int i = y; i <= y + 1 && i < h; i++)
	COUNTS(i, h, most)
	{
		const uint8_t *const row = p + 4 * (line_start(i, h, w) + x);
		most = larger(most, larger(row[3], row[4 * right + 3]));
	}
	return most < FAINT;
}

/* A cut through the canvas goes between two groups, the first one at x,y. If one of them has a transparent pixel: does
 * a decoder mix other colors at the cut? It takes the last color again instead of the next one. And an empty or faint group can
 * have the color of the pixels around it, which are only those on its side then. */
static int
parts_groups(const uint8_t *p, int w, int h, int x, int y, int across, int step)
PROMISE(
	needs(CANVAS(p, w, h) && ONE_OR_NONE(across) && step >= 0 && step <= 1000)
	needs(x >= 0 && x < (across ? w - 2 : w) && y >= 0 && y < (across ? h : h - 2))
	writes()
)
{
	const int left = larger(0, x - 1), top = larger(0, y - 1), right = between(1, x + (across ? 5 : 3), w), bottom = between(1, y + (across ? 3 : 5), h);
	const Rect groups = { x, y, between(1, across ? 4 : 2, w - x), between(1, across ? 2 : 4, h - y) }, around = { left, top, right - left, bottom - top };
	if (!some_visible(p + 4 * part_start(around, w, h), 4 * w, around.w, around.h) || is_opaque(p + 4 * part_start(groups, w, h), 4 * w, groups.w, groups.h))
		return 0;
	const int cx = across ? x + 2 : x, cy = across ? y : y + 2;
	TintSum first = sum_tints(p, w, h, x, y, x + 2, y + 2), second = sum_tints(p, w, h, cx, cy, cx + 2, cy + 2);
	TintSum whole_first = first, whole_second = second;
	const TintSum own_first = first, own_second = second;
	if (is_faint(p, w, h, x, y)) {
		first = sum_tints(p, w, h, x - 1, y - 1, across ? cx : x + 3, across ? y + 3 : cy);
		whole_first = both_sums(first, across ? sum_tints(p, w, h, cx, y - 1, cx + 1, y + 3) : sum_tints(p, w, h, x - 1, cy, x + 3, cy + 1));
	}
	if (is_faint(p, w, h, cx, cy)) {
		second = across ? sum_tints(p, w, h, cx, y - 1, cx + 3, y + 3) : sum_tints(p, w, h, x - 1, cy, x + 3, cy + 3);
		whole_second = both_sums(second, across ? sum_tints(p, w, h, cx - 1, y - 1, cx, y + 3) : sum_tints(p, w, h, x - 1, cy - 1, x + 3, cy));
	}
	return far_sums(whole_first, whole_second, step) || far_sums(whole_first, first, step) || far_sums(whole_second, second, step) ||
		far_sums(own_first, first, step) || far_sums(own_second, second, step);
}

/* Does an edge of a rectangle cut colors of groups with transparent pixels? The groups beyond its corners count as well. */
enum { LEFT, RIGHT, TOP, BOTTOM };
static int
cuts_groups(const uint8_t *p, int w, int h, Rect r, int side, int step)
PROMISE(
	needs(CANVAS(p, w, h) && PART_OF(r, w, h) && step >= 0 && step <= 1000 && side >= LEFT && side <= BOTTOM)
	needs(side == LEFT ? r.x > 1 : side == RIGHT ? r.w > 1 && r.x + r.w < w : side == TOP ? r.y > 1 : r.h > 1 && r.y + r.h < h)
	writes()
)
{
	const int across = side <= RIGHT, cut = side == LEFT ? r.x : side == RIGHT ? r.x + r.w : side == TOP ? r.y : r.y + r.h;
	const int start = larger(0, (across ? r.y : r.x) - 2), end = across ? between(1, r.y + r.h + 2, h) : between(1, r.x + r.w + 2, w);
	for (int i = start; i < end; i += 2)
	COUNTS(i, end + 1)
		if (parts_groups(p, w, h, across ? cut - 2 : i, across ? i : cut - 2, across, step))
			return 1;
	return 0;
}

static int
cuts_pixels(const uint8_t *p, int w, int h, Rect r, int clear, int step)
PROMISE(
	needs(CANVAS(p, w, h) && EVEN_PART(r, w, h) && step >= 0 && step <= 1000)
	writes()
)
{
	if (r.w == w && r.h == h)
		return 0;
	(void) part_start((Rect) { 0, 0, w, h }, w, h);
	const Rect bytes = { 4 * r.x, r.y, 4 * r.w, r.h };
	if (r.w < 2 || r.h < 2 || cuts_color(p, 4 * w, 4 * w, h, bytes, step))
		return 1;
	const int right = r.x + r.w, bottom = r.y + r.h;
	return clear && (
		(r.x && cuts_groups(p, w, h, r, LEFT, step)) || (right < w && cuts_groups(p, w, h, r, RIGHT, step)) ||
		(r.y && cuts_groups(p, w, h, r, TOP, step)) || (bottom < h && cuts_groups(p, w, h, r, BOTTOM, step)));
}

/* Does the edge of a rectangle on this side cut colors that belong together? */
static int
side_cuts(const uint8_t *p, int w, int h, Rect r, int side, int step)
PROMISE(
	needs(CANVAS(p, w, h) && EVEN_PART(r, w, h) && step >= 0 && step <= 1000 && side >= LEFT && side <= BOTTOM)
	needs(side == LEFT ? r.x > 0 : side == RIGHT ? r.x + r.w < w : side == TOP ? r.y > 0 : r.y + r.h < h)
	writes()
)
{
	const int right = r.x + r.w, bottom = r.y + r.h;
	/* Only what is next to this edge counts. The part of the canvas has two more pixels at its ends. */
	const int x = larger(0, r.x - 2), y = larger(0, r.y - 2), columns = between(1, right + 2, w) - x, rows = between(1, bottom + 2, h) - y;
	const Rect bytes = side == LEFT ? (Rect) { 4 * r.x, 0, 4 * (w - r.x), rows } : side == RIGHT ? (Rect) { 0, 0, 4 * right, rows }
		: side == TOP ? (Rect) { 0, r.y, 4 * columns, h - r.y } : (Rect) { 0, 0, 4 * columns, bottom };
	const int across = side <= RIGHT;
	const uint8_t *const part = p + 4 * part_start(across ? (Rect) { 0, y, w, rows } : (Rect) { x, 0, columns, h }, w, h);
	if (cuts_color(part, 4 * w, across ? 4 * w : 4 * columns, across ? rows : h, bytes, step))
		return 1;
	/* A rectangle with half a group ends where the canvas does. */
	return (side == RIGHT && r.w < 2) || (side == BOTTOM && r.h < 2) || cuts_groups(p, w, h, r, side, step);
}

/* Does this edge go through the squares of a lossy source? Their corner is that of `squares`, if it isn't empty. Only the
 * left and the upper edge matter, because the squares of the result begin there. */
static inline int
splits_squares(Rect r, int side, Rect squares)
{
	return rect_empty(squares) ? 0 : side == LEFT ? (r.x - squares.x) & 2 : side == TOP ? (r.y - squares.y) & 2 : 0;
}
/* In promises: the canvas ends at this edge, or it's between the squares. */
#define LEFT_FITS(r, squares) ((r).x == 0 || (squares).w <= 0 || (squares).h <= 0 || (((r).x - (squares).x) & 2) == 0)
#define TOP_FITS(r, squares) ((r).y == 0 || (squares).w <= 0 || (squares).h <= 0 || (((r).y - (squares).y) & 2) == 0)
#define ON_SQUARES(r, squares) (LEFT_FITS(r, squares) && TOP_FITS(r, squares))

/* Move the corner of a rectangle to the squares of a lossy source, where the canvas has room. A lossy frame has
 * squares of the same size. If they lie elsewhere, the small steps between those of the source cost as much as details. */
static Rect
onto_squares(Rect r, int w, int h, Rect squares)
PROMISE(
	needs(VP8L_SIDES(w, h) && EVEN_PART(r, w, h) && IN_CANVAS(squares, w, h))
	writes()
	gives(EVEN_PART(returned, w, h) && ON_SQUARES(returned, squares))
	gives(returned.x <= r.x && returned.x + returned.w == r.x + r.w && returned.y <= r.y && returned.y + returned.h == r.y + r.h)
)
{
	const int x = r.x ? splits_squares(r, LEFT, squares) : 0, y = r.y ? splits_squares(r, TOP, squares) : 0;
	return (Rect) { r.x - x, r.y - y, r.w + x, r.h + y };
}

/* Move the edges of a rectangle outwards until they don't cut colors, nor split the squares of a lossy source. It takes
 * at most four looks along an edge to add two rows or columns, so the work is in proportion to the result. */
static Rect
uncut(const uint8_t *p, int w, int h, Rect r, int step, Rect squares)
PROMISE(
	needs(CANVAS(p, w, h) && EVEN_PART(r, w, h) && IN_CANVAS(squares, w, h) && step >= 0 && step <= 1000)
	writes()
	gives(EVEN_PART(returned, w, h) && ON_SQUARES(returned, squares))
)
{
	for (int clean = 0, side = LEFT; clean < 4; side = (side + 1) & 3)
	LOOP(
		writes(clean, side, r)
		keeps(clean >= 0 && clean <= 4 && side >= LEFT && side <= BOTTOM && EVEN_PART(r, w, h))
		/* The last `clean` sides stay where they are. */
		keeps(((side + 3 - LEFT) & 3) >= clean || LEFT_FITS(r, squares))
		keeps(((side + 3 - TOP) & 3) >= clean || TOP_FITS(r, squares))
		lessens(5 * (w - r.w + h - r.h) + 4 - clean)
	)
	{
		const int left = r.x, top = r.y, right = r.x + r.w, bottom = r.y + r.h;
		const int ends = side == LEFT ? !left : side == RIGHT ? right == w : side == TOP ? !top : bottom == h;
		if (ends || !(splits_squares(r, side, squares) || side_cuts(p, w, h, r, side, step))) {
			clean++;
			continue;
		}
		clean = 0;
		if (side == LEFT)
			r = (Rect) { left - 2, top, r.w + 2, r.h };
		else if (side == RIGHT)
			r.w = between(1, r.w + 2, w - left);
		else if (side == TOP)
			r = (Rect) { left, top - 2, r.w, r.h + 2 };
		else
			r.h = between(1, r.h + 2, h - top);
		side = (side + 3) & 3; /* Go on with the same one. */
	}
	return r;
}

/* Give the decoder the real neighbors, but leave the outermost pixels
 * on the screen. The mask paints whole 4 x 4 squares, starting at x,y. */
static Rect
with_border(Rect r, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && EVEN_PART(r, w, h))
	writes()
	gives(EVEN_PART(returned, w, h) && (returned.x == 0 || returned.x == r.x - 4) && (returned.y == 0 || returned.y == r.y - 4))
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
		if (m->solid || is_opaque(frame + 4 * part_start(r, w, h), 4 * w, r.w, r.h))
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

/* ---- Frames without losses between lossy ones ---- */

/* In promises: columns with whole words of marks, and rows of a canvas */
#define MARKED_PART(r, w, h) ((r).x >= 0 && (r).x < (w) && (r).x % 16 == 0 && (r).w >= 16 && (r).w % 16 == 0 && \
	(r).w <= 16 * MARK_WORDS(w) - (r).x && (r).y >= 0 && (r).h >= 1 && (r).h <= (h) && (r).y <= (h) - (r).h)

/* How many pixels marked_part() has */
#define MARKED_AREA(r) PRODUCT((r).h + ((r).y & 1), (((r).x + (r).w + 15) & ~15) - ((r).x & ~15))

/* The words with marks for a rectangle. Its rows begin with an even one, as those of a frame. */
static Rect
marked_part(Rect r, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h) && PART_OF(r, w, h))
	writes()
	gives(MARKED_PART(returned, w, h) && returned.y == (r.y & ~1) && returned.h == r.h + (r.y & 1))
	gives(returned.x <= r.x && returned.x + returned.w >= r.x + r.w && returned.x == (r.x & ~15) && returned.w == ((r.x + r.w + 15) & ~15) - (r.x & ~15))
)
{
	const int x = r.x & ~15, y = r.y & ~1;
	(void) w, (void) h;
	return (Rect) { x, y, ((r.x + r.w + 15) & ~15) - x, r.y + r.h - y };
}

/* A bit for each of 16 pixels that isn't like the one in `b` */
INLINE unsigned
unlike(const vec a[4], const vec b[4])
{
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(wasm_i32x4_ne(a[0], b[0]), wasm_i32x4_ne(a[1], b[1])),
		wasm_i16x8_narrow_i32x4(wasm_i32x4_ne(a[2], b[2]), wasm_i32x4_ne(a[3], b[3]))));
}

/* Which of 16 pixels aren't like the one to their left? `last` ends with the one before them. */
INLINE unsigned
edges_of(vec last, const vec p[4])
{
	const vec left[4] = { wasm_i32x4_shuffle(last, p[0], 3, 4, 5, 6), wasm_i32x4_shuffle(p[0], p[1], 3, 4, 5, 6),
		wasm_i32x4_shuffle(p[1], p[2], 3, 4, 5, 6), wasm_i32x4_shuffle(p[2], p[3], 3, 4, 5, 6) };
	return unlike(p, left);
}

/* In promises: a word of marks for a row of w pixels */
#define WORD_OF(word, w) ((w) >= 1 && (w) <= MOST_SAMPLES && (word) >= 0 && (word) < MARK_WORDS(w))

/* The 16 pixels of a word. There are zeros behind the end of the row. */
INLINE void
load_word(const uint32_t *row, int w, int word, vec out[4])
PROMISE(
	needs(WORD_OF(word, w) && object(row, 4 * w) && object(out, 4 * sizeof(vec)))
	writes(whole(out))
)
{
	uint32_t some[16] = { 0 };
	const int n = w - 16 * word;
	if (n < 16)
		memcpy(some, row + 16 * word, 4 * (n & 15));
	const uint32_t *const from = n < 16 ? some : row + 16 * word;
	for (int i = 0; i < 4; i++)
		out[i] = wasm_v128_load(from + 4 * i);
}

/* The marks in a word. Without `line`, all pixels of the row have them. */
static inline unsigned
marks_in(const uint16_t *line, int w, int word)
PROMISE(
	needs(WORD_OF(word, w) && (missing(line) || object(line, 2 * MARK_WORDS(w))))
	writes()
	gives(returned <= 0xffff)
)
{
	const int n = w - 16 * word;
	return (line ? line[word] : 0xffff) & (n < 16 ? (1u << n) - 1 : 0xffff);
}

/* How much work it is to store the pixels with marks of a row, if the others are transparent: one for each pixel that
 * isn't like the one to its left, and five if it isn't like the one above either. If `above` is 1, the row above comes
 * first in `rows` and `lines`. Otherwise, nothing is above. */
STEP int
row_work(const uint32_t *rows, const uint16_t *lines, int above, int w, int start, int end)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && start >= 0 && start <= end && end <= MARK_WORDS(w))
	needs((above == 0 || above == 1) && object(rows, 4 * (above + 1) * w) && (missing(lines) || object(lines, 2 * (above + 1) * MARK_WORDS(w))))
	writes()
	gives(returned >= 0 && returned <= 80 * (end - start))
)
{
	const uint32_t *const row = rows + above * w;
	const uint16_t *const line = lines ? lines + above * MARK_WORDS(w) : NULL;
	unsigned before = 0;                 /* the marks of the last word */
	vec last = SPLAT32(0);
	int work = 0;
	for (int word = start; word < end; word++)
	LOOP(writes(word, work, before, last) keeps(word >= start && word <= end && work >= 0 && work <= 80 * (word - start) && before <= 0xffff) lessens(end - word))
	{
		const unsigned marks = marks_in(line, w, word), left = (marks << 1 | before >> 15) & 0xffff;
		before = marks;
		if (!(marks | left))
			continue;
		vec p[4], q[4];
		load_word(row, w, word, p);
		load_word(rows, w, word, q);
		const unsigned upper = above ? marks_in(lines, w, word) : 0;
		const unsigned edges = (marks ^ left) | (marks & edges_of(last, p));
		work += __builtin_popcount(edges) + 4 * __builtin_popcount(edges & ((marks ^ upper) | (marks & unlike(p, q))));
		last = p[3];
	}
	return work;
}

/* The same for all rows of a part, from `first` on. Every fourth row stands for the others in a large one, unless
 * they all have to count (`each`). Returns -1 if it's more than `most`. */
static int
work_of(const uint32_t *frame, int w, int h, Rect r, int first, const uint16_t *marks, int each, int most)
PROMISE(
	needs(CANVAS(frame, w, h) && MARKED_PART(r, w, h) && (missing(marks) || MARKED(marks, w, h)) && first >= r.y && first <= r.y + 1)
	needs(most >= 0 && most <= WHOLE_WORK)
	writes()
	gives(returned >= -1 && returned <= most)
)
{
	const int words = MARK_WORDS(w), start = r.x >> 4, end = start + (r.w >> 4), step = !each && r.h >= 32 ? 4 : 1;
	int work = 0;
	/* The first row costs more than others, so it doesn't stand for them. */
	for (int y = first + (step > 1); y < r.y + r.h; y += step)
	LOOP(writes(y, work) keeps(y >= first && y <= r.y + r.h + 4 && work >= 0 && work <= most / step) lessens(r.y + r.h + 4 - y))
	{
		const int above = y > first;
		const uint32_t *const rows = frame + lines_start(y - above, above + 1, h, w);
		work += row_work(rows, marks ? marks + lines_start(y - above, above + 1, h, words) : NULL, above, w, start, end);
		if (work > most / step)
			return -1;
	}
	return step * work;
}

/* Is a frame with 256 colors or more smaller if it only has the difference to the last canvas? With all of its pixels,
 * it would need about `expected` bytes. Transparent pixels are one color more, so there is no palette any more. They also
 * spoil what the encoder can guess from the pixels around. So each unit of work may need 3 / 2 of the bytes that it needs
 * in the whole frame, or of START_RATE / 256 if that is more. */
static int
less_work(const uint32_t *frame, const uint32_t *difference, int w, int h, Rect changed, uint32_t expected)
PROMISE(
	needs(CANVAS(frame, w, h) && CANVAS(difference, w, h) && PART_OF(changed, w, h) && expected <= MOST_BUFFER)
	writes()
)
{
	const Rect r = marked_part(changed, w, h);
	const int all = work_of(frame, w, h, r, r.y, NULL, 1, WHOLE_WORK);
	if (all <= 0)
		return 0;
	const uint32_t least = (uint32_t) ((uint64_t) all * START_RATE / 256), bytes = expected > least ? expected : least;
	const uint64_t most = (uint64_t) all * expected * 2 / (3 * (uint64_t) bytes + 1);
	return work_of(difference, w, h, r, r.y, NULL, 1, most < WHOLE_WORK ? (int) most : WHOLE_WORK) >= 0;
}

/* What a frame with all pixels of this part would need, if they are like those of the last one */
static uint32_t
expected_bytes(const Movie *m, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(r.w, r.h))
	writes()
	gives(returned <= MOST_BUFFER)
)
{
	/* A chunk begins with about 40 bytes that don't depend on the pixels. */
	if (m->whole_area <= 0 || m->whole_bytes <= 40 || m->whole_bytes > MOST_BUFFER)
		return 0;
	const uint64_t bytes = (uint64_t) (m->whole_bytes - 40) * product(r.h, r.w) / (unsigned) m->whole_area;
	return bytes < MOST_BUFFER ? (uint32_t) bytes : MOST_BUFFER;
}

/* Store 16 pixels, but zeros for those without a mark and those with less alpha than in `least`. The bits that the
 * others have in common stay in `common`. */
INLINE void
store_marked(uint32_t *out, const vec p[4], unsigned marks, vec least, vec *common)
PROMISE(
	needs(object(out, 64) && object(p, 4 * sizeof(vec)) && object(common, sizeof(vec)))
	writes(whole(out), *common)
)
{
	const vec bits[4] = { wasm_i32x4_const(1, 2, 4, 8), wasm_i32x4_const(16, 32, 64, 128), wasm_i32x4_const(256, 512, 1024, 2048), wasm_i32x4_const(4096, 8192, 16384, 32768) };
	for (int i = 0; i < 4; i++) {
		const vec none = wasm_i32x4_eq(wasm_v128_and(wasm_i32x4_splat(marks), bits[i]), SPLAT32(0));
		*common = wasm_v128_and(*common, wasm_v128_or(p[i], none));
		wasm_v128_store(out + 4 * i, wasm_v128_andnot(wasm_v128_and(p[i], wasm_u32x4_gt(p[i], least)), none));
	}
}

/* Copy the pixels of a part that have marks, or all of them if there are none. The others get transparent, and so does
 * what is above `first`, whose marks are unknown. Returns 0 if a pixel with a mark isn't opaque. */
STEP int
copy_changed(const uint32_t *frame, int w, int h, Rect r, int first, const uint16_t *marks, uint32_t *out)
PROMISE(
	needs(CANVAS(frame, w, h) && MARKED_PART(r, w, h) && (missing(marks) || MARKED(marks, w, h)))
	needs(PRODUCT(r.h, r.w) <= MOST_EXACT && object(out, 4 * PRODUCT(r.h, r.w)))
	writes(whole(out))
)
{
	const int words = MARK_WORDS(w), start = r.x >> 4, end = start + (r.w >> 4);
	const vec least = marks ? SPLAT32(0) : SPLAT32(0xffffff); /* Transparent pixels have no color. */
	for (int y = 0; y < r.h; y++)
	LOOP(writes(y, whole(out)) keeps(y >= 0 && y <= r.h) lessens(r.h - y))
	{
		const uint32_t *const row = frame + line_start(r.y + y, h, w);
		const uint16_t *const line = marks ? marks + line_start(r.y + y, h, words) : NULL;
		uint32_t *const to = out + line_start(y, r.h, r.w);
		vec common = SPLAT32(-1);        /* the bits that all pixels with a mark have */
		for (int word = start; word < end; word++)
		LOOP(writes(word, common, whole(out)) keeps(word >= start && word <= end) lessens(end - word))
		{
			uint32_t *const now = to + 16 * (word - start);
			const unsigned some = r.y + y < first ? 0 : marks_in(line, w, word);
			if (!some) {
				memset(now, 0, 64);
				continue;
			}
			vec p[4];
			load_word(row, w, word, p);
			store_marked(now, p, some, least, &common);
		}
		if (marks && !wasm_i32x4_all_true(wasm_u32x4_gt(common, SPLAT32(0xfeffffff))))
			return 0;
	}
	return 1;
}

/* Copy a part if it isn't more than `most` work to store it. Returns the work, or else -1. */
static int
take_part(const uint32_t *frame, int w, int h, Rect r, int first, const uint16_t *marks, int most, uint32_t *out)
PROMISE(
	needs(CANVAS(frame, w, h) && MARKED_PART(r, w, h) && (missing(marks) || MARKED(marks, w, h)) && first >= r.y && first <= r.y + 1)
	needs(most >= 0 && most <= MOST_WORK && PRODUCT(r.h, r.w) <= MOST_EXACT && object(out, 4 * PRODUCT(r.h, r.w)))
	writes(whole(out))
	gives(returned >= -1 && returned <= most)
)
{
	const int work = work_of(frame, w, h, r, first, marks, 0, most);
	return work >= 0 && copy_changed(frame, w, h, r, first, marks, out) ? work : -1;
}

/* Which way the last picture goes: nobody knows yet, or only its pixels with marks, or a whole rectangle, without losses */
enum { UNKNOWN_WAY, EXACT_MARKS, EXACT_PART };
#define A_WAY(way, marks) ((way) >= UNKNOWN_WAY && (way) <= EXACT_PART && ((way) != EXACT_MARKS || (marks) != NULL))

/* A lossy frame has whole squares of 4 × 4 pixels. If only a few pixels change, these alone often need
 * fewer bytes without losses. So code a frame of the queue like that, if an estimate says that it may need less
 * than `guess` bytes. Without marks, this is the first frame, and everything has changed. Returns the size of the
 * chunk, or 0 if there is none. */
static size_t
code_exact(Movie *m, const uint32_t *frame, Rect changed, const uint16_t *marks, int clear, size_t guess, Queued *q)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->lossy.open && object(q, sizeof(Queued)) && SLOTS_OF(m) && m->room >= 1 && ROOM(m))
	VP8L_NEEDS(m->lossy.vp8l)
	needs(BUFFER(&m->lossy.exact) && CANVAS(frame, m->width, m->height) && PART_OF(changed, m->width, m->height) && MARKED_AREA(changed) <= (uint32_t) m->room)
	needs(missing(marks) || MARKED(marks, m->width, m->height))
	writes(heap, m->rate, q->exact, q->blends, q->chunk, q->chunk_size, m->lossy.exact, whole(m->pixels), VP8L_ALL(m->lossy.vp8l); IF_ANY(m->lossy.exact.data))
	frees(m->lossy.vp8l->tokens, m->lossy.vp8l->scratch, m->lossy.vp8l->above, m->lossy.vp8l->left, m->lossy.exact.data)
	VP8L_GIVES(m->lossy.vp8l)
	gives(BUFFER_THEN(&m->lossy.exact) && m->rate >= LEAST_RATE && m->rate <= 256)
	gives(returned == 0 || (returned == q->chunk_size && q->chunk + q->chunk_size == m->lossy.exact.size && (!q->blends || marks != NULL)))
)
{
	Lossy *const l = &m->lossy;
	const int w = m->width, h = m->height;
	const Rect r = marked_part(changed, w, h);
	const int lossy = guess < MOST_WORK ? (int) guess : MOST_WORK;
	picture_facts(4 * w, w, h);
	const int few = !marks && palette_count((const uint8_t *) frame, w, h, 4 * w, 64, 0) <= 64;
	const int most = few ? MOST_WORK : between(0, 256 * lossy / m->rate, MOST_WORK);
	int blends = marks != NULL, work = take_part(frame, w, h, r, changed.y, marks, most, m->pixels);
	/* Holes between the pixels with marks can break the patterns of a drawing. Then the whole rectangle needs fewer bytes. And if pixels
	 * become transparent, only the whole rectangle can bring that to the screen. */
	const int whole = work > 0 && blends ? work_of(frame, w, h, r, r.y, NULL, 0, work > most / 5 * 4 ? most : work * 5 / 4) : -1;
	if (whole >= 0 || (work < 0 && blends && clear)) {
		blends = 0;
		work = take_part(frame, w, h, r, r.y, NULL, most, m->pixels);
	}
	if (work < 0)
		return 0;
	const Rect frame_part = { changed.x & ~1, r.y, changed.x + changed.w - (changed.x & ~1), r.h };
	const uint32_t start = part_start((Rect) { frame_part.x - r.x, 0, frame_part.w, r.h }, r.w, r.h);
	const size_t old = l->exact.size;
	if (add_chunk(l->vp8l, (const uint8_t *) (m->pixels + start), 4 * r.w, frame_part.w, r.h, 0, work * 2 / 7, &l->exact))
		return 0;
	const size_t size = l->exact.size - old, rate = size > 75 ? (size - 75) * 256 / (work + 1) : 0;
	/* Each chunk needs about 75 bytes that don't depend on the work, and a small one says little about larger ones. */
	const int told = rate < LEAST_RATE ? LEAST_RATE : rate < 256 ? (int) rate : 256;
	m->rate += (told - m->rate) * (size < 512 ? (int) size : 512) / 1024;
	q->exact = frame_part;
	q->blends = blends;
	q->chunk = old;
	q->chunk_size = size;
	return size;
}

/* If a frame only has pixels without losses, it's transparent where nothing changes this time. So no later one can repeat it. */
static void
forget_recent(Movie *m)
PROMISE(needs(object(m, sizeof(Movie)) && SLOTS_OF(m)) writes(bytes(m->recent, sizeof(m->recent))))
{
	if (m->slots)
		m->recent[m->next ? m->next - 1 : m->slots - 1].w = 0;
}

/* The encoders of lossy frames. Returns an HTTP status, or 0. */
static int
open_encoders(Movie *m)
{
	return m->lossy.open ? 0 : lossy_open(&m->lossy, &m->config, 0, 0);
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
	int clear;                   /* some of its pixels aren't opaque */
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
pick_pixels(Movie *m, const Image *img, const uint16_t *marks, Rect squares, Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(IN_CANVAS(squares, img->width, img->height))
	needs(STARTED(m, img) && m->calls.inside && PART_OF(p->q.rect, img->width, img->height))
	NEXT_MOVIE(m, IN_CALL)
	needs(MOVIE_PIXELS(m, img))
	needs(marks == NULL || MOVIE_MARKS(m, marks, img->width, img->height))
	INSIDE_MOVIE(writes(IF_ANY(m->hidden); IF_ANY(m->visible); IF_ANY(m->saved); IF_ANY(m->before)))
	writes(whole(m), p->q.rect, p->q.blend, p->q.same, p->from, p->hides, p->exact, p->clear, heap)
	gives(STARTED(m, img) && PICKED(m, p))
	gives(m->config.lossless || p->exact || ON_SQUARES(p->q.rect, squares))
	gives(CALL_STAYS(m) && m->frames == before(m->frames))
)
{
	const int w = img->width, h = img->height, first = !m->frames;
	const Rect changed = p->q.rect;
	Rect r = changed;
	open_movie(IN_CALL, m);
	exchanged(w, h);
	p->from = ALL_PIXELS;
	p->hides = 0;
	p->exact = p->clear = 0;
	if (m->config.lossless)
		r = even_corner(r);
	else {
		/* Marks for the screen are also where a changed color reaches. */
		int reach = m->leaves ? 0 : 2;
		const int step = m->leaves ? m->step : 0;
		r = whole_pairs(changed, w, h, reach);
		/* Groups without any visible pixel get their color from the
		 * next groups, so a change can reach one pair farther. */
		if ((r.w < w || r.h < h || marks) && !m->solid && !is_opaque(img->frame + 4 * part_start(r, w, h), 4 * w, r.w, r.h)) {
			p->clear = 1;
			reach += 2;
			r = whole_pairs(changed, w, h, reach);
		}
		r = onto_squares(r, w, h, squares);
		const int border = !first && cuts_pixels(img->frame, w, h, r, p->clear, step);
		const Rect whole = r;
		if (border)
			r = with_border(r, w, h);
		if (!first && m->hides && (marks || border)) {
			const int kept = keep_unchanged(m, img, r, changed, marks, reach, border);
			p->hides = kept != KEEPS_NOTHING;
			p->from = kept == KEEPS_VISIBLE ? VISIBLE_ONLY : ALL_PIXELS;
		}
		if (border && !p->hides) {
			/* The colors at the edges of a lossy rectangle would mix with others, so it gets larger. For the
			 * limits, a frame counts with what it changes and with 1 / 16 of the canvas, see frame-sum.h. If
			 * all frames together would need twice what an animation can have, it's stored without losses
			 * instead. */
			r = uncut(img->frame, w, h, whole, step, squares);
			smaller_part(changed, w, h);
			smaller_part(r, w, h);
			const int area = product(r.h, r.w), counted = product(changed.h, changed.w) + product(h, w) / 16;
			const int more = larger(0, area - counted);
			p->exact = more > m->spare;
			if (p->exact)
				r = even_corner(changed);
			else
				m->spare -= more;
		}
	}
	p->q.rect = r;
	if (!first && m->config.lossless && m->remembers) {
		const uint32_t *const now = (const uint32_t *) img->frame;
		/* It stops counting at 256. After resizing, there is usually no palette to lose. */
		const int many = !img->resized && palette_count((const uint8_t *) (now + part_start(r, w, h)), r.w, r.h, 4 * w, 255, 0) == 256;
		if (blend_delta(now, m->before, w, h, r, many ? 3 : 1) && (!many || less_work(now, m->before, w, h, r, expected_bytes(m, r))))
			p->from = DIFFERENCE;
	}
	p->q.blend = p->hides || p->from != ALL_PIXELS;
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	(void) product(0, 0);
	const Shown s = { .areas = { { pixels, stride, 4 * r.w, r.h } } };
	/* An earlier frame with the same pixels could have losses. */
	p->q.same = p->exact ? PICTURE : find_repeated(m, &s, r);
	check_movie(IN_CALL, m);
}

/* The step after start_lossy() also knows whether it opened the encoders.
 * The dispatcher only passes that fact to one of the two writers. */
#define ENCODERS_OPEN(m) CLOSED((m)->encoders, (m)->lossy.open)
/* In promises: what the functions that write a frame, or queue it, have in common */
#define ADDS_PICKED(m, img, p) \
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked))) \
	needs(STARTED(m, img) && PICKED(m, p) && m->calls.inside && OWES(m, (p)->q)) \
	NEXT_MOVIE(m, IN_CALL) \
	needs(MOVIE_PIXELS(m, img)) \
	writes(whole(m), heap ALSO((m)->encoders)) \
	gives(STARTED(m, img) && PICKED(m, p) && m->calls.inside)

static int
add_picked_lossless(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	INSIDE_MOVIE(WRITE_CODED(m->vp8l))
	needs(m->config.lossless && m->codes)
	gives(returned || OWES_NOTHING(m))
)
{
	open_movie(IN_CALL, m);
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	const int status = add_lossless(m, m->vp8l, p->q, pixels, stride);
	if (!status && p->from == ALL_PIXELS && p->q.same == PICTURE) {
		m->whole_bytes = m->coded.size;
		m->whole_area = product(p->q.rect.h, p->q.rect.w);
	}
	check_movie(IN_CALL, m);
	return status;
}

/* A picture without losses behind those in the queue */
static int
add_behind_queue(Movie *m, Queued q, const uint8_t *pixels, int stride)
PROMISE(
	LOSSY_OPEN(m)
	needs(OWES(m, q))
	needs(QUEUED(q) && PIXELS(pixels, stride, q.rect.w, q.rect.h))
	needs(BUFFER(&m->coded))
	writes(WRITES_FRAME(m), m->waiting, m->longer, m->lossy.count, m->lossy.alpha.size, m->lossy.exact.size, whole(m->lossy.vp8), VP8L_ALL(m->lossy.vp8l); IF_ANY(m->coded.data); m->coded)
	frees(m->lossy.vp8l->tokens, m->lossy.vp8l->scratch, m->lossy.vp8l->above, m->lossy.vp8l->left, m->coded.data)
	LOSSLESS_GIVES(m, m->lossy.vp8l)
	gives(LAST_STAYS(m, FRAME_HEAD))
	gives(LOSSY_COUNT(&m->lossy) && QUEUE_RIGHT(m))
	gives(m->lossy.alpha.size <= m->lossy.alpha.room && m->lossy.exact.size <= m->lossy.exact.room)
	gives(returned >= 0 && FRAMES_RIGHT(m) && NUMBERS_RIGHT(m) && m->waiting == 0 && (returned || OWES_NOTHING(m)))
)
{
	const int status = flush(m, m->frames - m->waiting);
	return status ? status : add_lossless(m, m->lossy.vp8l, q, pixels, stride);
}

/* The encoders of lossy frames, if they aren't there yet. Returns an HTTP status, or 0. */
static int
start_lossy(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	gives(m->config.lossless == before(m->config.lossless) && m->careful == before(m->careful) && m->hides == before(m->hides))
	gives(returned >= 0 && (returned || ENCODERS_OPEN(m)))
	gives(CALL_STAYS(m) && m->frames == before(m->frames) && (!m->careful || m->waiting == 0))
)
{
	(void) img;
	(void) p;
	open_movie(IN_CALL, m);
	const int status = open_encoders(m);
	check_movie(IN_CALL, m);
	return status;
}

/* A frame without losses, behind the others */
static int
add_picked_exact(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	INSIDE_MOVIE(WRITE_CODED(m->lossy.vp8l) writes(whole(m->lossy.vp8)))
	needs(ENCODERS_OPEN(m))
	gives(returned >= 0 && (returned || OWES_NOTHING(m)))
)
{
	open_movie(IN_CALL, m);
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	const int status = add_behind_queue(m, p->q, pixels, stride);
	check_movie(IN_CALL, m);
	return status;
}

/* A frame with losses. The result is TOO_LARGE if there is no memory for it. */
static int
add_picked_pixels(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	INSIDE_MOVIE(writes(bytes(m->head + 20, 1), WRITES_LOSSY(m); IF_ANY(m->visible)) frees(FREES_LOSSY(m)))
	needs(ENCODERS_OPEN(m) && !m->config.lossless)
	gives(returned == TOO_LARGE ? m->waiting == 0 && OWES(m, p->q) : returned || OWES_NOTHING(m))
)
{
	open_movie(IN_CALL, m);
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	const int status = add_pixels(m, p->q, pixels, stride, p->hides ? m->hidden : NULL, p->from == VISIBLE_ONLY ? m->visible : NULL);
	check_movie(IN_CALL, m);
	return status;
}

/* Store all pixels of a frame without losses, for which there is always enough memory. */
static int
add_in_full(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	INSIDE_MOVIE(writes(bytes(m->head + 20, 1)) CLOSE_ENCODERS(m))
	needs(m->waiting == 0)
	gives(returned || OWES_NOTHING(m))
)
{
	open_movie(IN_CALL, m);
	close_encoders(m);
	int stride;
	const uint8_t *const pixels = picked_pixels(m, img, p, &stride);
	/* With all of its pixels, the frame replaces the last one. */
	Queued q = p->q;
	q.blend &= p->from != VISIBLE_ONLY;
	const int status = q.same == PICTURE ? add_plain(m, q, pixels, stride) : repeat_frame(m, q, m->frames);
	check_movie(IN_CALL, m);
	return status;
}

/* Each step is a function of its own, because a proof about all of them needs too much memory. Proof: closed-tables */
static int
add_picked_lossy(Movie *m, const Image *img, const Picked *p)
PROMISE(
	ADDS_PICKED(m, img, p)
	needs(!m->config.lossless)
	gives(returned || OWES_NOTHING(m))
)
{
	int status = start_lossy(m, img, p);
	if (!status)
		status = p->exact ? add_picked_exact(m, img, p) : add_picked_pixels(m, img, p);
	else if (m->careful)
		status = TOO_LARGE;
	return status == TOO_LARGE ? add_in_full(m, img, p) : status;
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

/* Free what the next canvas doesn't need. */
static void
save_memory(Movie *m)
{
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
}

/* The most milliseconds in the header of a frame */
enum { LONGEST_FRAME = 0xffffff };

/* Nothing changes for so long. How long is the last frame if it stays, or 0 if this takes a frame of its own? */
static uint32_t
time_with(const Movie *m, unsigned duration)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->waiting >= 0 && m->waiting <= VP8_QUEUE)
	writes()
	gives(returned == 0 || (m->frames >= FEWEST_FRAMES && returned == (m->waiting ? m->queue[m->waiting - 1].duration : m->time) + duration))
)
{
	const int last = m->waiting - 1;
	return m->frames >= FEWEST_FRAMES ? longer_time(last >= 0 ? m->queue[last].duration : m->time, duration, LONGEST_FRAME) : 0;
}

/* The last frame stays for so long, and not only for its own time. `more` is the difference. */
static int
show_longer(Movie *m, uint32_t time, uint32_t more)
PROMISE(
	needs(object(m, sizeof(Movie)) && !m->calls.inside && NUMBERS_RIGHT(m) && CALL_DONE(m) && m->begun && m->frames >= FEWEST_FRAMES)
	needs(m->waiting >= 0 && m->waiting <= VP8_QUEUE && time == (m->waiting ? m->queue[m->waiting - 1].duration : m->time) + more)
	NEXT_MOVIE(m, BETWEEN_CALLS)
	INSIDE_MOVIE(writes(m->last != NULL: bytes(m->last + FRAME_HEAD - 4, 3)) FLUSH_MOVIE)
	INSIDE_MOVIE(writes(m->codes: whole(m->vp8l)) frees(m->before, m->coded.data; m->codes: FREE_LOSSLESS(m->vp8l)) CLOSE_ENCODERS(m))
	writes(whole(m), heap)
	gives(!m->calls.inside && CALL_DONE(m))
)
{
	int status = 0;
	open_movie(BETWEEN_CALLS, m);
	if (m->lossy.open) {
		if (queue_full(m, 0))
			status = flush(m, m->frames - m->waiting);
		m->longer++;
	}
	if (!status && m->waiting)
		m->queue[m->waiting - 1].duration = time;
	else if (!status && m->last) {
		uint8_t *const place = m->last + FRAME_HEAD - 4;
		m->time = time;
		put24(place, time);
		only_proof(
			if ((uint32_t) output_place - m->file.last - (FRAME_HEAD - 4) < 3)
				m->out.seen = place[(uint32_t) output_place - m->file.last - (FRAME_HEAD - 4)];
			if ((uint32_t) output_source - m->file.last - (FRAME_HEAD - 4) < 3)
				m->out.source = place[(uint32_t) output_source - m->file.last - (FRAME_HEAD - 4)];
			if (m->file.written - 1 == any_frame)
				m->file.duration = time;
		)
	}
	only_proof(
		if ((int64_t) m->calls.count - 1 == any_frame)
			m->calls.asked += more;
	)
	(void) more;
	save_memory(m);
	check_movie(BETWEEN_CALLS, m);
	return status;
}

/* Prepare for the canvas after this frame. Proof: parts 2 */
static void
finish_picked(Movie *m, const Image *img, const Picked *p, int changed)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && (!p->hides || m->hides) && PART_OF(p->q.rect, img->width, img->height))
	needs(m->calls.inside && OWES_NOTHING(m) && NOT_ALONE(m))
	NEXT_MOVIE(m, IN_CALL)
	needs(MOVIE_PIXELS(m, img))
	INSIDE_MOVIE(writes(IF_ANY(m->hidden); IF_ANY(m->before); m->codes: whole(m->vp8l)) frees(m->before, m->coded.data; m->codes: FREE_LOSSLESS(m->vp8l)) CLOSE_ENCODERS(m))
	writes(whole(m), heap)
	gives(CALL_DONE(m))
)
{
	const int w = img->width, h = img->height;
	const Rect r = p->q.rect;
	open_movie(IN_CALL, m);
	exchanged(w, h);
	(void) product(h, w);
	if (m->remembers && !m->brief && changed)
		copy_rect(m->before, (const uint32_t *) img->frame, w, h, r);
	save_memory(m);
	leave_frame(m, p);
	check_movie(IN_CALL, m);
}

/* The marks of a frame for a PNG file, if the source has none. NULL if they are unknown. The last canvas
 * is only there if there was memory for it when the first frame came. A careful attempt doesn't try, since
 * the plans in proofs/Rules.lean have no room for it. */
static const uint16_t *
png_marks(Movie *m, const Image *img, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && IN_CANVAS(r, img->width, img->height))
	NEXT_MOVIE(m, BETWEEN_CALLS) SHOW_CANVAS
	writes(IF_ANY(m->screen); IF_ANY(m->seen))
	writes(whole(m), heap)
	gives(returned == NULL || (before(m->leaves) && before(m->width) == img->width && before(m->height) == img->height &&
		PRODUCT(img->height, MARK_WORDS(img->width)) <= 1 << 23 && points(returned, before(m->seen))))
	gives(m->is_png == before(m->is_png))
)
{
	const int w = img->width, h = img->height;
	const uint16_t *marks = NULL;
	open_movie(BETWEEN_CALLS, m);
	const uint32_t size = picture_size(w, h), words = product(h, MARK_WORDS(w));
	exchanged(w, h);
	if (!m->has_png && !m->careful && w == m->width && h == m->height && !m->leaves) {
		m->screen = malloc(size);
		m->seen = m->screen ? malloc(2 * words + 2) : NULL;
		if (m->seen) {
			memcpy(m->screen, img->frame, size);
			m->leaves = 1;
		}
		else {
			free(m->screen);
			m->screen = NULL;
		}
	}
	else if (m->leaves && w == m->width && h == m->height) {
		mark_changes(img->frame, w, h, r, (uint8_t *) m->screen, m->seen);
		marks = m->seen;
	}
	check_movie(BETWEEN_CALLS, m);
	return marks;
}

/* Add a frame to an animated PNG file. */
static int
add_png(Movie *m, const Image *img, unsigned duration, Rect r, const uint16_t *marks)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && IN_CANVAS(r, img->width, img->height) && m->is_png)
	NEXT_MOVIE(m, BETWEEN_CALLS)
	needs(marks == NULL || MOVIE_MARKS(m, marks, img->width, img->height))
	INSIDE_MOVIE(writes(IF_ANY(m->png)))
	writes(whole(m), heap)
)
{
	const PngPicture canvas = { .pixels = img->frame, .w = img->width, .h = img->height, .effort = frame_effort(m) };
	exchanged(img->width, img->height);
	open_movie(BETWEEN_CALLS, m);
	const int full = m->frames == MOST_FRAMES;
	if (!m->has_png && !full) {
		place_output(m);
		m->png = png_movie_new(&canvas);
		m->has_png = m->png != NULL;
	}
	const int same = m->has_png && m->frames >= FEWEST_FRAMES && rect_empty(r) && png_movie_longer(m->png, duration);
	const int good = same || (m->has_png && !full && png_movie_add(m->png, &canvas, duration, r, marks, &m->out));
	m->frames += good && !same;
	/* Leave the memory for the next frame. */
	if (good && m->careful)
		png_movie_trim(m->png);
	check_movie(BETWEEN_CALLS, m);
	return good ? 0 : 413;
}

static int
finish_png(Movie *m, unsigned loops, Output *out)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(out, sizeof(Output)) && m->is_png)
	NEXT_MOVIE(m, BETWEEN_CALLS)
	INSIDE_MOVIE(writes(IF_ANY(m->png)) frees(m->png))
	writes(whole(m), *out, heap)
)
{
	open_movie(BETWEEN_CALLS, m);
	/* Without a frame, there is nothing to show. */
	const int status = !m->has_png ? 422 : png_movie_finish(m->png, loops, &m->out) ? 0 : 413;
	if (!status) {
		*out = m->out;
		m->out = (Output) { 0 };
		png_movie_free(m->png);
		m->png = NULL;
		m->has_png = 0;
	}
	check_movie(BETWEEN_CALLS, m);
	return status;
}

/* Is there a chance for a frame without losses? If this was in vain several times, only try every fourth picture. */
static int
exact_fits(const Movie *m, Rect changed)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(m->width, m->height) && PART_OF(changed, m->width, m->height))
	writes()
	gives(!returned || (m->lossy.open && m->room != 0 && MARKED_AREA(changed) <= (uint32_t) m->room))
)
{
	const Rect r = marked_part(changed, m->width, m->height);
	return m->lossy.open && m->room && product(r.h, r.w) <= (uint32_t) m->room && (m->lost < MOST_LOST || !m->frames || m->lost % 4 == 3);
}

/* What to expect of the next pictures, now that this one has both sizes. Without losses it needs `size` bytes, or
 * more than with them if this is 0. */
static void
learn_sizes(Movie *m, size_t size, size_t guess)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->rate >= LEAST_RATE && m->rate <= 256 && m->share >= LEAST_SHARE && m->share <= MOST_SHARE)
	writes(m->lost, m->rate, m->share)
	gives(m->rate >= LEAST_RATE && m->rate <= 256 && m->share >= LEAST_SHARE && m->share <= MOST_SHARE)
)
{
	m->lost = size && size < guess ? 0 : m->lost + 1;
	/* Look again from time to time. */
	if (!size)
		m->rate -= (m->rate - LEAST_RATE) / 8;
	if (!m->squares || !m->frames)
		return;
	/* If the squares said too much, believe it at once, and only slowly if they said too little. */
	const size_t now = guess * 220 / m->squares;
	const int share = now < MOST_SHARE ? (int) now : MOST_SHARE, next = share < m->share ? share : m->share + (share - m->share) / 8;
	m->share = next < LEAST_SHARE ? LEAST_SHARE : next;
}

/* Code the last picture in the queue without losses, too. Returns which way the frame goes. */
static int
add_exact(Movie *m, const Image *img, Rect changed, const uint16_t *marks, int clear)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && STARTED(m, img) && m->calls.inside && OWES_NOTHING(m))
	needs(PART_OF(changed, img->width, img->height))
	NEXT_MOVIE(m, IN_CALL)
	needs(MOVIE_PIXELS(m, img))
	needs(marks == NULL || MOVIE_MARKS(m, marks, img->width, img->height))
	INSIDE_MOVIE(WRITE_EXACT(m))
	writes(whole(m), heap)
	gives(STARTED(m, img) && m->hides == before(m->hides) && m->calls.inside && OWES_NOTHING(m) && A_WAY(returned, marks))
)
{
	open_movie(IN_CALL, m);
	exchanged(m->width, m->height);
	Lossy *const l = &m->lossy;
	int way = UNKNOWN_WAY;
	if (l->count && m->waiting && exact_fits(m, changed)) {
		/* Most symbols need a little more than 3 / 8 of a byte. How many bytes a frame needs without losses for
		 * its work depends on the pictures, so the last ones tell. Patterns with few colors can need far less. */
		const size_t guess = alpha_size(l, l->count - 1) + 40 + l->symbols / 8 * 3;
		/* As for add_only_exact(): with the usual quality, the first picture would have more symbols. */
		const size_t longer = m->usual > m->squares && m->squares ? (uint64_t) guess * m->usual / m->squares : guess;
		Queued q = m->queue[m->waiting - 1];
		/* It may be there already. */
		const size_t size = q.chunk_size || longer <= m->refused ? q.chunk_size : code_exact(m, (const uint32_t *) img->frame, changed, marks, clear, longer, &q);
		learn_sizes(m, size, guess);
		if (size) {
			forget_recent(m);
			/* What comes next needs to know what is on the screen. But regular patterns have many symbols with less than half a bit, so this is
			 * only sure if it even wins with one bit for each. */
			q.sure = size <= alpha_size(l, l->count - 1) + 40 + l->symbols / 8;
			way = !q.sure ? UNKNOWN_WAY : q.blends && marks ? EXACT_MARKS : EXACT_PART;
			m->queue[m->waiting - 1] = q;
		}
	} else if (m->lost >= MOST_LOST)
		m->lost++;
	m->squares = m->refused = m->usual = 0;
	check_movie(IN_CALL, m);
	return way;
}

/* Guess from a few squares of the picture how many bytes it needs with losses. The first one is large, and has no earlier ones to learn from. */
static size_t
guess_squares(const Movie *m, const Image *img, const Picked *p, int quality)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && object(p, sizeof(Picked)) && STARTED(m, img) && PICKED(m, p))
	needs(growing(m->hidden, m->hides, MASK_SIZE(m)))
	writes()
)
{
	Vp8Tuning tuning;
	fewer_macroblocks(p->q.rect.w, p->q.rect.h, m->width, m->height);
	(void) product(m->height, m->width);
	(void) picture_size(m->width, m->height);
	vp8_tuning(&tuning, quality);
	return guess_seen((const uint32_t *) img->frame, m->width, m->height, p->q.rect, p->hides ? m->hidden : NULL, tuning.step, m->frames ? 64 : 256);
}

/* How many bytes a picture may need without losses until add_only_exact() gives up. More than `most`, because it's only a guess.
 * With a low quality, it would seem too early that the first picture needs too many. If choose_quality() found that quality, look for as long as with
 * the usual one, and take the way with fewer bytes. Otherwise, a file without losses could get losses and more bytes. */
static size_t
until(Movie *m, const Image *img, const Picked *p, size_t most, size_t few)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && object(p, sizeof(Picked)) && STARTED(m, img) && PICKED(m, p))
	needs(growing(m->hidden, m->hides, MASK_SIZE(m)))
	writes(m->usual)
)
{
	const size_t more = most + most / 8;
	m->usual = m->frames || !m->looks || m->config.quality >= USUAL_WEBP ? 0 : guess_squares(m, img, p, USUAL_WEBP);
	const size_t longer = m->usual < few ? m->usual : few;
	return longer > more ? longer : more;
}

/* If a picture surely needs fewer bytes without losses, the lossy encoder has nothing to do. If the way is
 * UNKNOWN_WAY, the picture isn't in the queue, but p->q may already have its chunk. Returns an HTTP status, or 0.
 * Proof: inline start_lossy; separate; parts 4 */
static int
add_only_exact(Movie *m, const Image *img, Rect changed, const uint16_t *marks, Picked *p, int *way)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)) && object(way, sizeof(int)) && *way == UNKNOWN_WAY && !m->careful && !m->config.lossless)
	needs(STARTED(m, img) && PICKED(m, p) && m->calls.inside && OWES(m, p->q) && PART_OF(changed, img->width, img->height))
	NEXT_MOVIE(m, IN_CALL)
	needs(MOVIE_PIXELS(m, img))
	needs(marks == NULL || MOVIE_MARKS(m, marks, img->width, img->height))
	INSIDE_MOVIE(WRITE_EXACT(m) FLUSH_MOVIE)
	writes(whole(m), *p, *way, heap)
	gives(STARTED(m, img) && PICKED(m, p) && m->hides == before(m->hides) && m->calls.inside && m->config.lossless == before(m->config.lossless))
	gives(A_WAY(*way, marks) && (returned || (*way == UNKNOWN_WAY ? OWES(m, p->q) : OWES_NOTHING(m))))
)
{
	/* If there is no memory for the encoders, add_picked_lossy() finds another way. */
	if (start_lossy(m, img, p))
		return 0;
	open_movie(IN_CALL, m);
	exchanged(m->width, m->height);
	int status = 0;
	const Rect r = p->q.rect;
	const size_t area = p->hides ? visible_area(m->hidden, r.w, r.h) : product(r.h, r.w);
	if (area <= SYMBOLS && exact_fits(m, changed)) {
		m->squares = guess_squares(m, img, p, m->config.quality);
		/* The squares say too much about noise. It takes many bytes in both ways, so it is always compared. */
		const size_t few = area / 4 + 64, guess = m->squares < few ? m->squares : few, some = m->squares * m->share / 256, most = some < few ? some : few, tried = until(m, img, p, most, few);
		status = queue_room(m, area, 0);
		const size_t size = status ? 0 : code_exact(m, (const uint32_t *) img->frame, changed, marks, p->clear, tried, &p->q);
		m->refused = size ? 0 : tried;
		if (size && size <= most) {
			m->lost = 0;
			m->squares = 0;
			p->q.only = 1;
			p->q.guess = guess;
			forget_recent(m);
			*way = p->q.blends ? EXACT_MARKS : EXACT_PART;
			m->queue[m->waiting++] = p->q;
		}
	}
	check_movie(IN_CALL, m);
	return status;
}

/* The pixels that the squares of a lossy frame paint in a row, as marks. The frame has w columns from x on, and this row goes through row k
 * of the squares in its macroblocks. Without `hidden`, all of them paint. The word behind the last one gets nothing but zeros. */
static void
painted_squares(const Unseen *hidden, int k, int x, int w, uint16_t *out, int words)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && x >= 0 && x <= MOST_SAMPLES && words >= 1 && words <= MARK_WORDS(MOST_SAMPLES) && x + w <= 16 * words && k >= 0 && k <= 3)
	needs((missing(hidden) || object(hidden, sizeof(Unseen) * UNSEEN_COLUMNS(w))) && object(out, 2 * words + 2))
	writes(whole(out))
)
{
	memset(out, 0, 2 * words + 2);
	for (int i = 0; i < w; i += 16)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i % 16 == 0 && i <= w + 15) lessens(w + 15 - i))
	{
		const unsigned squares = hidden ? ~hidden[i >> 4] >> 4 * k & 15 : 15, inside = w - i < 16 ? (1u << (w - i)) - 1 : 0xffff;
		/* Four pixels for each square */
		const unsigned four = ((squares & 1) | (squares & 2) << 3 | (squares & 4) << 6 | (squares & 8) << 9) * 15;
		const uint32_t pixels = (four & inside) << (x & 15);
		out[(x + i) >> 4] |= pixels;
		out[((x + i) >> 4) + 1] |= pixels >> 16;
	}
}

/* Add these marks to n words, or take them away. */
STEP void
change_words(uint16_t *words, const uint16_t *marks, int n, int add)
PROMISE(
	needs(n >= 1 && n <= MARK_WORDS(MOST_SAMPLES) && object(words, 2 * n) && object(marks, 2 * n))
	writes(whole(words))
)
{
	for (int i = 0; n >= 8 && i < n; i += 8)
	LOOP(writes(i, whole(words)) keeps(i >= 0 && i <= n + 7) lessens(n + 7 - i))
	{
		/* The last eight can include some again, which changes nothing. */
		const int at = i + 8 <= n ? i : n - 8;
		const vec old = wasm_v128_load(words + at), these = wasm_v128_load(marks + at);
		wasm_v128_store(words + at, add ? wasm_v128_or(old, these) : wasm_v128_andnot(old, these));
	}
	for (int i = 0; n < 8 && i < n; i++)
	COUNTS(i, n, whole(words))
		words[i] = add ? words[i] | marks[i] : words[i] & ~marks[i];
}

/* Remember where the screen shows a frame with losses now, and where no longer: a frame without losses has painted the pixels with
 * marks, or all of the rectangle. If nobody knows yet which way the frame goes, it counts as one with losses. */
static void
note_painted(Movie *m, Rect r, const uint16_t *marks, const Unseen *hidden, int way)
PROMISE(
	needs(object(m, sizeof(Movie)) && VP8L_SIDES(m->width, m->height) && PART_OF(r, m->width, m->height) && way >= UNKNOWN_WAY && way <= EXACT_PART)
	needs(MARKED(m->mixed, m->width, m->height) && (way != EXACT_MARKS ? missing(marks) : MARKED(marks, m->width, m->height)))
	needs(missing(hidden) || object(hidden, sizeof(Unseen) * VP8_MACROBLOCKS(r.w, r.h)))
	writes(whole(m->mixed))
)
{
	const int h = m->height, words = MARK_WORDS(m->width), first = r.x >> 4, n = ((r.x + r.w + 15) >> 4) - first;
	uint16_t line[MARK_WORDS(MOST_SAMPLES) + 1];
	(void) macroblocks(r.w, r.h);
	for (int y = 0; y < r.h; y++)
	LOOP(writes(y, whole(line), whole(m->mixed)) keeps(y >= 0 && y <= r.h) lessens(r.h - y))
	{
		const uint32_t start = line_start(r.y + y, h, words);
		/* Squares have four rows. */
		if (way != EXACT_MARKS && (hidden ? !(y & 3) : !y))
			painted_squares(hidden ? hidden + line_start(y >> 4, (r.h + 15) >> 4, UNSEEN_COLUMNS(r.w)) : NULL, y >> 2 & 3, r.x, r.w, line, words);
		change_words(m->mixed + start + first, (way == EXACT_MARKS ? marks + start : line) + first, n, way == UNKNOWN_WAY);
	}
}

/* What the screen shows behind this frame, whose changes are in `changed` */
static void
note_frame(Movie *m, const Picked *p, Rect changed, const uint16_t *marks, int way)
PROMISE(
	needs(object(m, sizeof(Movie)) && m->calls.inside && VP8L_SIDES(m->width, m->height) && object(p, sizeof(Picked)) && A_WAY(way, marks))
	needs(PART_OF(changed, m->width, m->height) && PART_OF(p->q.rect, m->width, m->height) && (!p->hides || m->hides))
	NEXT_MOVIE(m, IN_CALL)
	needs(way != EXACT_MARKS || MOVIE_MARKS(m, marks, m->width, m->height))
	INSIDE_MOVIE(writes(IF_ANY(m->mixed)))
)
{
	open_movie(IN_CALL, m);
	if (m->mixes) {
		const Rect r = p->q.rect, exact = way == EXACT_PART ? even_corner(changed) : changed;
		(void) product(m->height, MARK_WORDS(m->width));
		fewer_macroblocks(r.w, r.h, m->width, m->height);
		note_painted(m, way == UNKNOWN_WAY ? r : exact, way == EXACT_MARKS ? marks : NULL, way == UNKNOWN_WAY && p->hides ? m->hidden : NULL, way);
	}
	check_movie(IN_CALL, m);
}

/* Write a large picture in the smaller way. The next one needs its memory. */
static int
write_alone(Movie *m, const Image *img)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && STARTED(m, img) && m->calls.inside && m->alone)
	NEXT_MOVIE(m, IN_CALL)
	INSIDE_MOVIE(FLUSH_MOVIE)
	writes(whole(m), heap)
	gives(STARTED(m, img) && m->hides == before(m->hides) && m->calls.inside && (returned || (OWES_NOTHING(m) && NOT_ALONE(m))))
)
{
	(void) img; /* only for the promise */
	open_movie(IN_CALL, m);
	m->alone = 0;
	/* The queue only has this frame, which isn't one of m->frames yet. */
	const int status = flush(m, m->frames);
	check_movie(IN_CALL, m);
	return status;
}

/* Add a picture whose changes have marks, or are in all of this rectangle. */
/* Proof: closed-tables */
static int
add_picture(Movie *m, const Image *img, unsigned duration, Rect r, const uint16_t *marks, Rect squares)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && STARTED(m, img))
	needs(IN_CANVAS(r, img->width, img->height) && IN_CANVAS(squares, img->width, img->height))
	needs(marks == NULL || CANVAS_MARKS(marks, img->width, img->height))
	needs(!m->calls.inside && NUMBERS_RIGHT(m) && CALL_DONE(m) && m->waiting >= 0 && m->waiting <= VP8_QUEUE && m->frames >= 0)
	NEXT_MOVIE(m, BETWEEN_CALLS)
	writes(whole(m), heap)
	gives(!m->calls.inside && CALL_DONE(m))
)
{
	const int changed = !rect_empty(r);
	const uint32_t time = changed ? 0 : time_with(m, duration);
	if (time)
		return show_longer(m, time, duration);
	only_proof(call_begins(m, duration);)
	Picked p = unchanged(duration);
	if (changed) {
		p.q.rect = r;
		pick_pixels(m, img, marks, squares, &p);
	}
	/* A careful attempt can do without the memory of the encoders. */
	if (img->careful)
		optional_requests(1);
	int status = 0, way = UNKNOWN_WAY;
	if (m->config.lossless)
		status = add_picked_lossless(m, img, &p);
	else {
		const int both = p.q.same == PICTURE && (marks || !m->frames);
		if (both && !p.exact && !m->careful)
			status = add_only_exact(m, img, r, m->frames ? marks : NULL, &p, &way);
		if (!status && way == UNKNOWN_WAY)
			status = add_picked_lossy(m, img, &p);
		if (!status && both && way == UNKNOWN_WAY)
			way = add_exact(m, img, r, m->frames ? marks : NULL, p.clear);
	}
	if (changed)
		note_frame(m, &p, r, marks, p.exact ? EXACT_PART : way);
	if (!status && m->alone)
		status = write_alone(m, img);
	only_proof(call_status(m, status);)
	finish_picked(m, img, &p, changed);
	only_proof(call_ends(m);)
	if (img->careful)
		optional_requests(0);
	return status;
}

/* Bring a picture to the screen, but no change that nobody sees. The marks and the returned rectangle
 * are about what changes there. Proof: separate */
static Rect
update_screen(Movie *m, const Image *img, Rect r, const uint16_t *marks)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && FRAME(img) && STARTED(m, img) && m->leaves)
	needs(IN_CANVAS(r, img->width, img->height))
	needs(marks == NULL || CANVAS_MARKS(marks, img->width, img->height))
	NEXT_MOVIE(m, BETWEEN_CALLS) SHOW_CANVAS
	writes(whole(m->screen), whole(m->seen))
	writes(whole(m), heap)
	gives(STARTED(m, img) && IN_CANVAS(returned, img->width, img->height))
	gives(stayed(m->screen) && stayed(m->seen) && PRODUCT(img->height, MARK_WORDS(img->width)) <= 1 << 23)
	gives(CALL_STAYS(m) && m->frames == before(m->frames) && NUMBERS_RIGHT(m))
)
{
	open_movie(BETWEEN_CALLS, m);
	const int w = m->width, h = m->height;
	exchanged(w, h);
	(void) product(h, w);
	(void) product(h, MARK_WORDS(w));
	picture_facts(4 * w, w, h);
	int clear;
	r = mark_update(img->frame, marks, m->mixes ? m->mixed : NULL, w, h, r, m->step, (uint8_t *) m->screen, m->seen, &clear);
	m->solid = m->frames ? m->solid && !clear : is_opaque((const uint8_t *) m->screen, 4 * w, w, h);
	check_movie(BETWEEN_CALLS, m);
	return r;
}

/* Choose the quality for this canvas and those after it: what the first one needs, or a higher one if a later canvas needs that. A part that didn't
 * change since the last look can't tell anything new, so the second look is after a fifth of the canvas changed. Each one after that waits for twice as
 * much as the one before, because a look takes about 0.1 ms. Returns an HTTP status, or 0. */
static int
choose_quality(Movie *m, const Image *img, const Looks *look, Rect r)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && VP8L_SIDES(img->width, img->height) && IN_CANVAS(r, img->width, img->height))
	needs(object(look, sizeof(Looks)) && look->width == img->width && look->height == img->height && LOOKS_FIT(look))
	NEXT_MOVIE(m, BETWEEN_CALLS)
	SHOW_CANVAS
	INSIDE_MOVIE(writes(m->begun: bytes(m->head + 20, 1)) CLOSE_ENCODERS(m))
	writes(whole(m), heap)
	gives(m->width == before(m->width) && m->height == before(m->height) && ONE_OR_NONE(m->leaves))
	gives(m->leaves == before(m->leaves))
	gives(before(m->leaves) ? stayed(m->screen) : missing(m->screen))
	gives(before(m->leaves) ? stayed(m->seen) : missing(m->seen))
)
{
	open_movie(BETWEEN_CALLS, m);
	int status = 0;
	const int w = m->width, h = m->height;
	if (m->config.look && !m->is_png && !m->config.lossless && !m->careful && m->looks < MOST_LOOKS && w == img->width && h == img->height) {
		exchanged(w, h);
		m->changed = between(0, m->changed + (int) (((uint64_t) product(r.h, r.w) << 6) / product(h, w)), MOST_CHANGED);
		if (!m->looks || m->changed >= LOOK_AGAIN << (m->looks - 1)) {
			const int quality = webp_quality(look, between(1, m->config.quality, 100), 1);
			if (!m->looks || quality > m->config.quality) {
				/* The encoder has one quality. */
				if (m->begun && m->lossy.open)
					status = flush(m, m->frames - m->waiting);
				close_encoders(m);
				m->config.quality = quality;
				m->step = vp8_step(quality);
			}
			m->looks++;
			m->changed = 0;
		}
	}
	check_movie(BETWEEN_CALLS, m);
	return status;
}

int
movie_compares(const Movie *m)
{
	return m->leaves && !m->is_png;
}

int
movie_step(const Movie *m)
{
	return vp8_step(m->config.quality);
}

/* Proof: closed-tables */
int
movie_add(Movie *m, const Image *img, unsigned duration, Rect r, const uint16_t *marks, Rect squares)
{
	if (m->is_png)
		return add_png(m, img, duration, r, marks ? marks : png_marks(m, img, r));
	int status = choose_quality(m, img, &(Looks) { img->frame, LOOK_BGRA, img->width, img->height }, r);
	if (!status)
		status = prepare_frame(m, img);
	exchanged(img->width, img->height);
	if (status || !m->leaves)
		return status ? status : add_picture(m, img, duration, r, marks, squares);
	r = update_screen(m, img, r, marks);
	exchanged(img->width, img->height);
	Image shown = *img;
	shown.frame = (uint8_t *) m->screen;
	return add_picture(m, &shown, duration, r, m->seen, squares);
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
	needs(STARTED(m, img) && m->calls.inside && PART_OF(p->q.rect, img->width, img->height))
	needs(CANVAS_PLANES(planes, img->width, img->height))
	needs(CANVAS_MARKS(marks, img->width, img->height))
	NEXT_MOVIE(m, IN_CALL)
	INSIDE_MOVIE(writes(IF_ANY(m->hidden); IF_ANY(m->saved)))
	writes(whole(m), p->q.rect, p->q.blend, p->q.same, p->from, p->hides, heap)
	gives(STARTED(m, img) && PICKED(m, p) && EVEN_PART(p->q.rect, img->width, img->height))
	gives(CALL_STAYS(m) && m->frames == before(m->frames) && m->config.lossless == before(m->config.lossless))
)
{
	const int w = img->width, h = img->height;
	const Rect changed = p->q.rect;
	open_movie(IN_CALL, m);
	Rect r = whole_pairs(changed, w, h, 0);
	p->from = ALL_PIXELS;
	p->hides = 0;
	const Rect colors = { r.x / 2, r.y / 2, (r.w + 1) / 2, (r.h + 1) / 2 };
	const int across = (w + 1) / 2, down = (h + 1) / 2;
	planes_facts(planes->stride, w, h);
	const int step = vp8_step(m->config.quality);
	const int border = m->frames && (cuts_color(planes->u, planes->stride / 2, across, down, colors, IN_PLANES(step)) ||
		cuts_color(planes->v, planes->stride / 2, across, down, colors, IN_PLANES(step)));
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
	check_movie(IN_CALL, m);
}

/* Proof: parts 2 */
static int
add_planes(Movie *m, const Image *img, const Vp8Planes *planes, const Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && PICKED(m, p) && EVEN_PART(p->q.rect, img->width, img->height))
	needs(CANVAS_PLANES(planes, img->width, img->height))
	needs(m->calls.inside && OWES(m, p->q) && !m->config.lossless)
	NEXT_MOVIE(m, IN_CALL)
	INSIDE_MOVIE(writes(bytes(m->head + 20, 1)) FEED_ENCODERS(m))
	writes(whole(m), heap)
	gives(STARTED(m, img) && (!p->hides || m->hides) && m->calls.inside)
	gives(returned || (OWES_NOTHING(m) && NOT_ALONE(m)))
)
{
	open_movie(IN_CALL, m);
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
	check_movie(IN_CALL, m);
	return status;
}

static void
finish_added_planes(Movie *m, const Image *img, const Picked *p)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(img, sizeof(Image)) && object(p, sizeof(Picked)))
	needs(STARTED(m, img) && (!p->hides || m->hides) && PART_OF(p->q.rect, img->width, img->height))
	needs(m->calls.inside && OWES_NOTHING(m) && NOT_ALONE(m))
	NEXT_MOVIE(m, IN_CALL)
	INSIDE_MOVIE(writes(IF_ANY(m->hidden)))
	writes(whole(m), heap)
	gives(CALL_DONE(m))
)
{
	open_movie(IN_CALL, m);
	leave_frame(m, p);
	check_movie(IN_CALL, m);
}

/* Proof: closed-tables */
int
movie_add_planes(Movie *m, const Image *img, unsigned duration, Rect r, const Vp8Planes *planes, const uint16_t *marks)
{
	int status = planes->stride != ((img->width + 15) & ~15) ? 0 :
		choose_quality(m, img, &(Looks) { planes->y, LOOK_WEBP_PLANES, img->width, img->height, 0, { planes->u, planes->v } }, r);
	if (!status)
		status = prepare_frame(m, img);
	/* Frames of planes always have losses. */
	if (!status && m->config.lossless)
		status = 500;
	if (status)
		return status;
	const uint32_t time = rect_empty(r) ? time_with(m, duration) : 0;
	if (time)
		return show_longer(m, time, duration);
	only_proof(call_begins(m, duration);)
	Picked p = unchanged(duration);
	if (!rect_empty(r)) {
		p.q.rect = r;
		pick_planes(m, img, planes, marks, &p);
	}
	status = add_planes(m, img, planes, &p);
	only_proof(call_status(m, status);)
	finish_added_planes(m, img, &p);
	only_proof(call_ends(m);)
	only_proof(__CPROVER_assert(!m->calls.inside, "each call ends");)
	return status;
}

/* Write the last frames, and complete the head. */
static int
finish_webp(Movie *m, unsigned loops, Output *out)
PROMISE(
	needs(object(m, sizeof(Movie)) && object(out, sizeof(Output)))
	NEXT_MOVIE(m, BETWEEN_CALLS)
	INSIDE_MOVIE(writes(IF_ANY(m->head); IF_ANY(m->lossy.vp8)))
	writes(whole(m), *out, heap)
	gives(returned || (uint32_t) output_place >= HEADER || output_place == 20 ||
		out->seen == HEAD_BYTE((uint32_t) output_place, out->size, 0u, before(m->width), before(m->height), loops < 65535 ? loops : 65535))
	gives(returned || output_place != 20 || out->seen == ANIMATION_FLAG || out->seen == (ANIMATION_FLAG | ALPHA_FLAG))
	gives(returned || FRAMES_IN(&m->file, out))
	gives(returned || !COMPLETE(&m->file) || output_place != 20 || !NEEDS_ALPHA(&m->file, before(m->width), before(m->height)) || (out->seen & ALPHA_FLAG))
	gives(returned || !COMPLETE(&m->file) || (m->file.written == m->calls.count && (any_frame < 0 || any_frame >= m->calls.count || m->file.duration == m->calls.asked)))
)
{
	open_movie(BETWEEN_CALLS, m);
	const int status = m->begun ? flush(m, m->frames - m->waiting) : 422;
	if (!status) {
		m->last = NULL;
		put32(m->head + 4, m->out.size - 8);
		/* There are 16 bits for this number. */
		put16(m->head + HEADER - 2, loops < 65535 ? loops : 65535);
		/* These are still the first bytes of the output, but other functions don't see how they change. */
		only_proof(if ((uint32_t) output_place < HEADER) m->out.seen = m->head[output_place];)
		*out = m->out;
		m->out = (Output) { 0 };
		m->head = NULL;
		m->begun = 0;
	}
	check_movie(BETWEEN_CALLS, m);
	return status;
}

/* Proof: closed-tables */
int
movie_finish(Movie *m, unsigned loops, Output *out)
{
	return m->is_png ? finish_png(m, loops, out) : finish_webp(m, loops, out);
}

int
movie_frames(const Movie *m)
{
	/* The limits are never reached. */
	return between(0, m->frames, MOST_FRAMES);
}

const uint32_t *
movie_screen(Movie *m, const Image *img)
{
	open_movie(BETWEEN_CALLS, m);
	const uint32_t *const screen = m->leaves && m->width == img->width && m->height == img->height ? m->screen : NULL;
	check_movie(BETWEEN_CALLS, m);
	return screen;
}

int
movie_losses(Movie *m, int *losses)
{
	open_movie(BETWEEN_CALLS, m);
	const int status = m->begun && m->lossy.open ? flush(m, m->frames - m->waiting) : 0;
	/* These are guesses, and planes need a little more than them. */
	*losses = m->lossy.open && !status && m->first && (m->spared <= m->later / 16 || m->spared <= m->first / 10);
	check_movie(BETWEEN_CALLS, m);
	return status;
}

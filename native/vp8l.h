/* Lossless WebP pictures with at most 256 colors, and alpha planes. The files
 * are about as small as those of libwebp at a medium effort. And a simple way
 * to write any picture, for which there is always enough memory. See
 * https://developers.google.com/speed/webp/docs/webp_lossless_bitstream_specification */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "color-table.h"
#include "contracts.h"
#include "options.h"
#include "output.h"
#include "proofs/memory/clean.h"

enum { MOST_BUFFER = 1 << 30 };   /* more than the memory of a module */

typedef struct {
	uint8_t *data;
	size_t size, room;
} Buffer;

#define BUFFER(b) (growing((b)->data, (b)->room, (b)->room) && (b)->size <= (b)->room && (b)->room <= MOST_BUFFER)
/* In writes(), as one of its last parts */
#define BUFFER_ALL(b) *(b); (b)->data != NULL: whole((b)->data)
/* In gives(), if it can have grown */
#define BUFFER_THEN(b) (renewed((b)->data, (b)->room, (b)->room) && (b)->size <= (b)->room && \
	(b)->room >= before((b)->room) && (b)->room <= MOST_BUFFER)

/* For vp8l-copies.c: any item in a buffer, as the one of any token */
#ifdef COPIES_SAYS
#define COPIES_MEANS(...) __VA_ARGS__
anything(any_item);
anything(any_part);
anything(any_counted);
anything(any_reserved_byte);
#define ANY_ITEM (any_item >= 0 && any_part >= 0 && any_part < 8 ? (size_t) any_item + any_part : 0)
#define ITEM_INSIDE(size) (any_item >= 0 && any_part >= 0 && any_part < 8 && ANY_ITEM < (size) / 2)
#else
#define COPIES_MEANS(...)
#endif

/* Make room for more bytes. Returns 0 if memory runs out, and then the buffer
 * is as it was. */
int buffer_reserve(Buffer *b, size_t more)
PROMISE(
	needs(object(b, sizeof(Buffer)) && BUFFER(b))
	writes(pointer(b->data), b->room, heap)
	frees(b->data)
	gives(BUFFER_THEN(b) && (!returned || b->room - b->size >= more))
	COPIES_MEANS(gives((size_t) any_reserved_byte >= before(b->room) || b->data[any_reserved_byte] == before(b->data[any_reserved_byte])))
	COPIES_MEANS(gives(any_counted < 0 || (size_t) any_counted >= before(b->size) / 2 || ((const uint16_t *) b->data)[any_counted] == before(((const uint16_t *) b->data)[any_counted])))
	COPIES_MEANS(gives(!ITEM_INSIDE(before(b->size)) || ((const uint16_t *) b->data)[ANY_ITEM] == before(((const uint16_t *) b->data)[ANY_ITEM])))
);

enum {
	VP8L_AREA = 1 << 26,       /* the pixels of the largest picture */
	VP8L_COLORS = 256,
	VP8L_SLOTS = 1024,
	VP8L_PLACES = 1 << 12,
};

/* What is kept for the next picture. Only vp8l.c uses it. */
typedef struct {
	uint32_t *tokens;
	size_t tokens_room;
	uint8_t *scratch;
	size_t scratch_room;
	/* Two masks of this size. They have a bit for each pixel which equals the
	 * one above, or the left one. */
	uint8_t *above, *left;
	size_t mask_size;
	/* The colors of a picture by their first use. A slot has the number of
	 * the picture, a color, and its index. */
	uint32_t picture;
	int count;
	int intact;               /* is the last alpha plane as it was? */
	enum Effort effort;       /* for the indices of colors */
	int smooth;               /* a gradient: the careful search for copies takes twice the time there, and most files get larger */
	uint32_t clear_below;     /* map smaller BGRA words to transparent black, */
	uint32_t hidden;          /* and these are the bits that any of them had */
	uint32_t factor;          /* for their slots, see color-table.h */
	int far, moves;           /* Is a color far from its place? How often did the factor change for this picture? */
	uint32_t colors[VP8L_COLORS];
	uint64_t slots[VP8L_SLOTS];
	int32_t recent[VP8L_PLACES]; /* where the same four bytes were last */
} Vp8l;

#define VP8L_COUNT(v) ((v)->count >= 0 && (v)->count <= VP8L_COLORS && (v)->moves >= 0 && (v)->moves <= MOST_MOVES && VP8L_SLOTS_OLD(v))
/* The numbers of pictures have 24 bits, and no slot has that of a later one. */
anything(any_slot);
#define VP8L_SLOTS_OLD(v) ((v)->picture >> 24 == 0 && whichever(any_slot, VP8L_SLOTS, (v)->slots[any_slot] >> 40 <= (v)->picture))
#define VP8L_TOKENS(v) (growing((v)->tokens, (v)->tokens_room, sizeof(uint32_t) * (v)->tokens_room) && \
	(v)->tokens_room <= VP8L_AREA + 9)
#define VP8L_SCRATCH(v) (growing((v)->scratch, (v)->scratch_room, (v)->scratch_room) && (v)->scratch_room <= 4 * VP8L_AREA)
#define VP8L_MASK(v, mask) (growing((v)->mask, (v)->mask_size, (v)->mask_size) && (v)->mask_size <= VP8L_AREA)
#define VP8L_NEEDS(v) needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v)) \
	needs(VP8L_TOKENS(v)) needs(VP8L_SCRATCH(v)) needs(VP8L_MASK(v, above)) needs(VP8L_MASK(v, left))
/* In writes(), as one of its last parts */
#define VP8L_ALL(v) *(v); (v)->tokens != NULL: whole((v)->tokens); (v)->scratch != NULL: whole((v)->scratch); \
	(v)->above != NULL: whole((v)->above); (v)->left != NULL: whole((v)->left)
/* In gives(), if a block can have been replaced */
#define VP8L_TOKENS_THEN(v) (replaced((v)->tokens, (v)->tokens_room, sizeof(uint32_t) * (v)->tokens_room) && \
	(v)->tokens_room <= VP8L_AREA + 9)
#define VP8L_SCRATCH_THEN(v) (replaced((v)->scratch, (v)->scratch_room, (v)->scratch_room) && (v)->scratch_room <= 4 * VP8L_AREA)
#define VP8L_MASK_THEN(v, mask) (replaced((v)->mask, (v)->mask_size, (v)->mask_size) && (v)->mask_size <= VP8L_AREA)
#define VP8L_GIVES(v) gives(VP8L_COUNT(v)) gives(VP8L_TOKENS_THEN(v)) gives(VP8L_SCRATCH_THEN(v)) \
	gives(VP8L_MASK_THEN(v, above)) gives(VP8L_MASK_THEN(v, left))
#define VP8L_EMPTY(v) (missing((v)->tokens) && missing((v)->scratch) && missing((v)->above) && missing((v)->left) && \
	(v)->tokens_room == 0 && (v)->scratch_room == 0 && (v)->mask_size == 0 && VP8L_COUNT(v))

/* A palette chosen by the encoder can treat all transparent pixels alike. */
Vp8l *vp8l_new(int ignore_hidden, enum Effort effort)
PROMISE(
	needs(1)
	writes(heap)
	gives(missing(returned) || (object(returned, sizeof(Vp8l)) && VP8L_EMPTY(returned)))
);
void vp8l_free(Vp8l *v)
PROMISE(
	needs(missing(v) || (object(v, sizeof(Vp8l)) && VP8L_COUNT(v)))
	needs(v == NULL || VP8L_TOKENS(v))
	needs(v == NULL || VP8L_SCRATCH(v))
	needs(v == NULL || VP8L_MASK(v, above))
	needs(v == NULL || VP8L_MASK(v, left))
	writes(heap)
	writes(v != NULL: whole(v))
	frees(v)
	frees(v != NULL: v->tokens, v->scratch, v->above, v->left)
);
/* Free what it only keeps for the next picture. */
void vp8l_trim(Vp8l *v)
PROMISE(
	VP8L_NEEDS(v)
	writes(pointer(v->tokens), v->tokens_room, pointer(v->scratch), v->scratch_room, pointer(v->above), pointer(v->left), v->mask_size, heap)
	frees(v->tokens, v->scratch, v->above, v->left)
	gives(VP8L_EMPTY(v))
	gives(gone(before(v->tokens)) && gone(before(v->scratch)) && gone(before(v->above)) && gone(before(v->left)))
);

#define VP8L_SIDES(w, h) ((w) >= 1 && (w) <= 8192 && (h) >= 1 && (h) <= 8192)
/* The pixels from the first to the last one of a picture whose rows can have
 * more behind them. Without that, it is the same as w * h, but a proof can't
 * know this. */
#define VP8L_REACH(stride, w, h) ((stride) == (w) ? (size_t) (w) * (h) : ((size_t) (h) - 1) * (stride) + (w))
#define VP8L_PICTURE(pixels, stride, w, h) (object(pixels, sizeof(uint32_t) * VP8L_REACH(stride, w, h)) && \
	VP8L_SIDES(w, h) && (stride) >= (w) && (stride) <= 8192)

/* No picture takes more than this: what the simple way writes at most. */
enum { VP8L_MORE = 33 };
#define VP8L_FITS(out, w, h) ((out)->size - before((out)->size) <= 4 * ((size_t) (w) * (h)) + VP8L_MORE)

/* These append the payload of a chunk. The result is an HTTP status, or 0.
 * With search, they take more time for smaller files. */
/* An alpha plane. It has other values afterwards. */
int vp8l_alpha(Vp8l *v, uint8_t *plane, int w, int h, int search, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	needs(object(plane, (size_t) w * h) && VP8L_SIDES(w, h))
	writes(whole(plane), heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413))
);
/* If the plane is as it was after that, look for copies behind another filter, and
 * replace the payload in `out`, which is alone there, if this is shorter. It
 * stays as it is in any other case, also if there isn't enough memory. */
void vp8l_alpha_again(Vp8l *v, uint8_t *plane, int w, int h, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	needs(object(plane, (size_t) w * h) && VP8L_SIDES(w, h))
	writes(whole(plane), heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size <= before(out->size))
);
/* With a search or without one, which are two cases in the proof of vp8l_colors() */
#ifndef VP8L_SEARCH
#define VP8L_SEARCH search
#endif
/* The stride is in pixels. The result is 415 if there are more than 256
 * colors, or if this isn't smaller than what the simple way may write.
 * Proof: cases VP8L_SEARCH; no-tables */
int vp8l_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int search, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	needs(VP8L_PICTURE(pixels, stride, w, h) && !search == !VP8L_SEARCH)
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
);

/* The same for any number of colors. With `moves`, it is one of many frames, so this takes less time. */
int vp8l_any(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int moves, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	needs(VP8L_PICTURE(pixels, stride, w, h))
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
);

/* Do many pixels begin something that was there before? Then a search takes less time than none, and the file can
 * be hundreds of times smaller. */
int vp8l_repeats(const uint32_t *pixels, int stride, int w, int h)
PROMISE(
	needs(VP8L_PICTURE(pixels, stride, w, h))
	writes()
);

/* The same for a drawing, of which so many pixels are not like the one to their left. This doesn't try
 * whether it's a photo. */
int vp8l_drawing(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int edges, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && edges >= 0)
	needs(VP8L_PICTURE(pixels, stride, w, h))
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned == 413 || (returned ? out->size == before(out->size) : VP8L_FITS(out, w, h)))
);

/* The file that begins at `start` has a table of colors. Keep one without it, but with a cache of the last
 * colors, if that is shorter. If memory runs out, the file stays. */
void vp8l_without_table(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, size_t start, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && start <= out->size)
	needs(VP8L_PICTURE(pixels, stride, w, h))
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= start && out->size <= before(out->size))
);

/* What the simple way writes for a picture. It has at most four bytes per
 * pixel, and VP8L_MORE more. */
typedef struct {
	size_t size;                 /* of the payload */
	int alpha;                   /* are there transparent pixels? */
	uint32_t codes[4][256];      /* the prefix codes of the channels */
	uint8_t head[2048];          /* the payload up to the first pixel */
	size_t start;                /* its complete bytes, then further bits */
	uint64_t bits;
	unsigned used;
} Plain;

/* No code of a byte has more than 15 bits. */
#define PLAIN(p) ((p)->start <= sizeof((p)->head) && PENDING(p, 7) && CODES_RIGHT((p)->codes[0], 256, 15) && \
	CODES_RIGHT((p)->codes[1], 256, 15) && CODES_RIGHT((p)->codes[2], 256, 15) && CODES_RIGHT((p)->codes[3], 256, 15))

void vp8l_plan_plain(Plain *p, const uint32_t *pixels, int stride, int w, int h)
PROMISE(
	needs(object(p, sizeof(Plain)) && VP8L_PICTURE(pixels, stride, w, h))
	writes(*p)
	gives(PLAIN(p) && p->size <= 4 * ((size_t) w * h) + VP8L_MORE)
);
/* Append the payload, which has exactly the size from the plan for the same
 * pixels. Returns 0 if memory runs out. */
int vp8l_write_plain(const Plain *p, const uint32_t *pixels, int stride, int w, int h, Output *out)
PROMISE(
	needs(object(p, sizeof(Plain)) && object(out, sizeof(Output)) && VP8L_PICTURE(pixels, stride, w, h) && PLAIN(p))
	writes(*out, heap)
	gives(!returned || OUTPUT_MORE(out, p->size))
);

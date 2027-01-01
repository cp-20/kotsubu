/* Decodes the frames of a GIF one after the other to complete canvases. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"
#include "marks.h"
#include "rect.h"

/* A color for planes, whose sums stay small enough for fast averages: 12 bits
 * for brightness in units of 1/16, and ten bits for each of the others in
 * units of 1/4. All of them count from 16, the least value in video. The
 * brightness is divided, so that both parts of a word are less than 2^16.
 *
 *   26 to 31: the upper half of the brightness     16 to 25: U
 *   10 to 15: the lower half                        0 to  9: V */
#ifdef CBMC
/* The word of one BGRA pixel. The alpha byte has no part in it. */
#define GIF_CHANNEL(c, k) ((float) (int32_t) ((uint32_t) (c) >> (k) & 255))
#define GIF_LIGHT(c) (GIF_CHANNEL(c, 16) * 0.299f + GIF_CHANNEL(c, 8) * 0.587f + GIF_CHANNEL(c, 0) * 0.114f)
#define GIF_LEVEL(x) ((x) * 16 * 219 / 255 + 0.5f)
#define GIF_SHADE(x, by) (4 * 112 + (x) * 4 * 224 / 255 / (by) + 0.5f)
#define GIF_Y(c) GIF_LEVEL(GIF_LIGHT(c))
#define GIF_U(c) GIF_SHADE(GIF_CHANNEL(c, 0) - GIF_LIGHT(c), 1.772f)
#define GIF_V(c) GIF_SHADE(GIF_CHANNEL(c, 16) - GIF_LIGHT(c), 1.402f)
#define GIF_INTEGER(x) ((uint32_t) (x))
#define GIF_PACK(y, u, v) ((y) >> 6 << 26 | (u) << 16 | ((y) & 63) << 10 | (v))
#define GIF_WORD(c) GIF_PACK(GIF_INTEGER(GIF_Y(c)), GIF_INTEGER(GIF_U(c)), GIF_INTEGER(GIF_V(c)))
#endif
#ifdef VALUES
#define GIF_COLOR_RESULT(c) gives(returned == GIF_WORD(c) && returned != 0)
#else
#define GIF_COLOR_RESULT(c)
#endif
/* Proof: values; separate; floats */
uint32_t video_color(uint32_t bgra)
PROMISE(needs(1) writes() GIF_COLOR_RESULT(bgra));

/* What a canvas has for each pixel: four bytes, all of them zero or opaque, a
 * byte for one of 256 colors, or the word from video_color() */
typedef enum { GIF_COLORS, GIF_INDICES, GIF_WORDS } GifCanvas;

typedef enum {
	GIF_BGRA, GIF_RGBA,
	/* Indices or words, if all of the first frame is opaque. Otherwise, the
	 * canvas is BGRA. */
	GIF_VIDEO,
	/* Indices as long as all frames have the same colors and nothing is transparent. Then the
	 * canvas becomes BGRA. */
	GIF_SHARED,
	/* The same with red first in all colors. */
	GIF_SHARED_RGBA,
} GifPixels;

enum {
	GIF_PALETTE = 256,
	/* What lzw_decode() needs in front of the first pixel and behind the last one */
	GIF_FRONT = 288, GIF_MORE = 288,
	GIF_BEHIND = 32,           /* bytes behind the last pixel of a canvas, which vectors read */
	GIF_LARGEST = 1 << 30,     /* the most bytes of a file, which is more than the memory of a module */
};

/* Columns or rows */
typedef struct {
	int start, end;
} Span;

/* What a graphic control extension says about the next image */
typedef struct {
	int transparent;           /* this color is, or -1 */
	int disposal;              /* what follows the frame, see gif-reader.c */
	unsigned delay;            /* in units of 10 ms */
} Control;

/* What precedes the data of a frame */
typedef struct {
	Control control;
	Rect rect;                 /* all zero if the frame has no pixels */
	uint32_t pixels;           /* of the rectangle */
	/* In the file, the rectangle can be larger than the part of it on the canvas: its sides there, and where the part begins in it */
	int file_w, file_h, left, top;
	int interlace;
	unsigned colors, bits;
	uint32_t hidden;           /* the entry of the palette for the transparent color */
	int data;                  /* the place in the file */
} Header;

typedef struct {
	int width, height;
	uint32_t count;            /* of all pixels */
	/* The canvas can be only a part of the one in the file: the sides of that, and where the part begins */
	int file_w, file_h, left, top;
	unsigned colors;           /* of the global palette */
	uint32_t global[GIF_PALETTE];
	uint8_t *indices;          /* the pixels of a frame as they are in the file, behind GIF_FRONT bytes */
	/* With `reserved`, there are a row of the canvas without the last frame,
	 * and the marks: which pixels of the canvas really differ from the frame
	 * before, see marks.h. They have MARK_WORDS(width) words for each row, and
	 * eight more words behind the last one. Only those around the changed
	 * rectangle are known. With indices, some can be marked that look the
	 * same. */
	int reserved;
	uint8_t *line;
	uint16_t *marks;
	uint8_t *canvas;           /* only valid until the next frame */
	/* The canvas before the last frame, if the next one starts from there.
	 * It is only allocated for a frame which needs it. The two can differ
	 * in the rows of `stale`. */
	uint8_t *saved;
	uint32_t canvas_room, saved_room; /* the bytes of these blocks */
	Span stale;
	GifPixels pixels;            /* never GIF_SHARED_RGBA, but GIF_SHARED or GIF_BGRA with `rgba` */
	int rgba;                    /* Is red the first byte of a color? */
	GifCanvas kind;
	/* The last frame, and how to remove it */
	Header header;
	int disposal;
	uint32_t written;          /* its pixels in the file */
	/* The canvas is empty without it. */
	int empty;
	int replaced;              /* the last frame has a new palette for all of the canvas */
	/* The palette of a canvas with indices, and its words */
	uint32_t known[GIF_PALETTE], words[GIF_PALETTE];
	int position;              /* behind the last frame */
} Gif;

/* What the proofs have to know about it. Its buffers belong to it. */
/* Its canvas has indices. Some proofs look at each case for itself. */
#ifdef FOR_INDICES
#define GIF_INDEXED(g) FOR_INDICES
#else
#define GIF_INDEXED(g) ((g)->kind == GIF_INDICES)
#endif
#define GIF_PIXEL(g) (GIF_INDEXED(g) ? 1 : 4)
#define GIF_BYTES(g) (GIF_PIXEL(g) * (g)->count)
#define GIF_WORDS_OF(g) PRODUCT((g)->height, MARK_WORDS((g)->width))
#define GIF_SIZES(g) ((g)->width >= 1 && (g)->width <= MOST_SAMPLES && (g)->height >= 1 && (g)->height <= MOST_SAMPLES && \
	(g)->count == PRODUCT((g)->height, (g)->width) && (g)->count >= (g)->width && (g)->count <= 1 << 26 && \
	GIF_WORDS_OF(g) >= 1 && GIF_WORDS_OF(g) <= 1 << 23 && (g)->colors >= 2 && (g)->colors <= GIF_PALETTE)
#define GIF_RECT(r, width, height) (IN_CANVAS(r, width, height) && ((r).w == 0) == ((r).h == 0))
#define GIF_HEADER(g, head) (GIF_RECT((head).rect, (g)->width, (g)->height) && (head).pixels == PRODUCT((head).rect.h, (head).rect.w) && \
	(head).pixels <= (g)->count && (head).control.transparent >= -1 && (head).control.transparent <= 255 && (head).data >= 0)
#define GIF_STATE(g) (GIF_HEADER(g, (g)->header) && ((g)->kind == GIF_COLORS || (g)->kind == GIF_INDICES || (g)->kind == GIF_WORDS) && (g)->written <= (g)->header.pixels && (g)->position >= 0 && \
	((g)->pixels != GIF_SHARED || (g)->canvas_room == 0 || (g)->kind == GIF_INDICES) && \
	(g)->position <= GIF_LARGEST + 256 && (g)->stale.start >= 0 && (g)->stale.start <= (g)->stale.end && (g)->stale.end <= (g)->height && \
	((g)->reserved ? (g)->canvas_room == GIF_BYTES(g) + GIF_BEHIND : (g)->canvas_room == 0) && \
	((g)->saved_room == 0 || ((g)->saved_room == GIF_BYTES(g) && (g)->canvas_room)))
#define GIF(g) (object(g, sizeof(Gif)) && GIF_SIZES(g) && object((g)->indices, GIF_FRONT + (g)->count + GIF_MORE))
#define GIF_NEEDS(g) needs(GIF(g) && GIF_STATE(g)) \
	needs(growing((g)->line, (g)->reserved, 4 * (g)->width)) \
	needs(growing((g)->marks, (g)->reserved, 2 * GIF_WORDS_OF(g) + 16)) \
	needs(growing((g)->canvas, (g)->canvas_room, (g)->canvas_room)) needs(growing((g)->saved, (g)->saved_room, (g)->saved_room))
#define GIF_GIVES(g) gives(GIF_STATE(g)) \
	gives(renewed((g)->line, (g)->reserved, 4 * (g)->width)) \
	gives(renewed((g)->marks, (g)->reserved, 2 * GIF_WORDS_OF(g) + 16)) \
	gives(renewed((g)->canvas, (g)->canvas_room, (g)->canvas_room)) gives(renewed((g)->saved, (g)->saved_room, (g)->saved_room))
/* In writes(): the blocks, and what only changes with them */
#define GIF_BLOCKS(g) (g)->reserved, (g)->canvas_room, (g)->saved_room, (g)->stale, \
	pointer((g)->line), pointer((g)->marks), pointer((g)->canvas), pointer((g)->saved), heap
/* Variables of gif-reader.c, for its own proofs */
#ifndef GIF_VARIABLES
#define GIF_VARIABLES
#define GIF_FOLLOWS
#define GIF_NEXT(g, data, size) 1
#define GIF_WALKED(data, size) 1
#define GIF_AT_START 1
#define GIF_ONE_MORE 1
#define GIF_TIMED(frame) 1
#define GIF_FAILS(g, data, size) 1
#define GIF_SEEN(g) 1
#define GIF_CHANGED(g, changed) 1
#define GIF_FIRST(g) 1
#define GIF_DRAWN(g, y, row) 1
#endif

/* The number of plays in this application extension, 0 for ever, or -1 if
 * it holds something else. p points to its label. */
int gif_plays(const uint8_t *p, size_t size)
PROMISE(
	needs(object(p, size))
	writes()
	gives(returned == (size >= 17 && WALK_PLAYS(p, size, 0u) ? (int) WALK_TIMES(p, size, 0u) : -1) && returned >= -1 && returned <= 65536)
);
/* What this extension says about the time after the next frame: the frame stays, its place becomes
 * transparent, or what was there before comes back. Most extensions say nothing about it. */
enum { GIF_STAYS, GIF_CLEARS, GIF_RESTORES, GIF_SAYS_NOTHING };
/* Does a frame leave transparent pixels where the last one was cleared? Then planes aren't enough, see GIF_OTHER. If it doesn't, it can
 * still have holes there, but only its pixels tell. */
static inline int
gif_uncovers(Rect frame, int restores, Rect cleared)
{
	return !rect_empty(cleared) && (restores || !rect_contains(frame, cleared));
}
#define GIF_METHOD(packed) ((packed) / 4 % 8 == 2 ? GIF_CLEARS : (packed) / 4 % 8 == 3 || (packed) / 4 % 8 == 4 ? GIF_RESTORES : GIF_STAYS)
int gif_disposal(const uint8_t *p, size_t size)
PROMISE(
	needs(object(p, size))
	writes()
	gives(returned == (size >= 1 && p[0] < 0x80 ? GIF_STAYS : size < 3 || p[0] != 0xf9 ? GIF_SAYS_NOTHING : GIF_METHOD(p[2])))
);

/* The file starts with the complete header and global palette. The canvas has
 * w x h pixels. Returns NULL if memory runs out. */
Gif *gif_new(const uint8_t *data, size_t size, int w, int h, GifPixels pixels)
PROMISE(
	needs(object(data, size) && size <= GIF_LARGEST && w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	needs(PRODUCT(h, w) <= 1 << 26)
	writes(heap GIF_VARIABLES)
	gives(returned == NULL || (GIF_NEXT(returned, data, size) && GIF_WALKED(data, size) && GIF_AT_START && GIF_SEEN(returned)))
	gives(returned == NULL || (GIF(returned) && GIF_STATE(returned) && returned->width == w && returned->height == h))
	gives(returned == NULL || (missing(returned->line) && missing(returned->marks) && missing(returned->canvas) && missing(returned->saved)))
	gives(returned == NULL || (!returned->reserved && !returned->canvas_room && !returned->saved_room))
	gives(returned == NULL || returned->rgba == (pixels == GIF_RGBA || pixels == GIF_SHARED_RGBA))
	gives(returned == NULL || (returned->pixels == (pixels == GIF_SHARED_RGBA ? GIF_SHARED : pixels) && returned->kind == GIF_COLORS))
	gives(returned != NULL || heap_can_fail)
);
void gif_free(Gif *g)
PROMISE(
	needs(g == NULL || (object(g, sizeof(Gif)) && OWNED(g->indices) && OWNED(g->line) && OWNED(g->marks) && OWNED(g->canvas) && OWNED(g->saved)))
	writes(heap)
	frees(g != NULL: g, g->indices, g->line, g->marks, g->canvas, g->saved)
);
/* Allocate everything that any of its frames can need. One of them can restore
 * an earlier canvas if restores is set. Returns 0, or 413 if memory
 * runs out. Without this call, memory is allocated when a frame needs it. */
int gif_reserve(Gif *g, int restores)
PROMISE(
	GIF_NEEDS(g)
	needs(GIF_SEEN(g) && g->pixels != GIF_VIDEO && g->pixels != GIF_SHARED)
	writes(GIF_BLOCKS(g) GIF_FOLLOWS)
	GIF_GIVES(g)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(returned || (g->canvas_room && GIF_SEEN(g)))
);

typedef struct {
	unsigned delay;            /* in units of 10 ms */
	/* Only these pixels can differ from the frame before. */
	Rect changed;
} GifFrame;

/* The canvas of this new reader is only a part of the one in the file, and begins there at this place. Returns 0 if memory runs out. */
int gif_part(Gif *g, int file_w, int file_h, int left, int top);
/* Draw the next frame to g->canvas. It must be complete. Returns an HTTP
 * status, or 0. It is 413 only if memory runs out, and GIF_OTHER if a pixel
 * of a canvas for video becomes transparent. Then the file has to be read
 * again as GIF_BGRA. */
enum { GIF_OTHER = 415 };
int gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
PROMISE(
	GIF_NEEDS(g)
	needs(object(data, size) && size <= GIF_LARGEST && object(frame, sizeof(GifFrame)))
	needs(GIF_NEXT(g, data, size) && GIF_SEEN(g))
	GIF_GIVES(g)
	gives(GIF_WALKED(data, size) && (returned || (GIF_NEXT(g, data, size) && GIF_ONE_MORE && GIF_TIMED(frame) && GIF_SEEN(g) && GIF_CHANGED(g, frame->changed))))
	gives(!returned || (returned == 413 && heap_can_fail) || (returned == GIF_OTHER && before(g->pixels) == GIF_VIDEO) || (returned == 422 && GIF_FAILS(g, data, size)))
	writes(g->pixels, g->kind, g->header, g->disposal, g->written, g->empty, g->replaced, g->position, GIF_BLOCKS(g) GIF_VARIABLES)
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)), whole(g->indices), *frame)
	writes(g->line != NULL: whole(g->line); g->marks != NULL: whole(g->marks); g->canvas != NULL: whole(g->canvas); g->saved != NULL: whole(g->saved))
	frees(g->canvas, g->saved)
	gives(returned || (g->canvas_room && IN_CANVAS(frame->changed, g->width, g->height)))
	gives(before(g->canvas_room) == 0 || g->canvas_room)
	gives(before(g->pixels) == GIF_VIDEO || before(g->pixels) == GIF_SHARED || (g->pixels == before(g->pixels) && g->kind == before(g->kind)))
	gives(before(g->pixels) == GIF_SHARED || (g->pixels != GIF_SHARED && (before(g->kind) == GIF_COLORS || g->kind != GIF_COLORS)))
);
/* Turn a canvas of GIF_SHARED that still has indices into one of GIF_VIDEO, without reading a frame again. The canvas and its
 * marks stay as they are, and the words become those of video_color(). Returns 0 if it has colors already. */
int gif_to_video(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(GIF_SEEN(g))
	writes(g->pixels, bytes(g->words, sizeof(g->words)))
	gives(GIF_STATE(g) && GIF_SEEN(g))
	gives(returned ? before(g->pixels) == GIF_SHARED && g->pixels == GIF_VIDEO && g->kind == GIF_INDICES : g->pixels == before(g->pixels))
);
/* The same for the first frame, but without a canvas: gif_row() writes its
 * rows, before any other file is read. This takes a sixth of the memory. */
int gif_read_rows(Gif *g, const uint8_t *data, size_t size)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && object(data, size) && size <= GIF_LARGEST)
	needs(GIF_NEXT(g, data, size))
	writes(g->header, g->written, g->position, whole(g->indices) GIF_VARIABLES)
	gives(GIF_STATE(g))
	gives(GIF_WALKED(data, size) && (returned ? returned == 422 && GIF_FAILS(g, data, size) : GIF_NEXT(g, data, size) && GIF_ONE_MORE && GIF_FIRST(g)))
);
/* The most colors that the canvas can have */
unsigned gif_colors(const Gif *g)
PROMISE(needs(GIF(g) && GIF_STATE(g)) writes());
void gif_row(const Gif *g, int y, uint8_t *row)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && y >= 0 && y < g->height && object(row, 4 * g->width) && GIF_FIRST(g))
	writes(whole(row) GIF_VARIABLES)
	gives(GIF_DRAWN(g, y, row))
);

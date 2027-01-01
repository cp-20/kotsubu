/* Reads WebP pictures by rows. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "alpha-reader.h"
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "vp8/pixels.h"
#include "vp8l-reader.h"
#include "webp-file.h"

/* The decoder for lossy pictures passes on a row of macroblocks, eight more rows
 * at the end because the edges are smooth, and one waited for the colors below.
 * The one for lossless pictures has 16 at once, and the last row before them. */
enum { WEBP_MOST_ROWS = 16 + 8 + 1, WEBP_LOSSLESS_ROOM = 1 + VP8L_MOST_ROWS };

/* Reads a picture from top to bottom. Only a few rows of it are in memory at a time,
 * and for lossless data the last million pixels. */
typedef struct {
	const uint8_t *file;
	size_t size;
	int w, h, y;                 /* the next row */
	int opaque;                  /* Are all rows before y opaque? 0 if only a look at them can tell. */
	int open;                    /* Could there be more rows? Not if something was damaged. */
	int stride;                  /* from one row to the next in memory, in bytes */
	int step;                    /* The same for the last rows that came, or 0 if they all repeat the row before them. */
	int room;                    /* how many rows have a place in memory: */
	uint8_t *rows;
	/* Only webp-reader.c uses the rest. In proofs, other files can't even see it. */
#if !defined(CBMC) || defined(INSIDE_WEBP_READER)
	Vp8lReader *lossless;        /* or NULL, and then there are these: */
	Vp8Reader lossy;
	AlphaReader *alpha;          /* or NULL */
#endif
} WebpReader;

/* In promises: what everybody knows about a reader that has more rows. Others only have
 * to know this, and that they may not change it. webp-reader.c proves more, namely what
 * is true about the decoders inside: before each function it needs that, and it gives it
 * to the next one. Nobody else can change something there. */
#define WEBP_OPEN(r) ((r)->open && (r)->w >= 1 && (r)->w <= VP8L_MOST_SIDE && (r)->h >= 1 && (r)->h <= VP8L_MOST_SIDE && (r)->y >= 0 && (r)->y <= (r)->h && \
	(r)->stride >= 4 * (r)->w && (r)->stride <= 1 << 16 && ((r)->room == WEBP_MOST_ROWS || (r)->room == WEBP_LOSSLESS_ROOM))
#define WEBP_ROOM(r) (((r)->room == WEBP_LOSSLESS_ROOM ? (int) WEBP_LOSSLESS_ROOM : (int) WEBP_MOST_ROWS) * (r)->stride)
/* The rows that come together begin at the first or the second one in memory. */
#define WEBP_FIRST_ROWS(r) ((r)->room == WEBP_LOSSLESS_ROOM ? (r)->stride : 0)
#define WEBP_CHANGES(r) (r)->y, (r)->step, (r)->opaque, (r)->open, whole((r)->rows)
#ifndef INSIDE_WEBP_READER
#define WEBP_PARTS(so, r, when) so(!(when) || object((r)->rows, WEBP_ROOM(r)))
#define WEBP_PARTS_CHANGE(r) WEBP_CHANGES(r)
#define WEBP_PARTS_OWNED(r) needs(OWNED((r)->rows))
#define WEBP_PARTS_FREED(r) frees((r)->rows)
#define WEBP_PARTS_STATE(r) 1
#define KIND_RIGHT(p, file) 1
#endif

/* Start with a picture in a file, which has to stay until the end. All pictures of a file
 * share `again`, which starts with most_again(). Returns 0, or 413 or 422, and then there
 * is nothing to finish.
 * Proof: cases FOR_KIND:4; separate */
int webp_start(WebpReader *r, const uint8_t *file, size_t size, const WebpPicture *p, uint32_t *again)
PROMISE(
	needs(object(r, sizeof(*r)) && object(p, sizeof(*p)) && PICTURE(*p, size) && p->w <= VP8L_MOST_SIDE && p->h <= VP8L_MOST_SIDE)
	needs(size <= 1 << 28 && object(file, size) && KIND_RIGHT(*p, file) && object(again, sizeof(uint32_t)))
	writes(*r, *again, heap)
	gives(returned == 0 || returned == 413 || returned == 422)
	gives(points(r->file, file) && r->size == size && r->w == p->w && r->h == p->h && r->y == 0)
	gives(returned ? missing(r->rows) : WEBP_OPEN(r))
	WEBP_PARTS(gives, r, !returned)
);

/* The next rows of BGRA pixels, `step` bytes apart, which are there until the next call. NULL if the data is
 * damaged, and then nothing else may be asked for, nor after the last row.
 * Proof: cases FOR_KIND:4; separate */
const uint8_t *webp_rows(WebpReader *r, int *count)
PROMISE(
	needs(object(r, sizeof(*r)) && object(count, sizeof(int)))
	needs(object(r->file, r->size) && r->size <= 1 << 28 && WEBP_OPEN(r) && r->y < r->h)
	WEBP_PARTS(needs, r, 1)
	writes(*count, WEBP_PARTS_CHANGE(r))
	gives(returned == NULL ? !r->open : within(r->rows, returned, r->rows + (r->step ? WEBP_FIRST_ROWS(r) : VP8L_MOST_ROWS * r->stride)))
	gives(returned == NULL || r->step == r->stride || (r->step == 0 && r->room == WEBP_LOSSLESS_ROOM))
	gives(returned == NULL || (*count >= 1 && *count <= WEBP_MOST_ROWS && r->y == before(r->y) + *count && WEBP_OPEN(r)))
	gives(returned == NULL || PRODUCT(*count, r->stride) <= WEBP_ROOM(r) - WEBP_FIRST_ROWS(r))
	gives(returned == NULL || WEBP_PARTS_STATE(r))
);

/* This may also follow damaged data.
 * Proof: cases FOR_KIND:4 */
void webp_finish(WebpReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && r->rows != NULL)
	WEBP_PARTS_OWNED(r)
	writes(heap)
	WEBP_PARTS_FREED(r)
);

/* In promises: the bytes of three planes in complete macroblocks */
#define REDUCED_SIZE(w, h) (PRODUCT(((h) + 15) & ~15, ((w) + 15) & ~15) / 2 * 3)
/* What a reduced picture becomes: a lossy WebP file, or a JPEG file with a color for each pixel, or pixels. For these two, there
 * are three planes of the same size, and the ones for pixels still have the range of WebP files. */
enum PlanesFor { FOR_WEBP, FOR_JPEG, FOR_PIXELS };
/* This part of a picture gets new sides. It's in one place because a part of our modules takes no more than 8 values, see links.mjs. */
typedef struct {
	Rect part;
	int w, h;
} Reduced;
/* Reduce a lossy picture without transparency to w x h pixels, before its EXIF
 * orientation applies. Brightness and colors stay apart, and go to `out`, as
 * vp8_add_planes(), jpeg_write_planes() or
 * vp8_colored_pixels() takes them. lobes: of the kernel, see Lanczos. */
int webp_read_planes(const uint8_t *file, const WebpPicture *p, const Reduced *to, int orientation, enum PlanesFor use, int lobes, uint8_t *out)
PROMISE(
	needs(object(p, sizeof(*p)) && PICTURE(*p, 1 << 28) && p->w <= MOST_SAMPLES && p->h <= MOST_SAMPLES)
	needs(object(file, p->data.at + p->data.size) && object(to, sizeof(Reduced)) && to->w >= 1 && to->w <= MOST_SAMPLES && to->h >= 1 && to->h <= MOST_SAMPLES)
	needs(IN_CANVAS(to->part, p->w, p->h) && to->part.w >= 1 && to->part.h >= 1)
	needs((lobes == 2 || lobes == 3) && orientation >= 1 && orientation <= 8 && object(out, REDUCED_SIZE(orientation >= 5 ? to->h : to->w, orientation >= 5 ? to->w : to->h) * (use == FOR_WEBP ? 1 : 2)))
	writes(whole(out), heap)
);

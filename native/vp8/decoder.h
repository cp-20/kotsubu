/* Reads the pictures in lossy WebP files. They are key frames of VP8, RFC 6386. */
#pragma once
#include "state.h"

/* In promises: the sizes of a decoder. Its rows are 16 times as many samples. */
#define READER_SIZES(d) ((d)->across >= 1 && (d)->across <= 1 << 10 && (d)->down >= 1 && (d)->down <= 1 << 10 && \
	(d)->h > 16 * ((d)->down - 1) && (d)->h <= 16 * (d)->down && (d)->kept >= 0 && (d)->kept <= 1 << 10 && \
	(d)->room >= 1 && ((d)->room == (d)->down || ((d)->room < (d)->down && (d)->room == 2 * ((d)->kept + 2))) && \
	(d)->rows.stride >= 16 * (d)->across + 64 && (d)->rows.stride <= 1 << 15 && (d)->rows.stride % 64 == 0 && \
	(d)->rows.color_stride == (d)->rows.stride / 2)
/* Its partitions, all of which are in `size` bytes of data */
#define PARTS(d) ((d)->last_part >= 0 && (d)->last_part <= 7 && every(i, 8, PARTITION(&(d)->parts[i]) && (d)->parts[i].end <= (d)->size))
#define HEADER_DONE(d) (PARTITION(&(d)->modes) && PARTS(d))
/* Its blocks of memory */
#define PLANES_SIZE(room, stride) (24 * PRODUCT(room, stride) + (stride))
#define READER_MEMORY(d) (object((d)->above, ((d)->across + 1) * sizeof(Neighbour)) && \
	PRODUCT((d)->room, (d)->rows.stride) <= 1 << 25 && object((d)->planes, PLANES_SIZE((d)->room, (d)->rows.stride)) && \
	((d)->tables == NULL || object((d)->tables, KINDS * sizeof(Tables))))
#define READER_ROWS(d) (points((d)->rows.y, (d)->planes) && (d)->rows.room == 16 * (d)->room && \
	(d)->rows.u == 16 * PRODUCT((d)->room, (d)->rows.stride) && (d)->rows.u == PRODUCT((d)->rows.room, (d)->rows.stride) && (d)->rows.u % 1024 == 0 && \
	(d)->rows.v == (d)->rows.u + (d)->rows.u / 4)
/* Between two rows of macroblocks. `next` is the next one. */
#define READER_STATE(d) ((d)->first >= 0 && (d)->first <= (d)->next && (d)->next <= (d)->down && (d)->next - (d)->first <= (d)->room && \
	((d)->first == 0 || (d)->first + (d)->kept + 1 <= (d)->next) && (d)->rows.first == 16 * (d)->first && \
	(d)->rows.end == ((d)->next == 0 ? 0 : (d)->next == (d)->down ? (d)->h : 16 * (d)->next - 8))
#define READER(d) (object(d, sizeof(Vp8Reader)) && READER_SIZES(d) && READER_MEMORY(d) && READER_ROWS(d) && READER_STATE(d) && \
	HEADER_DONE(d) && (d)->size <= 1u << 28 && (d)->modes.end <= (d)->size && object((d)->modes.data, (d)->size))
/* There is room for the next row. */
#define ROW_FITS(d) ((d)->next < (d)->down && (d)->next - (d)->first < (d)->room)
/* The rows that the reader can want to see again are still there. */
#define STILL_THERE(d) ((d)->first >= before((d)->first) && ((d)->first == before((d)->first) || (d)->first + (d)->kept + 1 <= (d)->next))
/* What a macroblock changes */
#define CHANGED_MACROBLOCK(d) READING(&(d)->modes), bytes(&(d)->left, sizeof((d)->left)), (d)->corner, \
	bytes(&(d)->changes, sizeof((d)->changes)), bytes(&(d)->blocks, sizeof((d)->blocks)), whole((d)->above), whole((d)->planes)
#define CHANGED_READER(d) CHANGED_MACROBLOCK(d), (d)->first, (d)->rows.first, (d)->rows.end, (d)->next, bytes((d)->parts, sizeof((d)->parts))

/* For those who use the rows */
#define VP8_ROWS(r) ((r)->stride >= 80 && (r)->stride <= 1 << 15 && (r)->stride % 64 == 0 && (r)->color_stride == (r)->stride / 2 && \
	(r)->room >= 16 && (r)->room <= 1 << 14 && (r)->room % 16 == 0 && (r)->first >= 0 && (r)->first % 2 == 0 && \
	(r)->first <= (r)->end && (r)->end <= 1 << 14 && (r)->end - (r)->first <= (r)->room && \
	(r)->u <= 1 << 29 && (r)->u % 1024 == 0 && (r)->u == PRODUCT((r)->room, (r)->stride) && (r)->v == (r)->u + (r)->u / 4 && \
	object((r)->y, (r)->u + (r)->u / 2 + (r)->stride))
/* Tells the proofs how large a plane of colors is. */
/* Proof: products */
static inline void
half_planes(uint32_t rows, uint32_t stride)
PROMISE(
	needs(rows % 2 == 0 && stride % 2 == 0 && rows <= 1 << 14 && stride <= 1 << 15)
	writes()
	gives(PRODUCT(rows, stride) % 4 == 0 && PRODUCT(rows / 2, stride / 2) == PRODUCT(rows, stride) / 4)
)
{
	(void) rows, (void) stride;
}

/* Start with the data of a picture of w × h pixels, which have to stay until the end.
 * Returns 0, or 413 if there isn't enough memory, or 422 if the data are damaged.
 * Then there is nothing to close. */
int vp8_open(Vp8Reader *d, const uint8_t *data, size_t size, int w, int h, int kept)
PROMISE(
	needs(object(d, sizeof(*d)) && size <= 1 << 28 && object(data, size))
	needs(w >= 1 && w <= 1 << 14 && h >= 1 && h <= 1 << 14 && kept >= 0)
	writes(*d, heap)
	gives(returned == 0 || returned == 413 || returned == 422)
	gives(returned || (READER_SIZES(d) && d->h == h && d->across == (w + 15) / 16 && READER_MEMORY(d) && READER_ROWS(d)))
	gives(returned || (READER_STATE(d) && d->next == 0 && 16 * d->kept >= (kept < h ? kept : h)))
	gives(returned || (HEADER_DONE(d) && d->size == size && d->modes.end <= size && points(d->modes.data, data)))
);

/* Decode the next rows, and put them into d->rows, together with up to `kept` rows
 * that were there before. Everything between two calls stays there. Returns 0 if the
 * data are damaged. Nothing may be asked for after the last row. */
int vp8_more(Vp8Reader *d)
PROMISE(
	needs(READER(d) && d->next < d->down)
	writes(CHANGED_READER(d))
	gives(!returned || (READER_STATE(d) && HEADER_DONE(d) && d->next == before(d->next) + 1 && d->first >= before(d->first)))
	gives(!returned || d->first == before(d->first) || d->first + d->kept + 1 <= before(d->next))
);

/* Frees the memory of an open one. */
void vp8_close(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(*d)) && OWNED(d->tables) && OWNED(d->above) && OWNED(d->planes))
	writes(heap)
	frees(d->tables, d->above, d->planes)
);

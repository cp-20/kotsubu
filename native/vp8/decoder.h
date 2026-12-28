/* Reads the pictures in lossy WebP files. They are key frames of VP8, RFC 6386. */
#pragma once
#include "state.h"
#ifdef VP8_MODES_SAYS
#include "bools.h"
#include "tables.h"
#include "../proofs/memory/vp8-modes.h"
#include "../proofs/memory/vp8-header.h"
#define VP8_FRAME_MEANS(...) __VA_ARGS__
#else
#define VP8_FRAME_MEANS(...)
#define VP8_MODES_KNOWN(d) 1
#define VP8_MODES_STORED(d, x) 1
#define VP8_MODES_ACCEPTED(d) 1
#define vp8_says_mode_row(d) ((void) 0)
#define vp8_says_modes_used(x, skipped, large) ((void) 0)
#define vp8_says_macroblock_changed(d, x) ((void) 0)
#endif
#ifndef VP8_OPEN_LEVELS
#define VP8_OPEN_LEVELS(d) ((void) 0)
#define VP8_OPEN_LEVELS_MEANS(d)
#endif

/* In promises: the sizes of a decoder. Its rows are 16 times as many samples. */
#define VP8_READER_SIZES(d) ((d)->across >= 1 && (d)->across <= 1 << 10 && (d)->down >= 1 && (d)->down <= 1 << 10 && \
	(d)->h > 16 * ((d)->down - 1) && (d)->h <= 16 * (d)->down && (d)->kept >= 0 && (d)->kept <= 1 << 10 && \
	(d)->room >= 1 && ((d)->room == (d)->down || ((d)->room < (d)->down && (d)->room == 2 * ((d)->kept + 2))) && \
	(d)->rows.stride >= 16 * (d)->across + 64 && (d)->rows.stride <= 1 << 15 && (d)->rows.stride % 64 == 0 && \
	(d)->rows.color_stride == (d)->rows.stride / 2)
/* Its partitions, all of which are in `size` bytes of data */
#define VP8_PARTS(d) ((d)->last_part >= 0 && (d)->last_part <= 7 && every(i, 8, PARTITION(&(d)->parts[i]) && (d)->parts[i].end <= (d)->size))
#define VP8_HEADER_DONE(d) (PARTITION(&(d)->modes) && VP8_PARTS(d))
/* Its blocks of memory */
#define VP8_PLANES_SIZE(room, stride) (24 * PRODUCT(room, stride) + (stride))
#define VP8_READER_MEMORY(d) (VP8_OTHER_MEMORY(d) && object((d)->changes, (d)->across * sizeof(Changes)))
#define VP8_OTHER_MEMORY(d) (object((d)->above, ((d)->across + 1) * sizeof(Neighbour)) && \
	PRODUCT((d)->room, (d)->rows.stride) <= 1 << 25 && object((d)->planes, VP8_PLANES_SIZE((d)->room, (d)->rows.stride)) && \
	((d)->tables == NULL || object((d)->tables, KINDS * sizeof(Tables))))
#define VP8_READER_ROWS(d) (points((d)->rows.y, (d)->planes) && (d)->rows.room == 16 * (d)->room && \
	(d)->rows.u == 16 * PRODUCT((d)->room, (d)->rows.stride) && (d)->rows.u == PRODUCT((d)->rows.room, (d)->rows.stride) && (d)->rows.u % 1024 == 0 && \
	(d)->rows.v == (d)->rows.u + (d)->rows.u / 4)
/* Between two rows of macroblocks. `next` is the next one. */
#define VP8_READER_STATE(d) ((d)->first >= 0 && (d)->first <= (d)->next && (d)->next <= (d)->down && (d)->next - (d)->first <= (d)->room && \
	((d)->first == 0 || (d)->first + (d)->kept + 1 <= (d)->next) && (d)->rows.first == 16 * (d)->first && \
	(d)->rows.end == ((d)->next == 0 ? 0 : (d)->next == (d)->down ? (d)->h : 16 * (d)->next - 8))
#define VP8_READER(d) (VP8_READER_WITHOUT_CHANGES(d) && object((d)->changes, (d)->across * sizeof(Changes)))
#define VP8_READER_WITHOUT_CHANGES(d) (object(d, sizeof(Vp8Reader)) && VP8_READER_SIZES(d) && VP8_OTHER_MEMORY(d) && VP8_READER_ROWS(d) && VP8_READER_STATE(d) && \
	VP8_HEADER_DONE(d) && VP8_READER_NUMBERS(d) && object((d)->modes.data, (d)->size))
#define VP8_READER_NUMBERS(d) (PRODUCT((d)->room, (d)->rows.stride) <= 1 << 25 && (d)->size <= 1u << 28 && (d)->modes.end <= (d)->size)
/* There is room for the next row. */
#define VP8_ROW_FITS(d) ((d)->next < (d)->down && (d)->next - (d)->first < (d)->room)
/* The rows that the reader can want to see again are still there. */
#define VP8_STILL_THERE(d) ((d)->first >= before((d)->first) && ((d)->first == before((d)->first) || (d)->first + (d)->kept + 1 <= (d)->next))
/* What a macroblock changes */
#define VP8_CHANGED_NUMBERS(d) (d)->left, (d)->corner, (d)->blocks
#define VP8_CHANGED_MACROBLOCK(d) VP8_CHANGED_NUMBERS(d), whole((d)->above), whole((d)->changes), whole((d)->planes)
/* and what a row changes, without the memory */
#define VP8_CHANGED_PLACES(d) READING(&(d)->modes), (d)->first, (d)->rows.first, (d)->rows.end, (d)->next, (d)->parts
#define VP8_CHANGED_READER(d) VP8_CHANGED_MACROBLOCK(d), VP8_CHANGED_PLACES(d)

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

/* In promises: what opening a picture does */
#define VP8_OPENS(d, data, size, w, h, kept) \
	needs(object(d, sizeof(*(d))) && size <= 1 << 28 && object(data, size)) \
	needs(w >= 1 && w <= 1 << 14 && h >= 1 && h <= 1 << 14 && kept >= 0) \
	writes(*(d), heap) \
	gives((returned == 0 || returned == 413 || returned == 422) && (returned != 413 || heap_can_fail)) \
	gives(returned || (VP8_READER_SIZES(d) && (d)->h == h && (d)->across == (w + 15) / 16 && VP8_READER_MEMORY(d) && VP8_READER_ROWS(d))) \
	gives(returned || (VP8_READER_STATE(d) && (d)->next == 0 && 16 * (d)->kept >= (kept < h ? kept : h))) \
	gives(returned || (VP8_HEADER_DONE(d) && (d)->size == size && (d)->modes.end <= size && points((d)->modes.data, data))) \
	VP8_FRAME_MEANS( \
		needs(VP8_FILE(data, size, w, h) && said_file.kept == kept) \
		writes(VP8_OPEN_WRITES) \
		gives(VP8_OPEN_STATUS(data, size, w, h, returned)) \
		gives(returned || VP8_OPENED(d, data, size, w, h, kept)) \
		gives(returned || (VP8_WORD_NEXT(&(d)->modes) && VP8_MODES_KNOWN(d) && saved_mode_bools.missing == said_bools.missing)) \
		VP8_OPEN_LEVELS_MEANS(d) \
	) \
	VP8_SAMPLES_MEANS(writes(said_around) gives(returned || VP8_KNOWN_SAMPLES(d)))

/* Start with the data of a picture of w × h pixels, which have to stay until the end.
 * Returns 0, or 413 if there isn't enough memory, or 422 if the data are damaged.
 * Then there is nothing to close. */
int vp8_open(Vp8Reader *d, const uint8_t *data, size_t size, int w, int h, int kept)
PROMISE(
	VP8_OPENS(d, data, size, w, h, kept)
	VP8_MEANS(gives(returned || VP8_CLEAN(d, 0)))
);

/* Don't smooth the edges of blocks where the file asks for a level below `weaker`. Smoothing is
 * only the last step for each row: what comes next is predicted from the samples before it.
 * Call this before the first row. */
void vp8_keep_edges(Vp8Reader *d, int weaker)
PROMISE(needs(object(d, sizeof(*d))) writes(bytes(d->smoothing, sizeof(d->smoothing))));

/* Decode the next rows, and put them into d->rows, together with up to `kept` rows
 * that were there before. Everything between two calls stays there. Returns 0 if the
 * data are damaged. Nothing may be asked for after the last row. */
int vp8_more(Vp8Reader *d)
PROMISE(
	needs(VP8_READER(d) && d->next < d->down)
	writes(VP8_CHANGED_READER(d))
	gives(!returned || (VP8_READER_STATE(d) && VP8_HEADER_DONE(d) && d->next == before(d->next) + 1 && d->first >= before(d->first)))
	gives(!returned || d->first == before(d->first) || d->first + d->kept + 1 <= before(d->next))
	VP8_MEANS(
		needs(VP8_KNOWN_NUMBERS(d) && VP8_KNOWN_ROW(d) && VP8_KNOWN_PARTS(d))
		VP8_FRAME_MEANS(
			needs(VP8_MODES_KNOWN(d))
			writes(VP8_MODES_WRITTEN)
			gives(!returned || VP8_MODES_KNOWN(d))
			gives(returned || said_bools.missing || said_empty || saved_mode_bools.missing)
		)
		writes(VP8_SAID_ROWS, VP8_SAID_DRAWING, said_part)
		gives(returned || said_bools.missing || said_empty || d->modes.missing)
		gives(!returned || VP8_KNOWN_NUMBERS(d))
		gives(!returned || VP8_KNOWN_ROW(d))
		gives(!returned || VP8_KNOWN_PARTS(d))
	)
	VP8_SAMPLES_MEANS(
		needs(VP8_KNOWN_SAMPLES(d))
		writes(said_around, said_drawn, said_waits, said_mode, said_put, said_placed, said_stored)
		gives(!returned || VP8_KNOWN_SAMPLES(d))
		gives(!returned || (VP8_STORED(d) && said_stored.came == before(VP8_MOVED_SAMPLE(d))))
		gives(!returned || !VP8_FINISHED(d, d->next - 1) || VP8_SAMPLE_IN(d) == before(VP8_MOVED_SAMPLE(d)))
	)
);

/* Frees the memory of an open one. */
void vp8_close(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(*d)) && OWNED(d->tables) && OWNED(d->above) && OWNED(d->changes) && OWNED(d->planes))
	writes(heap)
	frees(d->tables, d->above, d->changes, d->planes)
);

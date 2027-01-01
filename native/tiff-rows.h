/* The rows of strips or tiles, which are compressed on their own */
#pragma once
#include "planned.h"
#include "tiff-fax.h"
#include "tiff-jpeg.h"
#include "tiff-log.h"
#include "tiff-lzw.h"
#include "tiff-samples.h"
#include "tiff-tags.h"
#include "zlib-reader.h"

enum { TIFF_MOST_BATCH = 8 };
/* Several rows at a time are few bytes. */
#define BATCH_FITS(t, batch) ((batch) == 1 || (t)->row_bytes * (batch) <= 65536)

/* The rows of all samples, or of one sample if each has its own strips or tiles. These have to be
 * read one after the other. */
typedef struct {
	const Tiff *t;
	size_t all, most;              /* the bytes of the rows in the first part, and of those which are decompressed at a time */
	/* A copy of the data if the first pixel is in the lowest bit, and how much a part has */
	uint8_t *turned;
	size_t most_data;
	uint8_t *rows;                 /* a buffer for rows, which has so many bytes. LZW has its own. */
	size_t end;
	uint8_t *line;                 /* a row of samples */
	/* What decompresses it */
	ZlibReader *zlib;
	TiffLzw *lzw;
	TiffFax *fax;
	TiffLog *log;
	TiffJpeg *jpeg;

	/* The current part: where its data is in the file or in the copy, how much of it is used, and the
	 * bytes of the rows which aren't decompressed yet */
	size_t from, size, at, left;
	size_t row, out;               /* LZW, Deflate: the next row, and how much is complete */
	int repeat, literal;           /* PackBits: of the last code */
	size_t chained;                /* the samples since the last start of a prediction */
	/* The decompressed rows that nobody took yet: where the next one is, and their bytes */
	enum TiffPlace { TIFF_IN_ROWS, TIFF_IN_DATA, TIFF_IN_STRINGS } place;
	size_t next, ready;
} TiffRows;

/* In promises, only tiff-rows.c knows what the memory of a reader is, and what stays true about it.
 * For others, it is one thing that all of these functions need, change and keep. */
#ifndef KNOWS_TIFF_ROWS
#define needs_rows(r)
#define gives_rows(r)
#define rows_stay(r)
#define ROWS_CHANGES(r) *r
#define needs_memory(r)
#define ROWS_FREES(r) heap
#define ROWS_MEMORY(r)
#define ROOM_AT(p, n) object(p, n)
#endif
/* The bytes of a row of samples, or of units with shared colors */
#define TIFF_SAMPLES_ROOM(t) ((TIFF_SHARED(t) ? (t)->row_bytes : (TIFF_WIDE(t) ? 2 : 1) * (size_t) (t)->line) + TIFF_SLACK)

/* How many rows the strips or tiles have which start at y. Those of pixels with shared colors
 * have the units of several rows of pixels. */
int tiff_part_rows(const Tiff *t, int y)
PROMISE(
	needs(object(t, sizeof(Tiff)) && TIFF_SIDES(t) && TIFF_UNITS(t) && y >= 0 && y < t->h)
	writes()
	gives(returned >= 1 && returned <= MOST_SOURCE)
);

/* Get the memory for all parts of a plane. Up to `batch` rows are decompressed at a time.
 * Returns 0 if there isn't enough. Then nothing has to be closed. */
int tiff_rows_open(TiffRows *r, const Tiff *t, int plane, int batch)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(t) && TIFF(t) && plane >= 0 && plane < TIFF_MOST_USED && batch >= 1 && batch <= TIFF_MOST_BATCH && BATCH_FITS(t, batch))
	needs(ZLIB_TABLES_RIGHT)
	writes(*r, heap)
	gives(points(r->t, t))
	gives_rows(r)
);
/* This leaves only r itself. */
void tiff_rows_close(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)))
	needs(ZLIB_TABLES_RIGHT)
	needs_memory(r)
	writes(ZLIB_TABLES)
	writes(ROWS_FREES(r))
	frees(ROWS_MEMORY(r))
	gives(ZLIB_TABLES_RIGHT)
);

/* Where the data of a part is. Returns 422 if it isn't in the file. */
int tiff_part(const Tiff *t, uint32_t part, size_t *at, size_t *size)
PROMISE(
	needs(TIFF_FILE(t) && TIFF_VALUES(t, t->places) && TIFF_VALUES(t, t->sizes) && object(at, sizeof(*at)) && object(size, sizeof(*size)))
	writes(*at, *size)
	gives(returned || (*at < t->size && *size >= 1 && *size <= t->size - *at))
);
/* Start with so many rows of a part. */
int tiff_rows_start(TiffRows *r, uint32_t part, int rows)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t) && rows >= 1 && rows <= MOST_SOURCE)
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	needs_rows(r)
	writes(ZLIB_TABLES)
	writes(heap)
	writes(ROWS_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	rows_stay(r)
);
/* Get the samples of the next row, or its units with shared colors. PixarLog needs a table.
 * Returns NULL if the data is damaged, or if there are no more rows. */
const uint8_t *tiff_next_samples(TiffRows *r, const uint16_t *pixar)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(ZLIB_TABLES_RIGHT)
	needs(growing(pixar, r->t->compression == TIFF_PIXAR, 4096))
	needs_rows(r)
	writes(ZLIB_TABLES)
	writes(ROWS_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	rows_stay(r)
	gives(returned == NULL || ROOM_AT(returned, TIFF_SAMPLES_ROOM(before(r->t))))
);

/* For another reader, which decompresses WebP data: the data of a part, with the first pixel in the
 * highest bit, */
int tiff_rows_data(TiffRows *r, uint32_t part, const uint8_t **in, size_t *size)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t) && r->t->compression == TIFF_WEBP)
	needs(object(in, sizeof(*in)) && object(size, sizeof(*size)))
	needs_rows(r)
	writes(ROWS_CHANGES(r))
	writes(pointer(*in), *size)
	rows_stay(r)
	gives(returned || (*size <= 1 << 28 && ROOM_AT(*in, *size)))
);
/* and room for a row, which is the next one */
uint8_t *tiff_own_row(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && object(r->t, sizeof(Tiff)) && TIFF(r->t) && r->t->compression == TIFF_WEBP)
	needs_rows(r)
	writes(ROWS_CHANGES(r))
	rows_stay(r)
	gives(ROOM_AT(returned, before(r->t->row_bytes)))
);

/* The rows of strips or tiles, which are compressed on their own */
#pragma once
#include "tiff-fax.h"
#include "tiff-jpeg.h"
#include "tiff-log.h"
#include "tiff-lzw.h"
#include "tiff-tags.h"
#include "zlib-reader.h"

enum { TIFF_SLACK = 64 };        /* what can be read and written behind rows */

/* A strip or tile whose rows can be in the file, in the output of a decompressor,
 * or in a buffer for some rows */
typedef struct {
	const Tiff *t;
	size_t stride;                 /* the bytes of a row */
	size_t left;                   /* of the part that weren't taken yet */
	const uint8_t *in;
	size_t size, at;               /* of the data, and what is used */
	/* A copy of the data if the first pixel is in the lowest bit, and how much a part has */
	uint8_t *turned;
	size_t most_data;

	uint8_t *rows;                 /* the buffer */
	size_t row, out, end;          /* Deflate: the next row there, how much is complete, and the size */
	ZlibReader *zlib;
	TiffLzw *lzw;
	TiffFax *fax;
	TiffLog *log;
	TiffJpeg *jpeg;
	int repeat, literal;           /* PackBits: of the last code */
} TiffRows;

/* Pixels with shared colors: a row has the units of so many rows of pixels. */
size_t tiff_row_bytes(const Tiff *t);
/* How many rows the strips or tiles have which start at y */
int tiff_part_rows(const Tiff *t, int y);

/* Get the memory for all parts of a plane, of which up to `most` rows are taken at a time. */
int tiff_rows_new(TiffRows *r, const Tiff *t, int plane, int most);
void tiff_rows_free(TiffRows *r);
/* Where the data of a part is. Returns 422 if it isn't in the file. */
int tiff_part(const Tiff *t, uint32_t part, const uint8_t **in, size_t *size);
/* Get it, with the first pixel in the highest bit. */
int tiff_rows_data(TiffRows *r, uint32_t part);
int tiff_rows_start(TiffRows *r, uint32_t part, int rows);
/* The next n rows, or NULL if the data is damaged */
const uint8_t *tiff_rows_take(TiffRows *r, int n);

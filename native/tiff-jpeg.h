/* JPEG data in TIFF files. The reader for JPEG files gets it as one such file, if possible.
 * Otherwise it only gives the samples of each strip or tile, row by row. */
#pragma once
#include "codec.h"
#include "tiff-tags.h"

typedef struct TiffJpeg TiffJpeg;

/* Is this old data with tiles that don't fit into one JPEG file, because they are wider than the picture or
 * next to each other? Then tiff_jpeg_start() makes one from each. */
int tiff_old_tiles(const Tiff *t)
PROMISE(needs(TIFF_FILE(t) && TIFF_VALUES(t, t->stream)) writes());

/* Files from before 1995 have parts of a JPEG file in different places. Make one from them,
 * which must be freed. t gets a single strip. */
int tiff_join_old_jpeg(Tiff *t, uint8_t **file, size_t *size)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t) && t->compression == TIFF_OLD_JPEG && t->places.count <= t->size)
	needs(object(file, sizeof(*file)) && object(size, sizeof(*size)))
	writes(t->part_w, t->part_h, t->rows, t->line, t->row_bytes, pointer(*file), *size, heap)
	gives(returned || (*size >= 1 && *size <= 1 << 30 && object(*file, *size)))
	gives(returned || (TIFF_SIDES(t) && TIFF_ROW(t) && t->columns == 1 && t->rows == 1))
);

/* In gives(), next to what STILL_READ() says about these pointers: the picture is as before. */
#define RESULT_NOT_READ(img) ((img)->frame == NULL && (img)->planes == NULL && (img)->filter == NULL && (img)->scratch == NULL && \
	(img)->whole_colors == before((img)->whole_colors) && (img)->shares == before((img)->shares) && \
	(img)->width == before((img)->width) && (img)->height == before((img)->height) && (img)->resized == before((img)->resized))
/* Read the whole picture. If the result is 415, nothing has changed, and it has to be read by parts. */
int tiff_jpeg_picture(Image *img, const Tiff *t)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && TIFF_FILE(t) && TIFF(t))
	needs(TIFF_JOINED(t))
	needs(PROFILE(img->profile))
	writes(STILL_CHANGES(img), img->mixed, img->whole_colors, img->shares, heap)
	gives(returned != 415 || RESULT_NOT_READ(img))
	STILL_READ(img)
	gives(missing(img->scratch))
);

/* Read a part that is not too large as a JPEG file. This is faster. pixels: it with
 * all of its rows, which must be freed. Returns 415 if its rows have to be read. */
int tiff_jpeg_part(const Image *img, const Tiff *t, uint32_t part, int rows, uint8_t **pixels)
PROMISE(
	needs(object(img, sizeof(Image)) && TIFF_FILE(t) && TIFF(t) && rows >= 1 && rows <= 8192 && object(pixels, sizeof(*pixels)))
	writes(pointer(*pixels), heap)
	gives(returned || (t->part_w <= MOST_SAMPLES && rows <= t->part_h && PRODUCT(rows, t->part_w) <= 1 << 26 && object(*pixels, 4 * (size_t) PRODUCT(rows, t->part_w))))
);

/* In promises, only tiff-jpeg.c knows what it has. Its data has to stay where it is. */
#ifndef TIFF_JPEG
#define TIFF_JPEG(j) object(j, 1)
#define TIFF_JPEG_ROWS(j) object(j, 1)
#define TIFF_JPEG_DATA(j) 1
#define TIFF_JPEG_STAYS(j) 1
#define TIFF_JPEG_CHANGES(j) whole(j)
#define TIFF_JPEG_MEMORY(j) j != NULL: j
#define TIFF_JPEG_FREES(j)
#endif
TiffJpeg *tiff_jpeg_new(void)
PROMISE(writes(heap) gives(returned == NULL || TIFF_JPEG(returned)));
void tiff_jpeg_free(TiffJpeg *j)
PROMISE(needs(j == NULL || TIFF_JPEG(j)) writes(heap; j != NULL: whole(j)) frees(TIFF_JPEG_MEMORY(j)));
/* Start with a part that has so many rows. Its data is at this place in the file, except if there is
 * a file that was joined. An old tile gets a file of its own. Returns 0, 413, 415 or 422. Proof: separate; no-tables; parts 2 */
int tiff_jpeg_start(TiffJpeg *j, const Tiff *t, size_t at, size_t size, int rows)
PROMISE(
	needs(TIFF_JPEG(j) && TIFF_FILE(t) && TIFF(t) && at <= t->size && size <= t->size - at)
	needs(TIFF_JOINED(t))
	writes(whole(j), heap)
	frees(TIFF_JPEG_FREES(j))
	gives(TIFF_JPEG_STAYS(j))
);
/* Decode the next row. Returns 0 if the data is damaged. */
int tiff_jpeg_row(TiffJpeg *j, const Tiff *t, uint8_t *out)
PROMISE(
	needs(TIFF_JPEG_ROWS(j) && TIFF_JPEG_DATA(j) && object(t, sizeof(Tiff)) && t->row_bytes <= 2 * TIFF_MOST_ROW && object(out, t->row_bytes))
	writes(TIFF_JPEG_CHANGES(j)) writes(whole(out))
);

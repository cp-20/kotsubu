/* JPEG data in TIFF files. The reader for JPEG files gets it as one such file, if possible.
 * Otherwise libjpeg decodes the samples of each strip or tile. */
#pragma once
#include "codec.h"
#include "tiff-tags.h"

/* Files from before 1995 have parts of a JPEG file in different places. Make one from them,
 * which must be freed. t gets a single strip. */
int tiff_join_old_jpeg(Tiff *t, uint8_t **file, size_t *size);

/* Read the whole picture. If the result is 415, nothing has changed, and it has to be read by parts. */
int tiff_jpeg_picture(Image *img, const Tiff *t);

/* Read a part that is not too large as a JPEG file. This is faster than libjpeg. pixels: it with
 * all of its rows, which must be freed. Returns 415 if libjpeg has to read it. */
int tiff_jpeg_part(const Image *img, const Tiff *t, uint32_t part, int rows, uint8_t **pixels);

typedef struct TiffJpeg TiffJpeg;
TiffJpeg *tiff_jpeg_new(const Tiff *t);
void tiff_jpeg_free(TiffJpeg *j);
/* Start with the data of a part that has so many rows. Returns 0, 413, 415 or 422. */
int tiff_jpeg_start(TiffJpeg *j, const uint8_t *in, size_t size, int rows);
/* Decode the next row. Returns 0 if the data is damaged. */
int tiff_jpeg_row(TiffJpeg *j, uint8_t *out);

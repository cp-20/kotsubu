/* Decode the common kinds of JPEG files, at once or as they arrive:
 * sequential and progressive Huffman coding of samples with eight bits. */
#pragma once
#include "codec.h"

typedef struct JpegReader JpegReader;

enum { JPEG_MORE = 100 };

JpegReader *jpeg_reader_new(void);
void jpeg_reader_free(JpegReader *r);

/* Continue with what was added to img->src since the last time. It has to
 * start with the first marker. whole: there won't be more. Returns 0 once
 * img->frame is complete, JPEG_MORE if it isn't, 413 if it is too large, or
 * 415 for everything that is left to libjpeg. That includes damaged files,
 * except for large ones with several scans. Those return 422. */
int jpeg_reader_push(JpegReader *r, Image *img, int whole);

/* How many rows are complete */
int jpeg_reader_rows(const JpegReader *r);

/* The size at which to decode for a reduced picture: 1, 2, 4 or 8 samples
 * for a block of 8 */
int jpeg_scale(int w, int h, int out_w, int out_h);

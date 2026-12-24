/* Compress rows of pixels in the format of zlib. See
 * https://www.rfc-editor.org/rfc/rfc1950 and rfc1951. */
#pragma once
#include "output.h"

typedef struct Deflater Deflater;

/* The largest n for deflate_room(): the longest row of a picture */
enum { DEFLATE_ROOM = 8192 * 4 + 1 };

/* What rows are like: pixels as they are, which often appear again, or what a
 * filter leaves of them, which is mostly new. */
enum Rows { PLAIN, FILTERED };

/* Returns NULL if there is no memory. */
Deflater *deflate_new(void);
void deflate_free(Deflater *d);

/* Begin with new data. It has rows of this many bytes, which are one byte and
 * then pixels of `unit` bytes. The CRC goes on from there. */
void deflate_start(Deflater *d, size_t row, int unit, uint32_t crc, Output *out);

/* Where the next n bytes belong. Write them there, and then call
 * deflate_push(). It returns 0 if there is no memory. */
uint8_t *deflate_room(Deflater *d, size_t n);
int deflate_push(Deflater *d, size_t n, enum Rows kind);

/* Add a row that has only this byte and then zeros, because its pixels are the
 * same as in the row before. Returns 0 if there is no memory. */
int deflate_same_row(Deflater *d, uint8_t first);

/* Write the rest. Returns 0 if there is no memory. */
int deflate_end(Deflater *d);
uint32_t deflate_crc(const Deflater *d);

/* LZW data in TIFF files, section 13 of TIFF 6.0 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

enum {
	/* The steps write up to this much behind the end. */
	LZW_SLACK = 512,
	LZW_CODES = 4096,
};

typedef struct {
	const uint8_t *in;
	size_t size;                   /* of the input */
	size_t bit;                    /* of the next code */
	int old;                       /* the first kind of LZW data, with the bits in the other order */
	unsigned next, width;          /* the next code in the table, and the bits of a code */

	/* The output, whose last strings the table points to */
	uint8_t *out;
	size_t room, done;
	size_t from, to;               /* the part of the output with the strings in the table */

	/* Each code adds a string to the table: the one before it, and the first byte of its own.
	 * These bytes follow each other in the output. So an entry is the address where it starts
	 * there, and it ends with the byte where the next entry starts. A byte c has the entries
	 * 2c and 2c + 1, so that it ends where it starts. The other codes follow them. */
	const uint8_t *string[256 + LZW_CODES + 9];
	const uint8_t *unused[8];
	uint8_t bytes[256 + 32];
} TiffLzw;

/* The most bytes of output that can be needed later. The strings of a full table have up to
 * 1, 2, 3 and so on bytes. */
enum { LZW_KEPT = LZW_CODES * (LZW_CODES + 1) / 2 };

/* Memory for so many bytes in total, of which up to `most` are requested at a time */
TiffLzw *tiff_lzw_new(size_t total, size_t most);
void tiff_lzw_free(TiffLzw *z);
void tiff_lzw_start(TiffLzw *z, const uint8_t *in, size_t size);

/* Decode until there are n bytes behind `start` in the output, and return where they are.
 * This can move everything from `start` on. Returns NULL if the data is damaged. */
const uint8_t *tiff_lzw_read(TiffLzw *z, size_t *start, size_t n);

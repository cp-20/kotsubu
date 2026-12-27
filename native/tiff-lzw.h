/* LZW data in TIFF files, section 13 of TIFF 6.0 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "planned.h"
#include "lines.h"

enum {
	/* The steps write up to this much behind the end. */
	LZW_SLACK = 512,
	LZW_CODES = 4096,
	LZW_FIRST = 258,               /* the first code that a string gets */
	LZW_FRONT = 256 + 32,          /* where the output begins, behind a byte of each value */
	/* The entries of the table: of the codes, some that nothing reads, and of codes that come
	 * when it is full */
	LZW_UNUSED = 256 + LZW_CODES + 9,
	LZW_STRINGS = LZW_UNUSED + 8,
	/* The most bytes of output that can be needed later. The strings of a full table have up
	 * to 1, 2, 3 and so on bytes. */
	LZW_KEPT = LZW_CODES * (LZW_CODES + 1) / 2,
	LZW_MOST = 1 << 29,            /* bytes of a strip or tile */
};

typedef struct {
	/* The output, whose last strings the table has. All places are counted from its start. */
	uint8_t *out;
	size_t room;
	/* Each code adds a string to the table: the one before it, and the first byte of its own.
	 * These bytes follow each other in the output. So an entry is the place where it starts
	 * there, and it ends with the byte where the next entry starts. A byte c has the entries
	 * 2c and 2c + 1, so that it ends where it starts. The other codes follow them. */
	uint32_t *string;

	size_t bit;                    /* of the next code */
	int old;                       /* the first kind of LZW data, with the bits in the other order */
	unsigned next, width;          /* the next code in the table, and the bits of a code */
	size_t done;
	size_t from, to;               /* the part of the output with the strings in the table */
} TiffLzw;

/* In promises, only tiff-lzw.c knows the table. All strings begin inside of the output. */
#ifdef KNOWS_LZW
anything(any_string);
#define TIFF_LZW(z) (object(z, sizeof(TiffLzw)) && (z)->room >= LZW_FRONT && (z)->room <= LZW_MOST + LZW_FRONT && \
	object((z)->out, (z)->room + LZW_SLACK) && object((z)->string, sizeof(uint32_t) * LZW_STRINGS) && LZW_STATE(z))
#define LZW_STATE(z) (LZW_TABLE(z) && (z)->width >= 9 && (z)->width <= 12 && LZW_WIDTH(z) && (z)->next >= LZW_FIRST && (z)->next <= LZW_CODES + 1 && \
	(z)->from >= LZW_FRONT && (z)->from <= (z)->to && (z)->to <= (z)->done + 1 && (z)->from <= (z)->done && (z)->done <= (z)->room)
#define LZW_WIDTH(z) (((z)->old == 0 || (z)->old == 1) && ((z)->width == 12 || (z)->next < (1u << (z)->width) + (z)->old))
#define LZW_TABLE(z) whichever(any_string, LZW_STRINGS, (z)->string[any_string] <= (z)->room)
#define LZW_CHANGES(z) (z)->bit, (z)->old, (z)->next, (z)->width, (z)->done, (z)->from, (z)->to, whole((z)->string)
#define LZW_OWNED(z) (object(z, sizeof(TiffLzw)) && OWNED((z)->out) && OWNED((z)->string))
#define LZW_MEMORY(z) z, (z)->out, (z)->string
#else
#define TIFF_LZW(z) (object(z, sizeof(TiffLzw)) && (z)->room >= LZW_FRONT && (z)->room <= LZW_MOST + LZW_FRONT && \
	object((z)->out, (z)->room + LZW_SLACK) && LZW_STATE(z))
#define LZW_STATE(z) ((z)->done >= LZW_FRONT && (z)->done <= (z)->room)
#define LZW_CHANGES(z) (z)->bit, (z)->old, (z)->next, (z)->width, (z)->done, (z)->from, (z)->to
#define LZW_OWNED(z) (object(z, sizeof(TiffLzw)) && OWNED((z)->out))
#define LZW_MEMORY(z) z, (z)->out
#endif

/* Memory for so many bytes in total, of which up to `most` are requested at a time */
TiffLzw *tiff_lzw_new(size_t total, size_t most)
PROMISE(
	needs(total <= LZW_MOST && most <= LZW_MOST / 4)
	writes(heap)
	gives(returned == NULL || TIFF_LZW(returned))
);
void tiff_lzw_free(TiffLzw *z)
PROMISE(
	needs(z == NULL || LZW_OWNED(z))
	writes(heap)
	frees(z != NULL: LZW_MEMORY(z))
);
void tiff_lzw_start(TiffLzw *z, const uint8_t *in, size_t size)
PROMISE(
	needs(TIFF_LZW(z) && size <= 1 << 28 && object(in, size))
	writes(LZW_CHANGES(z))
	gives(LZW_STATE(z) && z->done == LZW_FRONT)
);

/* Decode until there are n bytes from *start on in the output. The input is the same as at the
 * start. This can move everything from *start on. Returns 0 if the data is damaged. */
int tiff_lzw_read(TiffLzw *z, const uint8_t *in, size_t size, size_t *start, size_t n)
PROMISE(
	needs(TIFF_LZW(z) && size <= 1 << 28 && object(in, size))
	needs(object(start, sizeof(*start)) && *start >= LZW_FRONT && *start <= z->done)
	writes(*start, LZW_CHANGES(z), whole(z->out))
	gives(LZW_STATE(z) && *start >= LZW_FRONT && *start <= z->done && (!returned || n <= z->done - *start))
);

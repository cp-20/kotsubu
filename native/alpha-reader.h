/* Reads how transparent the pixels of a lossy WebP picture are:
 * https://www.rfc-editor.org/rfc/rfc9649#section-2.7.1.2 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"
#include "vp8l-reader.h"

/* What the levels of a picture were subtracted from */
enum { NOTHING, LEFT, ABOVE, GRADIENT };

/* Nobody may ask for more rows at once. */
enum { ALPHA_MOST_ROWS = 32 };

typedef struct {
	int w, h, filter;
	int left;                    /* rows of the picture that nobody has read yet */
	/* All levels if there is no compression, or the reader of them */
	const uint8_t *raw;
	Vp8lReader *packed;
	/* Room for some rows without gaps. The last row that the caller has used comes
	 * first. At the start, this is a row of zeros above the picture. */
	int room;
	uint8_t *levels;
	int ready;                   /* how many rows are behind it */
	int given;                   /* how many of them the caller uses now */
} AlphaReader;

/* The levels are there already, without compression. Some proofs are for one kind after the
 * other, see "cases" in prove.mjs. Then this is a number. */
#ifdef FOR_RAW
#define HAS_RAW(a) FOR_RAW
#define RAW_RIGHT(data, size) (((size) && (*(data) & 3) == 0) == FOR_RAW)
#else
#define HAS_RAW(a) ((a)->raw != NULL)
#define RAW_RIGHT(data, size) 1
#endif
/* In promises: everything that a reader has. The caller asks for at most
 * room - VP8L_MOST_ROWS rows. */
#define ALPHA_NUMBERS(a) ((a)->w >= 1 && (a)->w <= VP8L_MOST_SIDE && (a)->h >= 1 && (a)->h <= VP8L_MOST_SIDE && (a)->filter >= NOTHING && (a)->filter <= GRADIENT && \
	(a)->room > VP8L_MOST_ROWS && (a)->room <= VP8L_MOST_ROWS + ALPHA_MOST_ROWS && PRODUCT((a)->room, (a)->w) <= 1 << 30 && PRODUCT((a)->room, (a)->w) >= (uint32_t) (a)->w)
#define ALPHA_PLACE(a) ((a)->left >= 0 && (a)->left <= (a)->h && (a)->given >= 0 && (a)->given <= (a)->ready && (a)->ready < (a)->room)
#define ALPHA_PACKED(a) ((a)->packed->w == (a)->w && (a)->packed->h == (a)->h && (a)->packed->kind == VP8L_GREEN && (a)->packed->y == (a)->h - (a)->left)
#define ALPHA_READER(needs, a, when, raw_right, packed_right) \
	needs(!(when) || (ALPHA_NUMBERS(a) && ALPHA_PLACE(a))) \
	needs(!(when) || object((a)->levels, PRODUCT((a)->room, (a)->w))) \
	needs(!(when) || (HAS_RAW(a) ? missing((a)->packed) && (a)->raw != NULL && PRODUCT((a)->h, (a)->w) <= 1 << 28 : \
		object((a)->packed, sizeof(Vp8lReader)) && (a)->raw == NULL)) \
	needs(!(when) || !HAS_RAW(a) || (raw_right)) \
	VP8L_READER(needs, (a)->packed, (when) && !HAS_RAW(a), packed_right) \
	needs(!(when) || HAS_RAW(a) || ALPHA_PACKED(a))
/* What reading rows changes, and what is true again behind it */
#define ALPHA_CHANGES(a, when) when: (a)->ready; when: (a)->given; when: (a)->left; when: whole((a)->levels) PACKED_CHANGES(a, when)
#if defined(FOR_RAW) && FOR_RAW
#define PACKED_CHANGES(a, when)
#else
#define PACKED_CHANGES(a, when) ; VP8L_CHANGES((a)->packed, (when) && !HAS_RAW(a))
#endif
#define ALPHA_STATE(a) (ALPHA_PLACE(a) && (HAS_RAW(a) || (VP8L_STATE((a)->packed) && (a)->packed->y == (a)->h - (a)->left)))

#define ALPHA_RAW(a) object((a)->raw, PRODUCT((a)->h, (a)->w))

/* Start with the data of a chunk. `again` is like for vp8l_open(). The status becomes 0, or 413 or 422 together with
 * NULL. The data has to stay until the end.
 * Proof: cases FOR_RAW; separate */
AlphaReader *alpha_open(const uint8_t *data, size_t size, int w, int h, int most_rows, uint32_t *again, int *status)
PROMISE(
	needs(size <= 1 << 28 && object(data, size) && object(again, sizeof(uint32_t)) && object(status, sizeof(int)))
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE && most_rows >= 1 && most_rows <= ALPHA_MOST_ROWS && RAW_RIGHT(data, size))
	writes(*again, *status, heap)
	gives((*status == 0 && size >= 1) || *status == 413 || *status == 422)
	gives(*status ? missing(returned) : object(returned, sizeof(AlphaReader)))
	ALPHA_READER(gives, returned, !*status, points(returned->raw, data + 1) && PRODUCT(h, w) <= size - 1,
		VP8L_GIVEN(returned->packed, data + 1, size - 1))
	gives(*status || (returned->w == w && returned->h == h && returned->left == h && returned->ready == 0 && returned->room == most_rows + VP8L_MOST_ROWS))
);

/* The next rows, at most as many as alpha_open knows about. They have a byte for
 * each pixel and no gaps between them, and are there until the next call. NULL if
 * the data is damaged.
 * Proof: cases FOR_RAW; separate */
const uint8_t *alpha_rows(AlphaReader *a, int count)
PROMISE(
	needs(object(a, sizeof(AlphaReader)))
	ALPHA_READER(needs, a, 1, ALPHA_RAW(a), VP8L_DATA(a->packed))
	needs(count >= 1 && count <= a->room - VP8L_MOST_ROWS)
	writes(ALPHA_CHANGES(a, 1))
	gives(returned == NULL || points(returned, a->levels + a->w))
	gives(returned == NULL || (a->given == count && PRODUCT(count, a->w) <= PRODUCT(a->room, a->w) - a->w))
	gives(returned == NULL || ALPHA_STATE(a))
);

void alpha_close(AlphaReader *a)
PROMISE(
	needs(a == NULL || (object(a, sizeof(AlphaReader)) && OWNED(a->levels)))
	VP8L_OWNED(needs, a->packed, a != NULL && a->packed != NULL)
	writes(heap; a != NULL && a->packed != NULL: *a->packed->main)
	frees(a != NULL: a, a->levels)
	VP8L_FREES(a->packed, a != NULL && a->packed != NULL)
);

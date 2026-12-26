/* Decompress a zlib stream as its parts arrive, RFC 1950 and 1951. The
 * checksum behind the last block isn't read, and can be missing: verifying it
 * costs up to 15% of the time, and the chunks of a PNG have their own. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

enum {
	ZLIB_HISTORY = 32768,      /* how far back a match can start */
	/* The last steps can pass the stop by so many bytes, and copying a match
	 * writes up to 63 more. So the buffer needs ZLIB_SLACK bytes behind it. */
	ZLIB_OVER = 305,
	ZLIB_SLACK = ZLIB_OVER + 63,
	ZLIB_MOST = 1 << 28,       /* bytes of a part of the input, or of the output */
	/* The most that a step of the innermost loops reads, and the start of a
	 * block: that has at most 17 + 19 * 3 + 318 * 7 bits, and 7 more for a run. */
	ZLIB_STEP = 24,
	ZLIB_HEAD = 289 + ZLIB_STEP,
	ZLIB_KEPT = 2 * ZLIB_HEAD,
	/* The symbols of both codes */
	ZLIB_LITLEN = 288, ZLIB_DISTANCES = 32,
};
enum { ZLIB_MORE, ZLIB_FULL, ZLIB_END, ZLIB_ERROR };

typedef struct {
	/* The end of a part, followed by the start of the next one at the seam, and
	 * zeros behind both */
	uint8_t *kept;
	/* What to read next, in the latest part of the input or in `kept`. Some
	 * bits of the byte there can be used already. */
	size_t at, end;
	unsigned used;
	/* If the part has more than what is kept of it, this goes on in the part
	 * itself, once `at` has passed the seam. */
	enum { ZLIB_ALL_KEPT, ZLIB_START_KEPT, ZLIB_IN_PART } place;
	size_t seam, size;             /* the size of the part */
	int waits;                     /* for the next part */
	int state;
	/* The current block: is it the last one, how many bytes are left if it
	 * isn't compressed, and the bits of all codewords */
	int last;
	unsigned stored;
	int litlen, distances;
	uint8_t sizes[ZLIB_LITLEN + ZLIB_DISTANCES];
} ZlibReader;

/* What is true for a reader between two calls: `at` is inside of the part or
 * of `kept`, and it has everything up to the end. */
#define ZLIB_READER(z) (object(z, sizeof(ZlibReader)) && object((z)->kept, ZLIB_KEPT + ZLIB_STEP) && ZLIB_STATE(z))
#define ZLIB_STATE(z) ((z)->used < 8 && (z)->end <= ZLIB_MOST && (z)->at <= (z)->end && ((z)->used == 0 || (z)->at < (z)->end) && \
	((z)->place == ZLIB_IN_PART ? (z)->end == (z)->size : (z)->end <= ZLIB_KEPT) && \
	((z)->place != ZLIB_START_KEPT || ((z)->end == ZLIB_KEPT && (z)->seam < ZLIB_HEAD && (z)->size <= ZLIB_MOST && (z)->size > ZLIB_KEPT - (z)->seam)) && \
	(!(z)->waits || ((z)->place == ZLIB_ALL_KEPT && (z)->at == 0 && (z)->end < ZLIB_HEAD)) && ZLIB_SIZES(z))
/* zlib-reader.c hides some facts from its own proofs (see zlib-codes.h). */
#ifndef CLOSED
#define CLOSED(says, ...) (__VA_ARGS__)
#define ALSO(says)
#endif
#define ZLIB_SIZES(z) ((z)->litlen >= 0 && (z)->litlen <= ZLIB_LITLEN && (z)->distances >= 0 && (z)->distances <= ZLIB_DISTANCES && \
	CLOSED(small_say, SIZES_SMALL((z)->sizes, (z)->litlen + (z)->distances)))
#ifndef SIZES_SMALL
/* No codeword has more than 15 bits. The proofs look at any one. */
anything(size_k);
#define SIZES_SMALL(sizes, count) whichever(size_k, (int) (count), (sizes)[size_k] <= 15)
#endif
/* Everything that changes, which is all but the address of `kept` */
#ifdef CLOSED_TABLES
#define ZLIB_CHANGES(z) (z)->at, (z)->end, (z)->used, (z)->place, (z)->seam, (z)->size, (z)->waits, (z)->state, (z)->last, (z)->stored, (z)->litlen, (z)->distances, \
	whole((z)->kept) HIDDEN((z)->sizes) ALSO(small_say)
#else
#define ZLIB_CHANGES(z) bytes(&(z)->at, sizeof(ZlibReader) - offsetof(ZlibReader, at)), whole((z)->kept)
#endif
#if defined(CBMC) && defined(ZLIB_TABLES)
#include "zlib-says.h"
#endif
/* All readers share some tables. Only zlib-reader.c can see and change them.
 * So only its own proofs need to know that they change, and what is always
 * true about them between two calls. */
#ifndef ZLIB_TABLES
#define ZLIB_TABLES
#define ZLIB_TABLES_RIGHT 1
/* The same for what these proofs know about the stream: all output is what it says. */
#define ZLIB_FOLLOWED
#define ZLIB_BEGINS(z) 1
#define ZLIB_FOLLOWS(z, part, buffer, done, result) 1
#endif

ZlibReader *zlib_new(void)
PROMISE(
	writes(heap)
	writes(ZLIB_FOLLOWED)
	gives(returned == NULL || (ZLIB_READER(returned) && returned->waits && ZLIB_BEGINS(returned)))
	gives(heap_now == before(heap_now) + (returned ? sizeof(ZlibReader) + ZLIB_KEPT + ZLIB_STEP : 0))
);
void zlib_free(ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && object(z->kept, ZLIB_KEPT + ZLIB_STEP))
	needs(ZLIB_TABLES_RIGHT)
	writes(heap)
	writes(ZLIB_TABLES)
	frees(z, z->kept)
	gives(ZLIB_TABLES_RIGHT)
	gives(heap_now == before(heap_now) - sizeof(ZlibReader) - ZLIB_KEPT - ZLIB_STEP)
);

/* Start with another stream. */
void zlib_restart(ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(ZLIB_FOLLOWED)
	writes(bytes(&z->at, sizeof(ZlibReader) - offsetof(ZlibReader, at)))
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(z) && z->waits)
	gives(ZLIB_BEGINS(z))
);

/* Read a part of the stream, and append to the first *done bytes of the
 * buffer, until it reaches the stop or passes it, or the input ends. The next
 * call has to have the same part, unless this returns ZLIB_MORE. Then it has
 * the next one. The last ZLIB_HISTORY bytes of the output have to stay in the
 * buffer. */
int zlib_read(ZlibReader *z, const uint8_t *part, size_t size, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(ZLIB_READER(z) && size <= ZLIB_MOST && object(part, size))
	needs(stop <= ZLIB_MOST && object(buffer, stop + ZLIB_SLACK) && object(done, sizeof(*done)) && *done <= stop + ZLIB_OVER)
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(ZLIB_FOLLOWED)
	writes(ZLIB_CHANGES(z), *done, whole(buffer))
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(z))
	gives(ZLIB_FOLLOWS(z, part, buffer, *done, returned))
	gives(returned >= ZLIB_MORE && returned <= ZLIB_ERROR && (returned != ZLIB_MORE || z->waits))
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned != ZLIB_FULL || *done >= stop)
);
/* The number of input bytes behind the last block, after ZLIB_END. Four of
 * them should be a checksum. */
size_t zlib_left(const ZlibReader *z)
PROMISE(needs(ZLIB_READER(z)) writes());

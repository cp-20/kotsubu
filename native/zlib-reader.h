/* Decompress a zlib stream as its parts arrive, RFC 1950 and 1951. The
 * checksum behind the last block isn't read, and can be missing: verifying it
 * costs up to 15% of the time, and the chunks of a PNG have their own. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "planned.h"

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

#ifdef CBMC
/* For the proofs of callers: how many bytes of the stream have arrived, and how many zlib_read() has written */
typedef struct {
	uint64_t arrived, written;
} ZlibTold;
#endif

typedef struct {
	/* The end of a part, followed by the start of the next one at the seam, and
	 * zeros behind both */
	uint8_t *kept;
#ifdef CBMC
	ZlibTold told;
#endif
	/* What to read next, in the latest part of the input or in `kept`. Some
	 * bits of the byte there can be used already. */
	size_t at, end;
	unsigned used;
	/* If the part has more than what is kept of it, this goes on in the part
	 * itself, once `at` has passed the seam. */
	enum { ZLIB_ALL_KEPT, ZLIB_START_KEPT, ZLIB_IN_PART } place;
	size_t seam, size;             /* the size of the part */
	int waits;                     /* for the next part */
	int follows;                   /* The caller knows that there is a next part. This is only for speed. */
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
	(!(z)->waits || ((z)->place == ZLIB_ALL_KEPT && (z)->at == 0 && (z)->end < ZLIB_HEAD)) && ZLIB_SIZES(z) && ZLIB_OWNS(z))
#define ZLIB_SIZES(z) ((z)->litlen >= 0 && (z)->litlen <= ZLIB_LITLEN && (z)->distances >= 0 && (z)->distances <= ZLIB_DISTANCES && \
	CLOSED(small_say, SIZES_SMALL((z)->sizes, (z)->litlen + (z)->distances) && \
		((z)->litlen != ZLIB_LITLEN || ((z)->distances == ZLIB_DISTANCES && FIXED_SIZES((z)->sizes)))))
/* Only the fixed code has all symbols. These are its numbers of bits, for literals and lengths, and then for distances. */
#define FIXED_LENGTH(s) ((s) < 144 ? 8 : (s) < 256 ? 9 : (s) < 280 ? 7 : (s) < 288 ? 8 : 5)
#define FIXED_SIZES(sizes) whichever(size_k, ZLIB_LITLEN + ZLIB_DISTANCES, (sizes)[size_k] == FIXED_LENGTH(size_k))
#ifndef SIZES_SMALL
/* No codeword has more than 15 bits. The proofs look at any one. */
anything(size_k);
#define SIZES_SMALL(sizes, count) whichever(size_k, (int) (count), (sizes)[size_k] <= 15)
#endif
/* Everything that changes, which is all but the address of `kept` and what only the caller knows */
#define ZLIB_CHANGES(z) whole((z)->kept), bytes(&(z)->at, offsetof(ZlibReader, follows) - offsetof(ZlibReader, at)), \
	bytes(&(z)->state, sizeof(ZlibReader) - offsetof(ZlibReader, state)) ALSO(small_say)
/* The same for a call of zlib_read() */
#define ZLIB_CALL_CHANGES(z) (z)->told, ZLIB_CHANGES(z)
/* and for a caller that also starts again, which forgets whether another part follows */
#define ZLIB_ALL_CHANGES(z) whole((z)->kept), (z)->told, bytes(&(z)->at, sizeof(ZlibReader) - offsetof(ZlibReader, at)) ALSO(small_say)
/* What a caller has to do so that the output is right: give the same part again unless the reader waits
 * for the next one, and keep the last bytes of the output in front of the new ones. */
#define ZLIB_DUTY(z, size_, done_) (((z)->waits || (size_) == (z)->size) && (done_) <= (z)->told.written && \
	((done_) == (z)->told.written || (done_) >= ZLIB_HISTORY))
#if defined(CBMC) && defined(ZLIB_TABLES)
#include "zlib-says.h"
#endif
/* All readers share some tables. Only zlib-reader.c can see and change them.
 * So only its own proofs need to know that they change, and what is always
 * true about them between two calls. */
#ifndef ZLIB_TABLES
#define ZLIB_POINTERS
#define ZLIB_TABLES
#define ZLIB_TABLES_RIGHT 1
#define ZLIB_OWNS(z) 1
/* The same for what these proofs know about the stream: all output is what it says. */
#define ZLIB_FOLLOWED
#define ZLIB_BEGINS(z) 1
#define ZLIB_FOLLOWS(z, part, buffer, done, result) 1
#define ZLIB_LEFT(z, left) 1
#ifdef CBMC
static _Bool small_say;            /* see CLOSED in contracts.h */
#endif
#endif

ZlibReader *zlib_new(void)
PROMISE(
	writes(heap)
	writes(ZLIB_POINTERS)
	writes(ZLIB_FOLLOWED)
	gives(returned == NULL || (ZLIB_READER(returned) && returned->waits && !returned->told.arrived && !returned->told.written && ZLIB_BEGINS(returned)))
	gives(returned != NULL || heap_can_fail)
	gives(heap_now == before(heap_now) + (returned ? sizeof(ZlibReader) + ZLIB_KEPT + ZLIB_STEP : 0))
);
void zlib_free(ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && object(z->kept, ZLIB_KEPT + ZLIB_STEP))
	needs(ZLIB_TABLES_RIGHT && ZLIB_OWNS(z))
	writes(heap)
	writes(ZLIB_POINTERS)
	writes(ZLIB_TABLES)
	frees(z, z->kept)
	gives(ZLIB_TABLES_RIGHT)
	gives(heap_now == before(heap_now) - sizeof(ZlibReader) - ZLIB_KEPT - ZLIB_STEP)
);

/* Start with another stream. */
void zlib_restart(ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)))
	needs(ZLIB_TABLES_RIGHT && ZLIB_OWNS(z))
	writes(ZLIB_POINTERS)
	writes(z->told, bytes(&z->at, sizeof(ZlibReader) - offsetof(ZlibReader, at)))
	writes(ZLIB_TABLES)
	writes(ZLIB_FOLLOWED)
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(z) && z->waits && !z->told.arrived && !z->told.written)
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
	writes(ZLIB_POINTERS)
	writes(bytes_from(buffer + *done), *done, ZLIB_CALL_CHANGES(z))
	writes(ZLIB_TABLES)
	writes(ZLIB_FOLLOWED)
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(z))
	gives(ZLIB_FOLLOWS(z, part, buffer, *done, returned))
	gives(returned >= ZLIB_MORE && returned <= ZLIB_ERROR && (returned != ZLIB_MORE || z->waits))
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned != ZLIB_FULL || *done >= stop)
	gives(z->told.arrived == before(z->told.arrived) + (before(z->waits) ? size : 0) && z->told.written == before(z->told.written) + (*done - before(*done)))
	gives(returned == ZLIB_ERROR || (returned == ZLIB_MORE ? z->waits : !z->waits && z->size == size))
);
/* The number of input bytes behind the last block, after ZLIB_END. Four of
 * them should be a checksum. */
size_t zlib_left(const ZlibReader *z)
PROMISE(needs(ZLIB_READER(z)) writes() gives(ZLIB_LEFT(z, returned)));

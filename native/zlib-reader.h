/* Decompress a zlib stream as its parts arrive, RFC 1950 and 1951. The
 * checksum at its end is skipped, not verified: that costs up to 15% of the
 * time, and the chunks of a PNG have their own. */
#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct ZlibReader ZlibReader;

enum {
	ZLIB_HISTORY = 32768,      /* how far back a match can start */
	ZLIB_SLACK = 320,          /* writable bytes behind the stop */
};
enum { ZLIB_MORE, ZLIB_FULL, ZLIB_END, ZLIB_ERROR };

ZlibReader *zlib_new(void);
void zlib_free(ZlibReader *z);

/* Continue with the next part of the input, at first or when zlib_read asks
 * for it. It must stay valid until then. */
void zlib_input(ZlibReader *z, const uint8_t *in, size_t size);

/* Append to *out until it reaches the stop or passes it, or the input ends.
 * The bytes from start to *out are the output before it. They must include
 * the last ZLIB_HISTORY bytes. */
int zlib_read(ZlibReader *z, const uint8_t *start, uint8_t **out, uint8_t *stop);
/* The number of input bytes which follow the stream, after ZLIB_END. */
size_t zlib_left(const ZlibReader *z);

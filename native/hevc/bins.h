/* Reads the bins of a slice: ITU-T H.265, section 9.3.4.3 */
#pragma once
#include <stdint.h>
#include <string.h>
#include "../simd.h"
#include "tables.h"

enum {
	/* The bytes of a slice that are ready to be read. Between two checks, less
	 * than NEEDED of them are read. */
	FEED = 1024, NEEDED = 160,
	/* So many bins without states can be read at once. */
	AHEAD = 21,
};

/* The decoder of the standard has a range from 256 to 510 and a number below it, and both become twice as large for each bit
 * that it reads. Here, the number has the next bits already, and the range is this many bits above its end. */
typedef struct {
	/* The number minus the range, which is always negative */
	int64_t rest;
	uint32_t range;
	/* If this is below 0, more bits are necessary. All bits of the number are right. */
	int place;
	/* The place of the next 8 bytes. They are in the opposite order, so the last
	 * one of them comes first. */
	int at;
} Bins;

/* Adds 4 or 6 bytes to the number. */
INLINE void
refill(Bins *b, const uint8_t *bytes, int count)
{
	uint64_t next;
	memcpy(&next, bytes + b->at, 8);
	b->rest = (int64_t) ((uint64_t) b->rest << 8 * count | next >> (64 - 8 * count));
	b->at -= count;
	b->place += 8 * count;
}

/* `at` is the place of the first 8 bytes. */
INLINE void
start_bins(Bins *b, const uint8_t *bytes, int at)
{
	uint64_t next;
	memcpy(&next, bytes + at, 8);
	const uint64_t range = 510ull << 47, number = next >> 8;
	/* No encoder starts with a larger number. */
	*b = (Bins) { .rest = (int64_t) ((number < range ? number : 0) - range), .range = 510u << 23, .place = 24, .at = at - 7 };
}

/* The place where the next part of the data starts, after the last bin */
INLINE int
next_part(const Bins *b)
{
	return b->at + ((b->place + 23) >> 3);
}

/* A bin with a state. The lowest byte of the result is the next state, whose lowest bit is the bin. */
INLINE uint32_t
decide(Bins *b, const uint8_t *bytes, uint32_t state)
{
	if (b->place < 0)
		refill(b, bytes, 4);
	const uint32_t rare = __builtin_rotateleft32(hevc_parts[state], b->range >> 26 & 24) & 255u << 23;
	const int64_t rest = b->rest + (int64_t) ((uint64_t) rare << b->place);
	/* Is it the more probable value? */
	const int usual = rest < 0;
	const uint32_t range = usual ? b->range - rare : rare, next = hevc_next[state];
	const int shift = __builtin_clz(range);
	b->rest = usual ? rest : b->rest;
	b->range = range << shift;
	b->place -= shift;
	return usual ? next >> 8 : next;
}

INLINE int
decide_and_keep(Bins *b, const uint8_t *bytes, uint8_t *state)
{
	const uint32_t next = decide(b, bytes, *state);
	*state = next;
	return next & 1;
}

/* The next AHEAD bins if all of them are 0 or 1 equally often. They are inverted, and
 * aren't taken yet. */
INLINE uint32_t
look_ahead(Bins *b, const uint8_t *bytes)
{
	if (b->place < AHEAD - 23)
		refill(b, bytes, 4);
	return ((uint64_t) ~b->rest >> (b->place + 23 - AHEAD)) * hevc_reciprocals[b->range >> 23 & 255] >> 39;
}

/* Takes the first n of these bins. */
INLINE void
take_bins(Bins *b, uint32_t ahead, int n)
{
	b->place -= n;
	b->rest += (int64_t) ((uint64_t) ((ahead >> (AHEAD - n)) * (b->range >> 23)) << (b->place + 23));
}

/* Up to 21 bins that are 0 or 1 equally often */
INLINE uint32_t
equal_bins(Bins *b, const uint8_t *bytes, int n)
{
	const uint32_t ahead = look_ahead(b, bytes);
	take_bins(b, ahead, n);
	return (ahead ^ ((1u << AHEAD) - 1)) >> (AHEAD - n);
}

/* Section 9.3.4.3.6: makes the next bins equal to bits. The number is always below
 * 256 then, except for damaged data. */
INLINE void
align_bins(Bins *b)
{
	const int place = b->place + 23;
	const uint64_t range = 256ull << place, number = (uint64_t) b->rest + ((uint64_t) (b->range >> 23) << place);
	b->range = 1u << 31;
	b->rest = (int64_t) ((number & (range - 1)) - range);
}

/* Is this the end of the data? */
INLINE int
is_end(Bins *b, const uint8_t *bytes)
{
	/* This can follow another one, which took the last bit. */
	if (b->place < -23)
		refill(b, bytes, 4);
	const int64_t two = 2ll << (b->place + 23);
	if (b->rest >= -two)
		return 1;
	b->rest += two;
	b->range -= 2u << 23;
	const int shift = b->range >> 31 ^ 1;
	b->range <<= shift;
	b->place -= shift;
	return 0;
}

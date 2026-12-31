/* Reading a later bit of each AC coefficient. bit_list orders the set
 * bits of one byte. list_zeros appends their positions eight at a time,
 * then 32 consecutive positions after the last byte that it examined. */
#pragma once

anything(any_zero_byte);
anything(any_zero_slot);
anything(any_zero_after);

#define ZERO_BYTE (any_zero_byte & 255)
#define ZERO_SLOT (any_zero_slot & 7)
#define ZERO_BIT (any_level & 7)
#define ZERO_AT (any_level & 63)
#define ZERO_GROUP (any_level & 56)
#define ZERO_AFTER (any_zero_after & 31)
#define ZERO_COUNT(b, j) __builtin_popcount((b) & ((1u << (j)) - 1))
#define ZERO_RANK(b) ZERO_COUNT(b, ZERO_BIT)
#define ZERO_SAYS(b, j, n) ((ZERO_BIT >= (j) || !((b) & (1u << ZERO_BIT)) || bit_list[b][ZERO_RANK(b)] == ZERO_BIT) && \
	(ZERO_SLOT >= (n) || bit_list[b][ZERO_SLOT] < 8))
#define ZERO_BEFORE(i) (ZERO_BYTE >= (i) || ZERO_SAYS(ZERO_BYTE, 8, ZERO_COUNT(ZERO_BYTE, 8)))

/* Bytes below the watched one cannot generate a carry when the
 * starting position of this group is added to every entry. */
#define ZERO_LOW(b, p) (ZERO_RANK(b) <= (p) || bit_list[b][p] < 8)
#define ZERO_READY(b) (bit_list[b][ZERO_RANK(b)] == ZERO_BIT && \
	ZERO_LOW(b, 0) && ZERO_LOW(b, 1) && ZERO_LOW(b, 2) && ZERO_LOW(b, 3) && ZERO_LOW(b, 4) && ZERO_LOW(b, 5) && ZERO_LOW(b, 6))
#define ZERO_FROM(z, i) ((uint32_t) ((z) >> ((i) & 63)) & 255)
#define ZERO_LISTED(z) (((z) >> ZERO_AT & 1) && ZERO_READY(ZERO_FROM(z, ZERO_GROUP)))
#define ZERO_SUM(z, i, k) ((i) <= (k) ? 0 : __builtin_popcount(ZERO_FROM(z, k)))
#define ZERO_WRITTEN(z, i) (ZERO_SUM(z, i, 0) + ZERO_SUM(z, i, 8) + ZERO_SUM(z, i, 16) + ZERO_SUM(z, i, 24) + \
	ZERO_SUM(z, i, 32) + ZERO_SUM(z, i, 40) + ZERO_SUM(z, i, 48) + ZERO_SUM(z, i, 56))
#define ZERO_POSITION(z) (ZERO_WRITTEN(z, ZERO_GROUP) + ZERO_RANK(ZERO_FROM(z, ZERO_GROUP)))
#define ZERO_FIRST(last) (((last) & 56) + 8)
#define ZERO_PREFIX(start, z, i) (ZERO_AT >= (i) || !ZERO_LISTED(z) || (start)[ZERO_POSITION(z)] == ZERO_AT)
#define ZERO_SUFFIX(start, z, i) ((start)[ZERO_WRITTEN(z, i) + ZERO_AFTER] == (i) + ZERO_AFTER)

/* Raw tokens between two AC symbols in a refinement scan. Each bit
 * of string belongs to an entry, most significant bit first. */
#pragma once

#define LAST_NUMBER(i, start) (((i) - (start)) / 16)
#define LAST_LENGTH(first, end) ((end) - (first) < 16 ? (end) - (first) : 16)
#define LAST_SHIFT(n, offset) ((n) - 1 - (offset))
#define GAP_DISTANCE(prev, last, entries, extra) ((extra) + (last) - (prev) - (entries))

#ifdef KNOWS_LAST
static int
jpeg_last_number(int i, int start)
{
	return LAST_NUMBER(i, start);
}

static int
jpeg_last_length(int first, int end)
{
	return LAST_LENGTH(first, end);
}

static int
jpeg_last_shift(int n, int offset)
{
	return LAST_SHIFT(n, offset);
}

static int
jpeg_last_distance(int prev, int last, int entries, int extra)
{
	return GAP_DISTANCE(prev, last, entries, extra);
}
#endif

#if defined(CBMC) && !defined(KNOWS_LAST)
#ifdef VALUES
#define LAST_GIVES(...) gives(__VA_ARGS__)
#else
#define LAST_GIVES(...)
#endif

anything(any_last_bit);
anything(any_last_entry);
#define LAST_AT (any_last_bit & 2047)
#define LAST_GROUP(start) LAST_NUMBER(LAST_AT, start)
#define LAST_START(start) ((start) + 16 * LAST_GROUP(start))
#define LAST_WIDTH(start, to) LAST_LENGTH(LAST_START(start), to)
#define LAST_ONE(l, i) (((l)->string[(i) / 16] >> (15 - (i) % 16)) & 1)
#define LAST_PAYLOAD(word, n, offset) (((word) >> LAST_SHIFT(n, offset)) & 1)
#define LAST_RAW(word, n, offset, bit) ((n) >= 1 && (n) <= 16 && (offset) >= 0 && (offset) < (n) && \
	((word) >> 23) == (unsigned) (15 + 16 * ((n) - 1)) && ((word) & 0x7fffffu) < (1u << (n)) && \
	LAST_PAYLOAD(word, n, offset) == (bit))
#define LAST_SEQUENCE(t, l, start, stop, to, n) (LAST_AT < (start) || LAST_AT >= (stop) || \
	(LAST_GROUP(start) < (n) && LAST_RAW((t)[LAST_GROUP(start)], LAST_WIDTH(start, to), LAST_AT - LAST_START(start), LAST_ONE(l, LAST_AT))))

/* Each entry skips a byte-sized gap. The positions wrap at 256.
 * The prefix before each counted gap is less than 16, so the low
 * byte alone identifies every such prefix. */
#define GAP_AT (any_last_entry & 2047)
#define GAP_PLACE(l, i) ((int) (l)->place[16 + (i)])
#define GAP_FROM(l, start, end, extra) (GAP_DISTANCE(GAP_PLACE(l, (start) - 1), GAP_PLACE(l, (end) - 1), (end) - (start), extra) & 255)
#define GAP_ONE(l, end) GAP_FROM(l, (end) - 1, end, 0)
#define GAP_EARLY(l, start, end, extra) (GAP_AT < (start) || GAP_AT >= (end) || GAP_FROM(l, start, GAP_AT, extra) < 16)
#define GAP_COUNT(l, start, end, extra, number) (((number) & 255) == GAP_FROM(l, start, end, extra) && \
	((end) == (start) ? (number) == (extra) : (number) >= (extra) + GAP_ONE(l, end) && (number) - GAP_ONE(l, end) < 16))
#endif

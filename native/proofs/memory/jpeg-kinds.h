/* What find_kinds hands to the construction of the Huffman tables.
 * Each kind with a positive frequency occurs once with the number
 * of its table, the symbol and the length of its uncoded suffix. */
#pragma once

/* top is the number of zero coefficients or the number of bits in
 * a mean, an end or a raw token. The last bits of an AC coefficient
 * follow its sign, so those tokens have symbol width one. */
#define KIND_SET(k) ((k) / 256)
#define KIND_TOP(k) ((k) / 16 % 16)
#define KIND_LOW(k) ((k) % 16)
#define KIND_LIMIT(type) ((type) == EVERYTHING ? 7 : (type) == LAST ? 16 : 8)
#define KIND_ROOM(type, n) ((n) <= KIND_LIMIT(type) ? (n) : KIND_LIMIT(type))
#define KIND_IS(m, c, s, n) ((m).code == (c) && (m).symbol == (s) && (m).plain == (n))
#define KIND_AC(k, type, m, top, low) ( \
	!(low) ? KIND_IS(m, 2 + KIND_SET(k), 16 * (top), (type) == EVERYTHING || (top) == 15 ? 0 : KIND_ROOM(type, top)) : \
	KIND_IS(m, 2 + KIND_SET(k), 16 * (top) + ((type) == LAST ? 1 : (low)), KIND_ROOM(type, low)))
#define KIND_READ(k, type, m, top, low) ( \
	(type) == MEANS ? KIND_IS(m, (top) % 2, low, low) : \
	(type) == LAST && (k) >= 256 ? KIND_IS(m, 2, 0, low) : \
	(low) == 15 ? KIND_IS(m, 4, 0, KIND_ROOM(type, (top) + 1)) : \
	(type) == EVERYTHING && (low) == 11 ? KIND_IS(m, KIND_SET(k), top, KIND_ROOM(type, top)) : \
	KIND_AC(k, type, m, top, low))
#define KIND_MATCH(k, type, m) (KIND_READ(k, type, m, KIND_TOP(k), KIND_LOW(k)))

#ifdef KNOWS_KINDS
/* The field names above and the order of the scan types in Plan. */
enum { MEANS, FIRST, LAST, EVERYTHING };
typedef struct {
	unsigned char code, symbol, plain;
} Meaning;

static int
jpeg_kind_match(unsigned kind, unsigned type, const Meaning *m)
{
	return KIND_MATCH(kind, type, *m);
}
#else
_Static_assert(MEANS == 0 && FIRST == 1 && LAST == 2 && EVERYTHING == 3,
	"the order of the scans is part of the meaning of each kind");

/* An occurrence and a kind are chosen independently. The slot of
 * the kind is -1 until it leaves the mask of unprocessed entries.
 * Every occurrence of the watched kind is in that same slot. */
anything(any_kind);
anything(any_used);
#define KIND_WATCH (any_kind & 511)
#define KIND_SLOT (any_used & 511)
#define KIND_PENDING(from, mask) ((unsigned) (KIND_WATCH - (from)) < 16 && ((mask) >> (KIND_WATCH & 15) & 1))
#define KIND_LIVE(counts, from) (KIND_WATCH >= (from) && (counts)[KIND_WATCH] != 0)
#define KIND_FOUND(used, n, at) ((at) >= 0 && (at) < (n) && (used)[at].kind == KIND_WATCH)
#define KIND_SEEN(used, counts, from, mask, n, at) ( \
	(KIND_PENDING(from, mask) ? KIND_LIVE(counts, from) && (at) == -1 : \
	KIND_LIVE(counts, from) ? KIND_FOUND(used, n, at) : (at) == -1))
#define KIND_ENTRY(used, i, type, at) ((used)[i].kind < 512 && \
	KIND_MATCH((used)[i].kind, type, (used)[i].meaning) && ((used)[i].kind != KIND_WATCH || (at) == (i)))
#define KIND_ALL(used, counts, from, mask, type, n, at) ( \
	KIND_SEEN(used, counts, from, mask, n, at) && (KIND_SLOT >= (n) || KIND_ENTRY(used, KIND_SLOT, type, at)))
#ifdef VALUES
#define KIND_GIVES(...) gives(__VA_ARGS__)
#else
#define KIND_GIVES(...)
#endif
#endif

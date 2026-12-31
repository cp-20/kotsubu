/* The entry written for one arbitrary kind. A number of kinds
 * can share a symbol, so we keep the last slot, not the symbol's
 * first use. The independent slot in ISSUED_SINCE establishes
 * that each relevant store was included. */
#pragma once

typedef struct {
	int numbered, slot;
	uint32_t prefix;
} IssuedCode;

#define ISSUED_FOR(used, i, number) ((used)[i].meaning.code == (number) && (used)[i].kind % 512 == KIND_WATCH)
#define ISSUED_SINCE(used, i, number, last) (KIND_SLOT >= (i) || !ISSUED_FOR(used, KIND_SLOT, number) || (last) >= KIND_SLOT)
#define ISSUED_BITS(used, last, prefix, bits) ((used)[last].meaning.plain > 16 || !SENT_VALID(prefix) || \
	SENT_PREFIX(prefix, (used)[last].meaning.plain, (bits)[KIND_WATCH]))
#define ISSUED_END(used, i, number, bits, start, got) ( \
	(got).slot >= -1 && (got).slot < (i) && \
	(!(got).numbered || ISSUED_SINCE(used, i, number, (got).slot)) && \
	((got).slot == -1 ? (bits)[KIND_WATCH] == (start) : \
		(got).numbered && ISSUED_FOR(used, (got).slot, number) && ISSUED_BITS(used, (got).slot, (got).prefix, bits)))
#define ISSUED_FROM(used, of, got) ((got).slot == -1 || (got).prefix == (of)[(used)[(got).slot].meaning.symbol])

#ifdef VALUES
#define ISSUED_GIVES(...) gives(__VA_ARGS__)
#else
#define ISSUED_GIVES(...)
#endif

/* The entry written for one arbitrary kind. A number of kinds
 * can share a symbol, so we keep the last slot, not the symbol's
 * first use. The independent slot in ISSUED_SINCE establishes
 * that each relevant store was included. */
#pragma once

typedef struct {
	int numbered, slot;
	uint32_t prefix;
	uint64_t frequency;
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

/* Several kinds may use the same symbol. Sum their frequencies in a
 * wider word, and check the implementation's low 32 bits. The two
 * rows of the list are chosen independently of the watched kind. */
anything(any_code_row);
anything(any_other_row);
#define CODE_ROW (1 + (any_code_row & 255))
#define OTHER_ROW (1 + (any_other_row & 255))
#define HAS_SLOT(used, n, number) (KIND_SLOT < (n) && (used)[KIND_SLOT].meaning.code == (number))
#define SLOT_SYMBOL(used) ((used)[KIND_SLOT].meaning.symbol)
#define SLOT_COUNT(used, counts) ((counts)[(used)[KIND_SLOT].kind % 512])
#define FREQUENCY(used, n, number, counts, got) (!HAS_SLOT(used, n, number) || \
	((got).frequency >= SLOT_COUNT(used, counts) && (!(uint32_t) (got).frequency || (got).numbered)))
#define ADDED_FREQUENCY(used, i, n, number, counts, of, sum) ((sum) <= 0xffffffffull * (i) && \
	(!HAS_SLOT(used, n, number) || ((of)[SLOT_SYMBOL(used)] == (uint32_t) (sum) && \
		(KIND_SLOT >= (i) || (sum) >= SLOT_COUNT(used, counts)))))

#define LIST_SYMBOL(list, row) ((uint8_t) (list)[row])
#define TAKEN(list, of, n, row) ((row) > (n) || ((list)[row] >= 256 && !(of)[LIST_SYMBOL(list, row)]))
#define LIST_DISTINCT(list, of, n) (TAKEN(list, of, n, CODE_ROW) && TAKEN(list, of, n, OTHER_ROW) && \
	(CODE_ROW > (n) || OTHER_ROW > (n) || CODE_ROW == OTHER_ROW || \
		LIST_SYMBOL(list, CODE_ROW) != LIST_SYMBOL(list, OTHER_ROW)))
#define LIST_POSITION(list, of, n, symbol, at, sum) ((at) >= 0 && (at) <= (n) && \
	((at) == 0 ? (of)[symbol] == (uint32_t) (sum) : \
		(uint32_t) (sum) && !(of)[symbol] && (list)[at] == (uint64_t) (uint32_t) (sum) * 256 + (symbol)) && \
	(CODE_ROW > (n) || LIST_SYMBOL(list, CODE_ROW) != (symbol) || CODE_ROW == (at)))
#define HAS_FREQUENCY(used, n, number, i, list, of, many, at, sum) (!HAS_SLOT(used, n, number) || \
	(LIST_POSITION(list, of, many, SLOT_SYMBOL(used), at, sum) && \
		(KIND_SLOT >= (i) || !(uint32_t) (sum) || (at) || (many) == 256)))

/* A row cannot add a symbol with no contributing slot. The
 * choice of this row is independent of the watched kind. */
#define LIST_ORIGIN(list, many, used, number, source, until) (CODE_ROW > (many) ? (source) == -1 : \
	(source) >= 0 && (source) < (until) && (used)[source].meaning.code == (number) && \
	(used)[source].meaning.symbol == LIST_SYMBOL(list, CODE_ROW))

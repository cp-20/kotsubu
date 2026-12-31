/* At the two calls that write one group, relate the masks, tokens and
 * frequency counters to the same rectangle. If no other header was
 * tried, compare an arbitrary output byte and code through reallocation. */
#pragma once

anything(any_index_entry);

#define INDEX_ENTRY (any_index_entry & (COUNTS_ALL - 1))
#define INDEX_BYTE ((size_t) any_reserved_byte)
#define INDEX_SAVED(out, end) (INDEX_BYTE < (end) ? (out)->data[INDEX_BYTE] : 0)
#define INDEX_RECORDS(from, count) (TOKENS_SAY(v->tokens, n, (unsigned) w) && SAID(n, count) && \
	WORD_KEPT(from, 0) && COUNTED_KEPT(from, 0))

#define write_index_start(cursor_, uses_, symbols_, table_) ({ \
	__CPROVER_assert((cursor_) == &b && b.out == out->data + begun && b.bits == head.bits && b.used == head.used && \
		INDEX_SAVED(out, begun) == earlier, "the code header continues the palette bit stream"); \
	__CPROVER_assert((uses_) == d->t.uses && (symbols_) == symbols && (table_) == d->table && \
		INDEX_RECORDS((const Item *) items.data, items.size / sizeof(Item)) && COUNTS_SAY(d->t.uses, items.size / sizeof(Item)), "the code header counts the tokens of this rectangle"); \
	write_index_start(cursor_, uses_, symbols_, table_); \
})

#define write_last_items(to_, room_, b_, table_, items_, count_) ({ \
	__CPROVER_assert((items_) == (const Item *) items.data && (count_) * sizeof(Item) == items.size && \
		INDEX_RECORDS(items_, count_), "write the recorded list of indices and copies in full"); \
	__CPROVER_assert((to_) == out->data + start + f.size && (room_) == out->room - start - f.size && (table_) == d->table && \
		(b_).bits == f.rest.bits && (b_).used == f.rest.used, "the last items use the table and partial byte of the selected header"); \
	__CPROVER_assert(!single || (f.size == original && (b_).bits == pending && (b_).used == used), \
		"the original partial byte survives when no alternative was tried"); \
	__CPROVER_assert(!single || (table_)[INDEX_ENTRY] == entry, "the item writer keeps each code selected by the single group"); \
	__CPROVER_assert(!single || INDEX_SAVED(out, start + original) == saved, "the palette header retains every complete byte"); \
	write_last_items(to_, room_, b_, table_, items_, count_); \
})

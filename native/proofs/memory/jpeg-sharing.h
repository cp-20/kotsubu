/* A raw token has a field of plain bits without a prefix. A trial
 * merge can change the table number of a symbol but neither the
 * symbol, its kind, nor its count of plain bits. */
#pragma once

#define RAW_DONE(used, n, bits, start, last) ((last) >= -1 && (last) < (n) && \
	ISSUED_SINCE(used, n, 4, last) && ((last) < 0 ? (bits)[KIND_WATCH] == (start) : \
		ISSUED_FOR(used, last, 4) && ISSUED_BITS(used, last, 0u, bits)))

#define MERGED_NUMBER(code, c, until) ((code) == (c) + 1 && KIND_SLOT < (until) ? (c) : (code))
#define MERGED_AT(u, was, c, until) ((u).kind == (was).kind && \
	(u).meaning.code == MERGED_NUMBER((was).meaning.code, c, until) && \
	(u).meaning.symbol == (was).meaning.symbol && (u).meaning.plain == (was).meaning.plain)
#define MERGED_THROUGH(u, n, was, c, until) (KIND_SLOT >= (n) || MERGED_AT((u)[KIND_SLOT], was, c, until))

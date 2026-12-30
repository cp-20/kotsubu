/* Where blocks of compressed data end */
#pragma once
#include "deflate-blocks.h"
#ifdef CBMC
#include "proofs/memory/cuts.h"
#endif

/* Like write_block(), but with several blocks if that is shorter, because what comes later
 * has other literals or matches. `list` and `uses` have something else afterwards. */
int write_parts(Block *b, const uint8_t *from, size_t n, int last RECORD_BLOCK(size_t base, size_t finish, BlockCall *sent))
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_BLOCK(b) && b->first == 0 && b->first_literal == 0 && (last == 0 || last == 1) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(CUT_INPUT(b, base, finish) && (!from || n == finish - base) && object(sent, sizeof(BlockCall)))
	writes(*sent, whole(b->list), b->first, b->first_literal, b->count, b->literal_count, b->run)
	writes(b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))
	gives(!returned || FLUSHED(&b->bits))
	gives(!returned || (sent->sequence == before(b->count) && sent->literal == before(b->literal_count) && sent->last == last && (!from || sent->bytes == n)))
);

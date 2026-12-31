/* A first-scan end needs up to 15 plain bits. Its leading one
 * is implicit. The second word, when present, carries only the
 * low bits that did not fit in the first one. */
#pragma once
#include "jpeg-end-tokens.h"

#define JOIN_BITS(t) ((t)[0] >> 12)
#define JOIN_EXTRA(t) (JOIN_BITS(t) > 8 ? JOIN_BITS(t) - 8 : 0)
#define JOIN_LOWER(t) (JOIN_EXTRA(t) ? (t)[1] & 255 : 0)
#define JOIN_COUNT(t) (((256 + ((t)[0] & 255)) << JOIN_EXTRA(t)) + JOIN_LOWER(t))
#define JOIN_END(t, count) (((t)[0] & 0xf00) == 0 && \
	(JOIN_EXTRA(t) == 0 ? END_RUN_SAYS((t)[0], 8, count) : \
		((t)[1] >> 8) == 15 + 16 * (JOIN_EXTRA(t) - 1) && \
		JOIN_LOWER(t) < 1 << JOIN_EXTRA(t) && JOIN_COUNT(t) == (count)))

/* Proof: separate */
static uint16_t *
store_join_run(uint16_t *to, int blocks)
PROMISE(
	needs(object(to, 4) && blocks >= 1 && blocks <= 65535)
	writes(bytes(to, 4))
	gives(returned == to + 1 + (blocks >= 512))
	gives(JOIN_END(to, blocks))
)
{
	return put_run(to, blocks);
}

/* Check the order and extent of each copy, lookup and replacement. */
#define next_odd(list_, start_, stop_) ({ \
	__CPROVER_assert((list_) == l && (start_) == consumed && (stop_) == l->count, \
		"the search covers the remaining initial slots"); \
	next_odd(list_, start_, stop_); \
})

#define memcpy(out_, in_, bytes_) do { \
	__CPROVER_assert((out_) == room + written && (in_) == (const uint16_t *) l->tokens + consumed && \
		(bytes_) == (size_t) (until - consumed) * 2, "copy just the unchanged initial tokens in their original order"); \
	memcpy(out_, in_, bytes_); \
	written += until - consumed; \
	consumed = until + (until < l->count); \
} while (0)

#define block_with(list_, rank_, start_, stop_) ({ \
	__CPROVER_assert(!small && (list_) == l && (rank_) == i && (start_) == block && (stop_) == &last, \
		"full bands look up the block at the current initial slot"); \
	located = block_with(list_, rank_, start_, stop_); \
	located; \
})

#define put_odd_level(out_, list_, rank_, data_, square_, index_, shift_) ({ \
	__CPROVER_assert(level_here && (out_) == room + written && (list_) == l && (rank_) == i && \
		(data_) == b && (square_) == first + located && (index_) == position && (shift_) == p->low, \
		"the replacement level uses the right square coefficient and shift"); \
	const int size_ = put_odd_level(out_, list_, rank_, data_, square_, index_, shift_); \
	written += size_; \
	finished = 1; \
	size_; \
})

#define blocks_of(list_, rank_, cursor_) ({ \
	__CPROVER_assert(!level_here && (list_) == l && (rank_) == i && (cursor_) == &end, \
		"the end count belongs to this initial slot"); \
	pending = blocks_of(list_, rank_, cursor_); \
	finished = pending == 0; \
	pending; \
})

#define put_run(out_, n_) ({ \
	__CPROVER_assert(pending > 0 && (n_) == pending && (out_) == room + written, \
		"only a nonempty run appends its exact length to the initial tokens"); \
	uint16_t *const stop_ = store_join_run(out_, n_); \
	written += 1 + (pending > 511); \
	finished = 1; \
	stop_; \
})

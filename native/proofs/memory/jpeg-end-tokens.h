/* End-of-band runs. Read the number of blocks from the size in the
 * high nibble of the kind and the low bits of the token. The intervening
 * bits must be zero, including unused space in a refinement token. */
#pragma once

#define END_SIZE(token, offset) ((uint32_t) (token) >> ((offset) + 4))
#define END_TAIL(token, offset) ((uint32_t) (token) & ((1u << ((offset) + 4)) - 1))
#define END_RUN_SAYS(token, offset, blocks) (END_SIZE(token, offset) <= 15 && \
	END_TAIL(token, offset) < (1u << END_SIZE(token, offset)) && \
	(1u << END_SIZE(token, offset)) + END_TAIL(token, offset) == (uint32_t) (blocks))

/* The initial tokens are the halves of 32-bit words. Give the
 * caller the exact selected half and preserve the other one, even
 * when its slot is not on the list of end records. */
#define RUN_HALF(v, half) ((uint16_t) ((v) >> (16 * (half))))
#define END_HALF(l, i) RUN_HALF((l)->tokens[(i) / 2], (i) & 1)

/* Proof: separate */
static void
store_short_run(uint32_t *pair, unsigned half, int blocks)
PROMISE(
	needs(object(pair, sizeof(*pair)) && half <= 1 && blocks > 0 && blocks <= 511)
	writes(*pair)
	gives(END_RUN_SAYS(RUN_HALF(*pair, half), 8, blocks))
	gives(RUN_HALF(*pair, 1 - half) == RUN_HALF(before(*pair), 1 - half))
)
{
	uint16_t *const to = (uint16_t *) pair + half;
	const uint16_t *const stop = put_run(to, blocks);
	__CPROVER_assert(stop == to + 1, "an initial run of at most 511 blocks takes one word");
}

#define put_run(dst_, value_) do { \
	uint32_t *const pair_ = &l->tokens[index / 2]; \
	__CPROVER_assert(single && (dst_) == (uint16_t *) pair_ + (index & 1) && (value_) == count, \
		"the selected initial end receives the original short count"); \
	store_short_run(pair_, index & 1, value_); \
} while (0)

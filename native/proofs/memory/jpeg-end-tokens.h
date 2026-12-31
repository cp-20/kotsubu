/* End-of-band runs. Read the number of blocks from the size in the
 * high nibble of the kind and the low bits of the token. The intervening
 * bits must be zero, including unused space in a refinement token. */
#pragma once

#define END_SIZE(token, offset) ((uint32_t) (token) >> ((offset) + 4))
#define END_TAIL(token, offset) ((uint32_t) (token) & ((1u << ((offset) + 4)) - 1))
#define END_RUN_SAYS(token, offset, blocks) (END_SIZE(token, offset) <= 15 && \
	END_TAIL(token, offset) < (1u << END_SIZE(token, offset)) && \
	(1u << END_SIZE(token, offset)) + END_TAIL(token, offset) == (uint32_t) (blocks))

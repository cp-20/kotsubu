/* This is only for the proofs, see ../proofs/memory/vp8.h. No file of the package needs it.
 *
 * It has the functions of tokens.h with more promises: they read the right levels. */
#define VP8_SAYS
#include "tokens.h"

/* The contexts for the next macroblocks. The blocks in the last row count for those below, and
 * the ones in the last column for those on the right. Without a block for the first levels, the
 * last one of these stays. */
static void
full_blocks(uint64_t *above, uint64_t *left, Found found, int large)
PROMISE(
	needs(object(above, sizeof(*above)) && object(left, sizeof(*left)) && large >= 0 && large <= 1 && found == said_blocks.found)
	writes(*above, *left)
	gives(*above == (large ? VP8_FULL & 1 : before(*above) & 1) + (VP8_FULL >> 24 & 0x154) + (VP8_FULL >> 4 & (VP8_BIT(17) | VP8_BIT(18) | VP8_BIT(21) | VP8_BIT(22))))
	gives(*left == (large ? VP8_FULL & 1 : before(*left) & 1) + (VP8_FULL >> 6 & VP8_COLUMN(1)) + (VP8_FULL >> 2 & (VP8_BIT(17) | VP8_BIT(19) | VP8_BIT(21) | VP8_BIT(23))))
)
{
	keep_full(above, left, found, large);
}

/* The prover only sees functions that something can call. */
void *const vp8_level_functions[] = { level_tables, read_slowly, read_quickly, full_blocks };

/* This is only for the proofs, see ../proofs/memory/vp8.h. No file of the package needs it.
 *
 * It has the functions of decoder.c with more promises: they read the right levels. */
#define VP8_SAYS
#define VP8_MODES_SAYS
#include "decoder.c"

/* The contexts for the next macroblocks. The blocks in the last row count for those below, and
 * the ones in the last column for those on the right. Without a block for the first levels, the
 * last one of these stays. */
static void
full_blocks(uint64_t *above, uint64_t *left, Found found, int large)
PROMISE(
	needs(object(above, sizeof(*above)) && object(left, sizeof(*left)) && large >= 0 && large <= 1 && found == said_blocks.found)
	writes(*above, *left)
	gives(*above == VP8_ABOVE(VP8_KEEP(large, before(*above), VP8_FULL)) && *left == VP8_LEFT(VP8_KEEP(large, before(*left), VP8_FULL)))
)
{
	keep_full(above, left, found, large);
}

/* The prover only sees functions that something can call. */
void *const vp8_level_functions[] = { full_blocks, vp8_more };

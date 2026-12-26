/* Only the proofs of the numbers, modes and header of a key frame use this file. */
#define VP8_SAYS
#define VP8_MODES_SAYS
#include "decoder.c"

/* With the start of the data and both offsets of the partition. */
static void
vp8_start_partition(Bools *b, const uint8_t *data, uint32_t at, uint32_t end)
PROMISE(
	needs(object(b, sizeof(*b)) && at <= end && end <= 1u << 28 && object(data, end))
	writes(*b)
	gives(points(b->data, data) && b->at == at && b->end == end)
	gives(b->value == 1ull << 63 && b->range == 255 && b->missing == (at == end))
)
{
	*b = start_bools(data, at, end);
}

void *const vp8_mode_functions[] = { vp8_start_partition, next_bool, next_bits, next_signed };

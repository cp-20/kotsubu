#ifdef CBMC
/* The result if png_orientation() may end here, or -1 */
static int turn_ended;
#define TURN_WRITES turn_ended
#define TURN_ENDS_AS(gives, returned) gives((returned) == turn_ended)
#endif
#include "png-chunks.h"
#include "exif.h"
#ifdef CBMC
#include "proofs/memory/png-info.h"
/* It gets all data of the chunk, and nothing else. */
#define exif_orientation(start, length) (__CPROVER_assert((start) == data + at + 8 && (length) == PNG_NUMBER(data + at, 0) && png_info_look(data + at, size - at) == 2, \
	"read the data of this chunk"), turn_ended = exif_orientation(start, length))
#endif

int
png_orientation(const uint8_t *data, size_t size)
{
	size_t at = 8, n;
	only_proof(turn_ended = -1;)
	while ((n = chunk_size(data, size, at)) && chunk_type(data + at) != IEND)
	LOOP(
		writes(at, n, turn_ended)
		keeps(at >= 8 && (at == 8 || at <= size) && turn_ended == -1)
		lessens(size - at)
	)
	{
		only_proof(__CPROVER_assert(png_info_look(data + at, size - at) == (chunk_type(data + at) == EXIF ? 2 : 0), "look at the next chunk");)
		if (chunk_type(data + at) == EXIF)
			return exif_orientation(data + at + 8, n - EMPTY_CHUNK);
		only_proof(__CPROVER_assert(n == 12 + PNG_NUMBER(data + at, 0), "the next chunk is behind this one");)
		at += n;
	}
	only_proof(__CPROVER_assert(at > size || png_info_look(data + at, size - at) == 1, "stop at the end");)
	only_proof(turn_ended = at > size || png_info_look(data + at, size - at) == 1 ? 0 : -1;)
	return 0;
}

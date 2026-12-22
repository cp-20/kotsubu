/* Assemble complete VP8L tokens in Wasm i64 registers. Only the encoder's
 * hot loop uses the wider register, keeping libwebp's public and private
 * structs, buffer growth and byte order unchanged.
 */
#pragma once
#include <stdint.h>
#include <string.h>
#include "src/utils/bit_writer_utils.h"

_Static_assert(VP8L_WRITER_BITS == 16, "requires the wasm32 libwebp writer");

typedef struct {
	uint64_t bits;
	unsigned used;
	uint8_t *cursor;
} TokenWriter;

/* Append 0..60 low bits. At most 31 + 60 bits are live. When two words
 * are emitted, recover the high bits directly from the new token.
 */
static inline int
put_token(VP8LBitWriter *bw, TokenWriter *local, uint64_t token, unsigned len)
{
	uint64_t bits = local->bits | (token << local->used);
	unsigned used = local->used + len;

	if (used >= 32) {
		unsigned words = used >> 5;
		if (bw->end - local->cursor >= 8) {
			/* Wasm is little-endian and allows unaligned stores.
			 * A speculative high word is overwritten on the next
			 * write or stays outside the returned byte count. */
			memcpy(local->cursor, &bits, 8);
			local->cursor += 4 * words;
		}
		else {
			/* Near the allocation boundary, use the library's own
			 * growth and error path, one 16-bit word at a time. */
			uint64_t remaining = bits;
			bw->cur = local->cursor;
			for (unsigned i = 0; i < words * 2; ++i) {
				bw->bits = (uint16_t) remaining;
				bw->used = 16;
				VP8LPutBitsFlushBits(bw);
				if (bw->error)
					return 0;
				remaining >>= 16;
			}
			local->cursor = bw->cur;
		}
		used &= 31;
		bits = words == 1 ? bits >> 32 : token >> (len - used);
	}
	local->bits = bits;
	local->used = used;
	return 1;
}

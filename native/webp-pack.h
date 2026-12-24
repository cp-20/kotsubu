/* Assemble complete VP8L tokens in Wasm i64 registers. Only the encoder's
 * hot loop uses the wider register, keeping libwebp's public and private
 * structs, buffer growth and byte order unchanged.
 */
#pragma once
#include <stdint.h>
#include <string.h>
#include "src/dsp/lossless_common.h"
#include "src/enc/backward_references_enc.h"
#include "src/utils/bit_writer_utils.h"
#include "src/utils/huffman_encode_utils.h"
#include "contracts.h"

_Static_assert(VP8L_WRITER_BITS == 16, "requires the wasm32 libwebp writer");

/* In promises: the library has a code for n symbols, and none is longer than
 * this. */
anything(any_symbol);
#define CODE(c, n) (object((c).code_lengths, n) && object((c).codes, sizeof(uint16_t) * (n)) && (c).num_symbols == (n) && \
	whichever(any_symbol, n, (c).code_lengths[any_symbol] <= MAX_ALLOWED_CODE_LENGTH))
/* A token has a color, a number of the color cache, or a length and a distance. */
#define TOKEN(v, cached) ((v)->mode == kLiteral || ((v)->mode == kCacheIdx && (v)->argb_or_distance < (cached)) || \
	((v)->mode == kCopy && (v)->len >= 1 && (v)->len <= MAX_LENGTH && (v)->argb_or_distance >= 1 && (v)->argb_or_distance <= 1 << WINDOW_SIZE_BITS))

/* The code of a symbol, and how many bits it has
 * Proof: choose */
static inline uint64_t
code_of(const HuffmanTreeCode *c, unsigned symbol, unsigned *len)
PROMISE(
	needs(object(c, sizeof(*c)) && object(len, sizeof(*len)))
	needs(CODE(*c, c->num_symbols) && c->num_symbols >= 1 && symbol < (unsigned) c->num_symbols && choose(any_symbol, symbol))
	writes(*len)
	gives(*len <= MAX_ALLOWED_CODE_LENGTH && returned <= UINT16_MAX)
)
{
	*len = c->code_lengths[symbol];
	return c->codes[symbol];
}

/* The code of a length or a distance: a prefix, and further bits */
static inline uint64_t
run_code(const HuffmanTreeCode *c, int first, int n, unsigned *len)
{
	int prefix, extra, bits;
	VP8LPrefixEncode(n, &prefix, &extra, &bits);
	const uint64_t code = code_of(c, first + prefix, len) | (uint64_t) bits << *len;
	*len += extra;
	return code;
}

/* All bits of a token. A color has four codes of at most 15 bits. A copy has
 * two of them, and at most 10 + 18 further bits. The encoder clears the codes
 * for a single symbol. */
static inline uint64_t
token_bits(const HuffmanTreeCode *codes, const PixOrCopy *v, unsigned *len)
PROMISE(
	needs(object(codes, 5 * sizeof(*codes)) && object(v, sizeof(*v)) && object(len, sizeof(*len)))
	needs(CODE(codes[0], codes[0].num_symbols))
	needs(CODE(codes[1], NUM_LITERAL_CODES))
	needs(CODE(codes[2], NUM_LITERAL_CODES))
	needs(CODE(codes[3], NUM_LITERAL_CODES))
	needs(CODE(codes[4], NUM_DISTANCE_CODES))
	needs(codes[0].num_symbols >= NUM_LITERAL_CODES + NUM_LENGTH_CODES && codes[0].num_symbols <= NUM_LITERAL_CODES + NUM_LENGTH_CODES + (1 << MAX_COLOR_CACHE_BITS))
	needs(TOKEN(v, codes[0].num_symbols - (unsigned) (NUM_LITERAL_CODES + NUM_LENGTH_CODES)))
	writes(*len)
	gives(*len <= 60)
)
{
	if (PixOrCopyIsLiteral(v)) {
		unsigned green, red, blue, alpha;
		const uint64_t first = code_of(codes, PixOrCopyLiteral(v, 1), &green) | code_of(codes + 1, PixOrCopyLiteral(v, 2), &red) << green;
		const uint64_t second = code_of(codes + 2, PixOrCopyLiteral(v, 0), &blue) | code_of(codes + 3, PixOrCopyLiteral(v, 3), &alpha) << blue;
		*len = green + red + blue + alpha;
		return first | second << (green + red);
	}
	if (PixOrCopyIsCacheIdx(v))
		return code_of(codes, NUM_LITERAL_CODES + NUM_LENGTH_CODES + PixOrCopyCacheIdx(v), len);
	unsigned run, distance;
	const uint64_t first = run_code(codes, NUM_LITERAL_CODES, PixOrCopyLength(v), &run);
	const uint64_t second = run_code(codes + 4, 0, PixOrCopyDistance(v), &distance);
	*len = run + distance;
	return first | second << run;
}

typedef struct {
	uint64_t bits;
	unsigned used;
	uint8_t *cursor;
} TokenWriter;

/* In promises: the writer of the library has a buffer up to its end, and this
 * is a place in it. */
#define WRITER(bw, at) (together((bw)->end, (bw)->buf) && __CPROVER_w_ok((bw)->buf, moved((bw)->end, (bw)->buf)) && \
	together(at, (bw)->buf) && moved(at, (bw)->buf) <= moved((bw)->end, (bw)->buf))
#ifdef CBMC
extern uint32_t writer_room;     /* the size of the buffer: any number */
#endif

/* Append 0..60 low bits. At most 31 + 60 bits are live. When two words
 * are emitted, recover the high bits directly from the new token.
 *
 * The library asks whether cur + 2 > end, and C allows no such sum behind the
 * buffer, though nothing is there to read or write. So the proof has two more
 * bytes behind the end, which stay the same.
 * Proof: unwind put_token.0:5 */
static inline int
put_token(VP8LBitWriter *bw, TokenWriter *local, uint64_t token, unsigned len)
PROMISE(
	needs(writer_room >= 1 && writer_room <= 1 << 30)
	needs(object(bw, sizeof(*bw)) && object(local, sizeof(*local)) && object(bw->buf, writer_room + 2))
	needs(points(bw->end, bw->buf + writer_room))
	needs(within(bw->buf, local->cursor, bw->end))
	needs(len <= 60 && local->used <= 31)
	writes(*bw, *local, bytes(bw->buf, writer_room), heap)
	frees(bw->buf)
	gives(!returned || (local->used <= 31 && WRITER(bw, local->cursor)))
)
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

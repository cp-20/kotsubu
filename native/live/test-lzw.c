/* Exercise the offset decoder independently of a GIF container and WebP.
 * Compare to the decoder used by libnsgif. Only well-formed code streams
 * have a normative pixel result. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include "lzw.h"
#include "indices.h"

static uint32_t seed = 1583501;
static uint8_t stream[160000], expected[65536], actual[65536 + 16];

static unsigned
sample(void)
{
	seed ^= seed << 13;
	seed ^= seed >> 17;
	seed ^= seed << 5;
	return seed;
}

static void
push(unsigned code, unsigned bits, unsigned *pos)
{
	unsigned p = *pos / 8;
	code <<= *pos % 8;
	stream[p] |= code;
	stream[p + 1] |= code >> 8;
	stream[p + 2] |= code >> 16;
	*pos += bits;
}

static void
check(struct lzw_ctx *reference, unsigned base, unsigned count, int mode)
{
	unsigned clear = 1u << base, bits = base + 1;
	unsigned next = clear + 1, pos = 0;
	unsigned lengths[4096], previous = 0, decoded = 0;
	memset(stream, 0, sizeof(stream));
	push(clear, bits, &pos);
	for (unsigned i = 0; i < count; i++) {
		unsigned code = sample() & (clear - 1);
		if (next > clear + 1) {
			if (mode == 1 && next < 4096)
				code = next; /* repeated KwKwK case */
			if (mode == 2 || mode == 3)
				code = sample() % (next < 4096 ? next + 1 : next);
			if (code == clear || code == clear + 1)
				code = 0;
			if (mode == 3 && sample() % 67 == 0) {
				push(clear, bits, &pos);
				next = clear + 1;
				bits = base + 1;
				push(clear, bits, &pos);
				code = sample() & (clear - 1);
			}
		}
		if (next > clear + 1 && next < 4096)
			lengths[next] = previous + 1;
		previous = code < clear ? 1 : lengths[code];
		if (decoded + previous > sizeof(expected))
			break;
		decoded += previous;
		push(code, bits, &pos);
		if (next < 4096 && ++next == (1u << bits) && bits < 12)
			bits++;
	}
	push(clear + 1, bits, &pos);
	unsigned len = (pos + 7) / 8;
	uint8_t packed[1 + 2 * sizeof(stream) + 1];
	packed[0] = base;
	unsigned used = 1;
	for (unsigned i = 0; i < len;) {
		unsigned run = 1 + sample() % 255;
		if (run > len-i) run = len-i;
		packed[used++] = run;
		memcpy(packed + used, stream + i, run);
		i += run;
		used += run;
	}
	packed[used++] = 0;
	assert(lzw_decode_init(reference, base, packed, used, 1) == LZW_OK);
	unsigned n = 0;
	lzw_result r;
	do {
		uint32_t got;
		const uint8_t *data;
		r = lzw_decode(reference, &data, &got);
		assert(n + got <= sizeof(expected));
		memcpy(expected+n, data, got);
		n += got;
	} while (r == LZW_OK);
	assert(r == LZW_EOI_CODE && n > 0 && n == decoded);
	assert(unpack_indices(packed, used, actual, n));
	assert(!memcmp(actual, expected, n));
	assert(!unpack_indices(packed, used-1, actual, n));
	if (n < 65536)
		assert(!unpack_indices(packed, used, actual, n+1));
}

int
main(void)
{
	struct lzw_ctx *reference;
	assert(lzw_context_create(&reference) == LZW_OK);
	unsigned cases = 0;
	for (unsigned base = 2; base <= 8; base++) {
		check(reference, base, 65536, 0);
		check(reference, base, 360, 1);
		cases += 2;
		for (unsigned i = 0; i < 100; ++i) {
			check(reference, base, 1 + sample() % 11000, 2);
			check(reference, base, 1 + sample() % 11000, 3);
			cases += 2;
		}
	}
	lzw_context_destroy(reference);
	printf("%u streams matched including width changes, clear and frozen tables\n", cases);
}

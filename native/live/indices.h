/* Fast GIF LZW for small complete frames. The dictionary is represented
 * by positions in the output, not prefix links. No frame data is modified
 * until a complete index buffer is available. */
#pragma once
#include <stdint.h>
#include <string.h>

enum { LIVE_PIXELS = 65536, LIVE_CODES = 100000, LIVE_PAD = 16 };

static int
unpack_indices(const uint8_t *src, size_t size, uint8_t *out, unsigned pixels)
{
	if (!pixels || pixels > LIVE_PIXELS || size < 3 || src[0] < 2 || src[0] > 8)
		return 0;
	/* GIF inserts a size byte before every 1..255-byte sub-block. Flatten
	 * just this subframe before reading variable-width little-endian codes. */
	uint8_t data[LIVE_CODES + 4];
	unsigned len = 0;
	for (size_t p = 1;;) {
		if (p >= size)
			return 0;
		unsigned n = src[p++];
		if (!n)
			break;
		if (n > size - p || len + n > LIVE_CODES)
			return 0;
		memcpy(data + len, src + p, n);
		p += n;
		len += n;
	}
	memset(data + len, 0, 4);
	const unsigned clear = 1u << src[0], first = src[0] + 1;
	unsigned bits = first, mask = (1u << bits) - 1;
	unsigned starts[4097], next = clear + 1, written = 0, bit = 0;
	while (written < pixels) {
		if (bit + bits > len * 8)
			return 0;
		uint32_t word;
		memcpy(&word, data + (bit >> 3), 4);
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
		word = __builtin_bswap32(word);
#endif
		unsigned code = (word >> (bit & 7)) & mask;
		bit += bits;

		if (code == clear) {
			bits = first;
			mask = (1u << bits) - 1;
			next = clear + 1;
			continue;
		}
		if (code == clear + 1 || code > next)
			return 0;
		/* The first literal seeds starts[clear+2]. Thereafter entry c
		 * is the preceding phrase followed by the next phrase's first
		 * byte. Its inclusive range is [starts[c], starts[c+1]]. */
		if (next < 4096) {
			starts[++next] = written;
			if (next > mask && bits < 12) {
				bits++;
				mask = (1u << bits) - 1;
			}
		}
		if (code < clear) {
			out[written++] = (uint8_t) code;
			continue;
		}
		unsigned start = starts[code], end = starts[code + 1];
		unsigned run = end + 1 - start;
		if (run > pixels - written)
			return 0;
		if (end == written) /* KwKwK: first byte of the previous phrase. */
			out[written] = out[start];
		/* The buffer belongs to this decoder, with LIVE_PAD bytes after
		 * the last index. Snapshot short overlapping phrases in one load.
		 * Only 'run' bytes are ever committed. */
		if (run <= 16) {
			uint8_t tmp[16];
			memcpy(tmp, out + start, 16);
			memcpy(out + written, tmp, 16);
		} else {
			memmove(out + written, out + start, run);
		}
		written += run;
	}
	return 1;
}

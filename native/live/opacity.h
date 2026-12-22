/* Included after the pinned libwebp VP8L writer. Emit the ALPH green
 * plane with one Huffman table and two spatial distances. No alpha
 * quantization. Other formats and large rectangles keep the generic writer. */
#include <wasm_simd128.h>

static inline int
same_bytes(const uint8_t *a, const uint8_t *b, int length)
{
	int n = 0;
	while (n + 16 <= length) {
		v128_t x = wasm_v128_load(a + n), y = wasm_v128_load(b + n);
		unsigned mask = wasm_i8x16_bitmask(wasm_i8x16_ne(x, y));
		if (mask)
			return n + __builtin_ctz(mask);
		n += 16;
	}
	while (n < length && a[n] == b[n])
		n++;
	return n;
}

static inline uint32_t
read_four(const uint8_t *p)
{
	uint32_t u;
	memcpy(&u, p, 4);
	return u;
}

enum { LIVE_ALPHA_MAX = 65536, LIVE_LITERALS = 256 + NUM_LENGTH_CODES };

static int
encode_plane(VP8LBitWriter *bw, const uint8_t *plane, int w, int n)
{
	uint16_t symbols[LIVE_ALPHA_MAX];
	uint32_t hist[LIVE_LITERALS] = { 0 };
	int count = 0;
	for (int i = 0; i < n;) {
		const uint8_t *at = plane + i;
		int length = 0, horizontal = 0;
		if (i > 0 && i + 4 <= n) {
			uint32_t key = read_four(at);
			int m = n - i < MAX_LENGTH ? n - i : MAX_LENGTH;
			if (i >= w && key == read_four(at - w))
				length = same_bytes(at, at - w, m);
			if (key == read_four(at - 1) && length < m) {
				int run = same_bytes(at, at - 1, m);
				if (run > length) {
					length = run;
					horizontal = 1;
				}
			}
		}
		if (length) {
			int code, bits;
			VP8LPrefixEncodeBits(length, &code, &bits);
			hist[256 + code]++;
			symbols[count++] = (uint16_t) (0x8000 | (horizontal << 12) | length);
			i += length;
		} else {
			++hist[*at];
			symbols[count++] = *at;
			i++;
		}
	}

	uint8_t lengths[LIVE_LITERALS] = { 0 }, rle[LIVE_LITERALS];
	uint16_t bits[LIVE_LITERALS];
	HuffmanTree nodes[3 * LIVE_LITERALS];
	HuffmanTreeToken tokens[LIVE_LITERALS];
	HuffmanTreeCode tree = { LIVE_LITERALS, lengths, bits };
	VP8LCreateHuffmanTree(hist, 15, rle, nodes, &tree);
	StoreHuffmanCode(bw, nodes, tokens, &tree);
	ClearHuffmanTreeIfOnlyOneSymbol(&tree);
	/* R, B, A use the single symbol zero. Distance symbols 0 and 1
	 * encode one row above and the previous pixel, respectively. */
	VP8LPutBits(bw, 0x013111, 24);
	for (int i = 0; i < count; ++i) {
		if (symbols[i] < 256)
			VP8LPutBits(bw, bits[symbols[i]], lengths[symbols[i]]);
		else {
			int code, nbits, extra;
			VP8LPrefixEncode(symbols[i] & 4095, &code, &nbits, &extra);
			extra |= ((symbols[i] >> 12) & 1) << nbits;
			int depth = lengths[256 + code];
			VP8LPutBits(bw, ((uint32_t) extra << depth) | bits[256 + code], depth + nbits + 1);
		}
	}
	return !bw->error;
}

int
live_alpha(const uint8_t *alpha, int w, int h, uint8_t **out, size_t *size)
{
	int n = w * h;
	VP8LBitWriter bw;
	if (n <= 0 || n > LIVE_ALPHA_MAX || !VP8LBitWriterInit(&bw, 64 + (n >> 3)))
		return 0;
	/* Losslessly compressed ALPH without filters, followed by the three
	 * VP8L flags: no transforms, no color cache and one prefix group. */
	VP8LPutBits(&bw, 1, 11);
	encode_plane(&bw, alpha, w, n);
	uint8_t *result = VP8LBitWriterFinish(&bw);
	if (bw.error) {
		VP8LBitWriterWipeOut(&bw);
		return 0;
	}
	*size = VP8LBitWriterNumBytes(&bw);
	if (*size > (size_t)n + 1) {
		result[0] = 0;
		memcpy(result + 1, alpha, n);
		*size = n + 1;
	}
	*out = result;
	return 1;
}

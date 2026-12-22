/* Shared bounded PNG input and BGRA packing. */
#include <libdeflate.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef __wasm_simd128__
#include <wasm_simd128.h>
#endif

static inline uint32_t
read_be32(const uint8_t *p)
{
	return (uint32_t) p[0] << 24 | (uint32_t) p[1] << 16 |
		(uint32_t) p[2] << 8 | p[3];
}

static inline uint32_t
chunk_crc(const uint8_t *p, size_t len)
{
	return libdeflate_crc32(0, p, len);
}

/* These chunks have no effect on decoded pixels. Never decompress
 * embedded text. Still check their bounds and CRC like the image data.
 */
static inline int
png_note(const uint8_t *tag, uint32_t len)
{
	return (len == 7 && !memcmp(tag, "tIME", 4)) ||
		(len >= 2 && !memcmp(tag, "tEXt", 4)) ||
		(len >= 4 && !memcmp(tag, "zTXt", 4)) ||
		(len >= 6 && !memcmp(tag, "iTXt", 4));
}

/* Reject a damaged critical chunk. Defer unusual layouts to the caller (-1). */
static int
collect_idat(uint8_t *p, size_t len, uint8_t **out, size_t *out_len)
{
	uint8_t *first = p;
	size_t total = 0;
	while (len >= 12 && !memcmp(p + 4, "IDAT", 4)) {
		uint32_t n = read_be32(p);
		if (n > len - 12)
			return 422;
		if (chunk_crc(p + 4, n + 4) != read_be32(p + 8 + n))
			return 422;
		total += n;
		p += 12 + n;
		len -= 12 + n;
	}
	const uint8_t *end = p;
	while (len > 12) {
		uint32_t n = read_be32(p);
		if (n > len - 12)
			return 422;
		if (!png_note(p + 4, n))
			return -1;
		if (chunk_crc(p + 4, n + 4) != read_be32(p + 8 + n))
			return 422;
		p += n + 12;
		len -= n + 12;
	}
	if (len != 12 || memcmp(p, "\0\0\0\0IEND", 8))
		return -1;
	if (read_be32(p + 8) != 0xae426082u || !total)
		return 422;
	/* Only after checking all chunks and ruling out fallback, compact
	 * IDAT in the private Wasm input copy. Each move ends before the
	 * next chunk header, even when the regions overlap.
	 */
	uint8_t *data = first + 8;
	if (end != first + total + 12) {
		size_t at = 0;
		for (const uint8_t *chunk = first; chunk != end;) {
			uint32_t n = read_be32(chunk);
			if (chunk != first)
				memmove(data + at, chunk + 8, n);
			chunk += n + 12;
			at += n;
		}
	}
	*out = data;
	*out_len = total;
	return 0;
}

static int
idat(uint8_t *p, size_t len, uint8_t *raw, size_t raw_len)
{
	uint8_t *data;
	size_t total;
	int status = collect_idat(p, len, &data, &total);
	if (status)
		return status;
	struct libdeflate_decompressor *decoder = libdeflate_alloc_decompressor();
	if (!decoder)
		return 413;
	size_t consumed;
	enum libdeflate_result result = libdeflate_zlib_decompress_ex(decoder,
		data, total, raw, raw_len, &consumed, NULL);
	libdeflate_free_decompressor(decoder);
	return result == LIBDEFLATE_SUCCESS && consumed == total ? 0 : 422;
}

static inline void
pack_bgra(const uint8_t *row, uint8_t *bgra, int w, int channels)
{
	int x = 0;
#ifdef __wasm_simd128__
	/* The extra four bytes of an RGB load are never selected. */
	for (; x + 4 <= w; x += 4) {
		const v128_t v = wasm_v128_load(row + x * channels);
		v128_t packed = channels == 4
			? wasm_i8x16_shuffle(v, v, 2, 1, 0, 3, 6, 5, 4, 7,
				10, 9, 8, 11, 14, 13, 12, 15)
			: wasm_i8x16_shuffle(v, wasm_i8x16_splat(-1),
				2, 1, 0, 16, 5, 4, 3, 16, 8, 7, 6, 16, 11, 10, 9, 16);
		wasm_v128_store(bgra + 4 * x, packed);
	}
#endif
	for (; x < w; x++) {
		const uint8_t *p = row + x * channels;
		bgra[4 * x] = p[2];
		bgra[4 * x + 1] = p[1];
		bgra[4 * x + 2] = p[0];
		bgra[4 * x + 3] = channels == 4 ? p[3] : 255;
	}
}

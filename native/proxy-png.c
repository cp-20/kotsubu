/* Go png.Encode writes non-interlaced images. Handle its common layouts
 * here and delegate other PNGs to libpng.
 */
#include "codec.h"
#include <zlib.h>
#include "png-block.h"
#ifdef PNG_PAETH
#include "paeth.h"
#endif

typedef struct {
	int w, h, depth, type, alpha, entries;
	uint8_t table[256][4];
} Header;

static int
ancillary(const Header *s, const uint8_t *tag, const uint8_t *data, uint32_t n)
{
	if (!memcmp(tag, "sBIT", 4)) {
		unsigned channels = s->type == 6 ? 4 : s->type == 4 ? 2 : s->type == 0 ? 1 : 3;
		if (n != channels)
			return 0;
		for (unsigned i = 0; i < n; i++)
			if (data[i] != (s->type == 3 ? 8 : s->depth))
				return 0;
		return 1;
	}
	if (png_note(tag, n))
		return 1;
	/* Older uploads include explicit sRGB white/red/green/blue
	 * coordinates and a nonstandard orientation chunk. Only handle
	 * the identity orientation and the standard chromaticities.
	 */
	if (n == 32 && !memcmp(tag, "cHRM", 4)) {
		static const uint32_t srgb[8] = {
			31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000
		};
		for (int i = 0; i < 8; i++)
			if (read_be32(data + 4 * i) != srgb[i])
				return 0;
		return 1;
	}
	if (!memcmp(tag, "bKGD", 4))
		return s->type == 3 ? n == 1 && data[0] < s->entries
							: n == (s->type == 0 || s->type == 4 ? 2u : 6u);
	return (n == 1 && !memcmp(tag, "orNT", 4) && data[0] == 1) ||
		(n == 1 && !memcmp(tag, "sRGB", 4) && data[0] <= 3) ||
		(n == 4 && !memcmp(tag, "gAMA", 4) && read_be32(data) == 45455) ||
		(n == 9 && !memcmp(tag, "pHYs", 4) && data[8] <= 1);
}

static int
profile_chunk(Image *img, const uint8_t *data, size_t length)
{
	const uint8_t *zero = memchr(data, 0, length);
	if (!zero || zero == data || zero - data > 79 ||
		(size_t) (zero - data) + 2 >= length || zero[1] != 0)
		return 415;
	size_t bytes = length - (zero - data) - 2;
	if (bytes > 2 * PROXY_ICC_LIMIT)
		return 415;

	struct libdeflate_decompressor *dec = libdeflate_alloc_decompressor();
	if (!dec)
		return 413;
	uint8_t profile[PROXY_ICC_LIMIT];
	size_t consumed, size;
	enum libdeflate_result result = libdeflate_zlib_decompress_ex(dec,
		zero + 2, bytes, profile, sizeof(profile), &consumed, &size);
	libdeflate_free_decompressor(dec);
	if (result != LIBDEFLATE_SUCCESS || consumed != bytes)
		return 415;
	return keep_rgb_profile(img, profile, size);
}

static int
header(Image *img, Header *s, size_t *start)
{
	const uint8_t *p = img->src;
	size_t len = img->len;
	if (len < 45 || memcmp(p, "\211PNG\r\n\032\n", 8))
		return 415;
	if (read_be32(p + 8) != 13 || memcmp(p + 12, "IHDR", 4) ||
		chunk_crc(p + 12, 17) != read_be32(p + 29))
		return 422;
	uint32_t w = read_be32(p + 16), h = read_be32(p + 20);
	int srgb = 0, profile_required = 0;
	if (!w || !h || w > 4096 || h > 4096 || len > (8u << 20))
		return 413;
	s->w = w;
	s->h = h;
	s->depth = p[24];
	s->type = p[25];
	s->alpha = s->type == 4 || s->type == 6;
	s->entries = 0;
	if (p[26] || p[27] || p[28] || s->type > 6 || s->type == 1 || s->type == 5)
		return 415;
	if (s->depth != 8 && !(s->depth == 16 && s->type != 3) &&
		!((s->type == 0 || s->type == 3) &&
			(s->depth == 1 || s->depth == 2 || s->depth == 4)))
		return 415;

	for (size_t pos = 33; pos + 12 <= len;) {
		uint32_t n = read_be32(p + pos);
		const uint8_t *tag = p + pos + 4;
		const uint8_t *data = tag + 4;
		/* A split IDAT need only have its header here. Both the batch
		 * collector and the progressive reader check its final extent. */
		if (!memcmp(tag, "IDAT", 4)) {
			if ((profile_required && !img->profile.size) || (srgb && img->profile.size))
				return 415;
			if (s->type == 3 && !s->entries)
				return 422;
			*start = pos;
			return 0;
		}
		if (n > len - pos - 12 || chunk_crc(tag, 4 + n) != read_be32(data + n))
			return 422;
		if (!memcmp(tag, "iCCP", 4)) {
			if (w * h < (1u << 20) || (s->type != 2 && s->type != 6))
				return 415;
			int status = profile_chunk(img, data, n);
			if (status)
				return status;
			pos += n + 12;
			continue;
		}
		if (!memcmp(tag, "sRGB", 4))
			srgb = 1;
		if (s->type == 3 && !memcmp(tag, "PLTE", 4)) {
			if (s->entries || !n || n % 3 || n > (3u << s->depth))
				return 422;
			s->entries = n / 3;
			for (int i = 0; i < s->entries; i++) {
				s->table[i][0] = data[3 * i + 2];
				s->table[i][1] = data[3 * i + 1];
				s->table[i][2] = data[3 * i];
				s->table[i][3] = 255;
			}
		}
		else if (s->type == 3 && !memcmp(tag, "tRNS", 4)) {
			if (s->alpha || !n || n > (unsigned) s->entries)
				return 422;
			s->alpha = 1;
			for (unsigned i = 0; i < n; i++)
				s->table[i][3] = data[i];
		}
		else if (!ancillary(s, tag, data, n)) {
			/* A profile takes precedence over its approximate gamma
			 * and chromaticities, irrespective of PNG chunk order. */
			if ((n == 32 && !memcmp(tag, "cHRM", 4)) ||
				(n == 4 && !memcmp(tag, "gAMA", 4)))
				profile_required = 1;
			else
				return 415;
		}
		pos += n + 12;
	}
	return 422;
}

static void
unfilter(uint8_t *row, const uint8_t *prev, int bytes, int step, int filter)
{
	if (filter == 2) {
		int i = 0;
		for (; i + 16 <= bytes; i += 16)
			wasm_v128_store(row + i, wasm_i8x16_add(
				wasm_v128_load(row + i), wasm_v128_load(prev + i)));
		for (; i < bytes; i++)
			row[i] += prev[i];
	}
	else if (filter == 1) {
		for (int i = step; i < bytes; i++)
			row[i] += row[i - step];
	}
	else if (filter == 3 || filter == 4) {
		for (int i = 0; i < bytes; i++) {
			int a = i < step ? 0 : row[i - step], b = prev[i];
			if (filter == 3)
				row[i] += (a + b) >> 1;
			else {
				int c = i < step ? 0 : prev[i - step];
				int x = abs(b - c), y = abs(a - c), z = abs(a + b - 2 * c);
				row[i] += x <= y && x <= z ? a : y <= z ? b : c;
			}
		}
	}
}

static int
expand(const Header *s, const uint8_t *row, uint8_t *dst, int channels)
{
	/* Keep the full big-endian previous row for PNG prediction. Match
	 * libpng's png_set_strip_16 only when emitting the BGRA pixels.
	 */
	if (s->depth == 16) {
		for (int x = 0; x < s->w; x++, row += 2 * channels, dst += 4) {
			dst[0] = channels >= 3 ? row[4] : row[0];
			dst[1] = channels >= 3 ? row[2] : row[0];
			dst[2] = row[0];
			dst[3] = s->alpha ? row[2 * (channels - 1)] : 255;
		}
		return 0;
	}
	if (channels >= 3) {
		pack_bgra(row, dst, s->w, channels);
		return 0;
	}
	for (int x = 0; x < s->w; x++, dst += 4) {
		if (s->type == 4) {
			dst[0] = dst[1] = dst[2] = row[2 * x];
			dst[3] = row[2 * x + 1];
			continue;
		}
		int bit = x * s->depth, max = (1 << s->depth) - 1;
		int index = (row[bit / 8] >> (8 - s->depth - bit % 8)) & max;
		if (s->type == 3) {
			if (index >= s->entries)
				return 422;
			memcpy(dst, s->table[index], 4);
		}
		else {
			dst[0] = dst[1] = dst[2] = index * (255 / max);
			dst[3] = 255;
		}
	}
	return 0;
}

static inline int
unpack_row(const Header *s, uint8_t *row, int stride, int step, int channels,
	int more, uint8_t *dst)
{
	if (row[-1] > 4)
		return 422;
#ifdef PNG_PAETH
	if (s->depth == 8 && channels >= 3 && row[-1] == 4 &&
		more && row[stride - 1] == 4) {
		paeth_pair(row, stride, s->w, channels);
		row[stride - 1] = 0;
	}
	else if (s->depth == 8 && channels >= 3 && row[-1] && row[-1] != 2)
		filter_row(row, stride, s->w, channels, row[-1]);
	else
#endif
		unfilter(row, row - stride, stride - 1, step, row[-1]);
	return expand(s, row, dst, channels);
}

/* 16 scanlines at a time. A legacy stamp may have several million
 * pixels even when its compressed payload is tiny. Keep one previous
 * scanline for prediction and hand each expanded row to the resizer. */
static int
stream_png(Image *img, const Header *s, size_t pos, int channels, int step, int stride)
{
	uint8_t *data;
	size_t size;
	int status = collect_idat(img->src + pos, img->len - pos, &data, &size);
	if (status)
		return status < 0 ? 415 : status;
	img->kernel = KERNEL_AREA;
	if ((status = prepare(img, s->w, s->h, 1, s->alpha)))
		return status;
	if (!img->filter)
		return 415;

	const int block = 16;
	img->scratch = malloc((block + 1) * stride + 16 + 4 * s->w);
	if (!img->scratch)
		return 413;
	uint8_t *raw = img->scratch;
	uint8_t *pixels = raw + (block + 1) * stride + 16;
	memset(raw, 0, stride);
	z_stream z = { 0 };
	z.next_in = data;
	z.avail_in = size;
	if (inflateInit(&z) != Z_OK)
		return 413;
	for (int y = 0; y < s->h && !status; y += block) {
		const int count = s->h - y > block ? block : s->h - y;
		const int last = y + count == s->h;
		z.next_out = raw + stride;
		z.avail_out = stride * count + last;
		int result = inflate(&z, last ? Z_FINISH : Z_NO_FLUSH);
		if (last ? (result != Z_STREAM_END || z.avail_out != 1 || z.avail_in)
				 : (result != Z_OK || z.avail_out)) {
			status = result == Z_MEM_ERROR ? 413 : 422;
			break;
		}
		for (int j = 0; j < count; j++) {
			uint8_t *row = raw + (j + 1) * stride + 1;
			status = unpack_row(s, row, stride, step, channels, j + 1 < count, pixels);
			if (status || !resize_row(img->filter, pixels, img->frame)) {
				if (!status)
					status = 422;
				break;
			}
		}
		if (!last)
			memcpy(raw, raw + count * stride, stride);
	}
	inflateEnd(&z);
	return status;
}


int
proxy_png(Image *img)
{
	Header s;
	size_t pos;
	int status = header(img, &s, &pos);
	if (status)
		return status;
	/* The large-input extension only reaches the streaming decoder.
	 * Bound the uncompressed sample bytes at 64 MiB, regardless of
	 * how little space a flat, high-resolution drawing takes on disk.
	 */
	int max_pixels = s.depth == 16 ? 8 << 20 : 16 << 20;
	if ((status = dimensions_limit(img, s.w, s.h, max_pixels)))
		return status;
	/* stream_png requires a filter. Use libpng for an unchanged large
	 * canvas before collect_idat compacts the input in place. */
	if (!img->resized && (s.w > 512 || s.h > 512))
		return 415;
	const int channels = s.type == 2 ? 3 : s.type == 6 ? 4 : s.type == 4 ? 2 : 1;
	const int step = s.depth == 16 ? channels * 2 : channels;
	const int stride = 1 + (s.w * channels * s.depth + 7) / 8;
	if (s.w > 512 || s.h > 512)
		return stream_png(img, &s, pos, channels, step, stride);
	uint8_t *raw = malloc(stride * (s.h + 1) + 16);
	if (!raw)
		return 413;
	memset(raw, 0, stride);
	status = idat(img->src + pos, img->len - pos, raw + stride, stride * s.h);
	if (status) {
		free(raw);
		return status < 0 ? 415 : status;
	}
	if (!(img->scratch = malloc(4 * s.w * s.h))) {
		free(raw);
		return 413;
	}
	for (int y = 0; y < s.h; y++) {
		uint8_t *row = raw + (y + 1) * stride + 1;
		status = unpack_row(&s, row, stride, step, channels, y + 1 < s.h,
			img->scratch + y * 4 * s.w);
		if (status)
			break;
	}
	free(raw);
	return status ? status : from_pixels(img, s.w, s.h, 1, s.alpha);
}

#include "complete/png-progress.h"

/* Windows bitmaps with all usual headers, also from OS/2 1.x. See "Bitmap
 * Storage" in the documentation of the Windows API. */
#include "bmp.h"
#include "bytes.h"

enum { RGB, RLE8, RLE4, MASKS, JPEG, PNG, ALPHA_MASKS };

/* One bit after the other has to be set. The lowest of more than eight don't
 * matter. */
static int
read_field(uint32_t mask, Field *f)
PROMISE(needs(object(f, sizeof(Field))) writes(*f))
{
	int shift = 0, bits = 0;
	for (; shift < 32 && !(mask >> shift & 1); shift++)
	COUNTS(shift, 32);
	for (; shift + bits < 32 && mask >> (shift + bits) & 1; bits++)
	COUNTS(bits, 32 - shift);
	if (!bits) {
		*f = (Field) { 0, 0 };
		return 1;
	}
	const int more = bits > 8 ? bits - 8 : 0;
	*f = (Field) { shift + more, bits - more };
	return shift + bits == 32 || !(mask >> (shift + bits));
}

static int
read_table(Bitmap *b, const uint8_t *data, size_t length, size_t at, uint32_t count, int bytes)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && object(data, length) && at <= length && (bytes == 3 || bytes == 4))
	writes(bytes(b->table, sizeof(b->table)))
	gives(returned == 0 || returned == 422)
)
{
	if (count > 256 || length - at < count * bytes)
		return 422;
	for (uint32_t i = 0; i < 256; i++)
	COUNTS(i, 256, bytes(b->table, sizeof(b->table)))
	{
		b->table[i] = 0xff000000;
		if (i < count) {
			const uint8_t *const p = data + at + i * bytes;
			b->table[i] |= p[0] | p[1] << 8 | (uint32_t) p[2] << 16;
		}
	}
	return 0;
}

int
read_bitmap(Bitmap *b, const uint8_t *data, size_t length)
{
	if (length < 26)
		return 422;
	const uint32_t size = little32(data + 14);
	const int old = size == 12;
	*b = (Bitmap) { .start = little32(data + 10), .up = 1 };
	/* OS/2 2.x */
	if (size == 16 || size == 64)
		return 415;
	if (!old && ((size != 40 && size != 52 && size != 56 && size != 108 && size != 124) || length < 14 + size))
		return 422;
	uint32_t w, h, packing = RGB, colors = 0;
	if (old) {
		w = little16(data + 18);
		h = little16(data + 20);
		b->depth = little16(data + 24);
	} else {
		w = little32(data + 18);
		h = little32(data + 22);
		b->depth = little16(data + 28);
		packing = little32(data + 30);
		colors = little32(data + 46);
		/* A negative height */
		if (h >> 31) {
			b->up = 0;
			h = -h;
		}
	}
	if (!w || !h || w >> 31)
		return 422;
	if (w > 8192 || h > 8192 || w * h > MOST_BITMAP)
		return 413;
	b->w = w;
	b->h = h;
	const int depth = b->depth;
	if (packing > ALPHA_MASKS || packing == JPEG || packing == PNG)
		return 415;
	if (depth != 1 && depth != 4 && depth != 8 && depth != 16 && depth != 24 && depth != 32)
		return 422;
	const int masks = packing == MASKS || packing == ALPHA_MASKS;
	b->runs = packing == RLE8 || packing == RLE4;
	if (b->runs ? depth != (packing == RLE8 ? 8 : 4) || !b->up : masks && depth != 16 && depth != 32)
		return 422;
	size_t at = 14 + size;
	if (masks) {
		/* They are a part of the larger headers. */
		const int count = packing == ALPHA_MASKS || size > 52 ? 4 : 3;
		if (size > 40)
			at = 54;
		if (length - at < (size_t) count * 4)
			return 422;
		for (int i = 0; i < count; i++)
		COUNTS(i, count, bytes(b->fields, sizeof(b->fields)))
			/* Bits which a pixel doesn't have don't count. */
			if (!read_field(little32(data + at + 4 * i) & (depth == 16 ? 0xffff : ~0u), &b->fields[i]))
				return 422;
		if (!b->fields[0].bits || !b->fields[1].bits || !b->fields[2].bits)
			return 422;
	} else if (depth == 16) {
		b->fields[0] = (Field) { 10, 5 };
		b->fields[1] = (Field) { 5, 5 };
		b->fields[2] = (Field) { 0, 5 };
	} else if (depth <= 8) {
		/* The table ends before the pixels, so it can be shorter than the header
		 * says. */
		const uint32_t all = 1u << depth, bytes = old ? 3 : 4, room = b->start > at ? (b->start - at) / bytes : 0;
		const uint32_t count = colors && colors < all ? colors : all;
		return room ? read_table(b, data, length, at, count < room ? count : room, bytes) : 422;
	}
	return 0;
}

static inline uint32_t
field(uint32_t v, Field f, uint32_t missing)
{
	/* The closest of 256 levels */
	const uint32_t most = (1u << f.bits) - 1;
	return f.bits ? ((v >> f.shift & most) * 255 + most / 2) / most : missing;
}

/* The bytes of a row, without those which fill it up to a multiple of 4 */
#define ROW_SIZE(b) (((size_t) (b)->w * (b)->depth + 7) / 8)

static void
read_row(const Bitmap *b, const uint8_t *in, uint32_t *out)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b) && object(in, ROW_SIZE(b)) && object(out, sizeof(uint32_t) * b->w))
	writes(whole(out))
)
{
	const int depth = b->depth;
	for (int x = 0; x < b->w; x++)
	COUNTS(x, b->w, whole(out))
	{
		if (depth <= 8) {
			const int bit = x * depth, index = in[bit >> 3] >> (8 - depth - (bit & 7)) & ((1 << depth) - 1);
			out[x] = b->table[index];
		} else if (depth == 24 || (depth == 32 && !b->fields[0].bits)) {
			const uint8_t *const p = in + (size_t) x * (depth >> 3);
			out[x] = p[0] | p[1] << 8 | (uint32_t) p[2] << 16 | 0xff000000;
		} else {
			const uint8_t *const p = in + (size_t) x * (depth >> 3);
			const uint32_t v = depth == 16 ? little16(p) : little32(p);
			out[x] = field(v, b->fields[2], 0) | field(v, b->fields[1], 0) << 8 | field(v, b->fields[0], 0) << 16 |
				field(v, b->fields[3], 255) << 24;
		}
	}
}

/* Rows of runs, from the bottom to the top. Pixels without a value are black. */
static int
read_runs(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b) && object(data, length) && object(pixels, sizeof(uint32_t) * (b->w * b->h)))
	writes(whole(pixels))
)
{
	const int count = b->w * b->h, four = b->depth == 4;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(pixels))
		pixels[i] = 0xff000000;
	size_t at = b->start;
	/* The next pixel, and the first one of its row */
	int x = 0, row = count - b->w;
	while (row >= 0)
	LOOP(
		writes(at, x, row, whole(pixels))
		keeps(at >= b->start && x >= 0 && x <= b->w && row <= count - b->w)
		lessens(length - at)
	)
	{
		if (at > length || length - at < 2)
			return row || x < b->w ? 422 : 0;
		const int n = data[at], v = data[at + 1];
		at += 2;
		if (n) {
			/* One color, or two that take turns */
			for (int i = 0; i < n && x < b->w; i++, x++)
			LOOP(
				writes(i, x, whole(pixels))
				keeps(i >= 0 && i <= n && x >= 0 && x <= b->w)
				lessens(n - i)
			)
				pixels[row + x] = b->table[!four ? v : i & 1 ? v & 15 : v >> 4];
		} else if (v == 0) {
			x = 0;
			row -= b->w;
		} else if (v == 1) {
			break;
		} else if (v == 2) {
			if (length - at < 2)
				return 422;
			x += data[at];
			row -= data[at + 1] * b->w;
			at += 2;
			if (x > b->w)
				return 422;
		} else {
			/* So many different pixels, in a multiple of two bytes */
			const size_t bytes = four ? (v + 1) / 2 : v;
			if (length - at < bytes)
				return 422;
			for (int i = 0; i < v && x < b->w; i++, x++)
			LOOP(
				writes(i, x, whole(pixels))
				keeps(i >= 0 && i <= v && x >= 0 && x <= b->w)
				lessens(v - i)
			)
			{
				const int p = data[at + (four ? i >> 1 : i)];
				pixels[row + x] = b->table[!four ? p : i & 1 ? p & 15 : p >> 4];
			}
			at += bytes;
			at += bytes & 1 && at < length;
		}
	}
	return 0;
}

int
read_bitmap_pixels(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels)
{
	if (b->runs)
		return read_runs(b, data, length, pixels);
	const size_t size = ROW_SIZE(b), stride = (size + 3) & ~(size_t) 3;
	const int last = b->w * b->h - b->w;
	size_t at = b->start;
	for (int row = b->up ? last : 0; row >= 0 && row <= last; row += b->up ? -b->w : b->w)
	LOOP(
		writes(row, at, whole(pixels))
		keeps(row >= -b->w && row <= last + b->w)
		lessens(b->up ? row + b->w : last + b->w - row)
	)
	{
		/* The last row may end early. */
		if (at > length || length - at < size)
			return 422;
		read_row(b, data + at, pixels + row);
		at += stride;
	}
	return 0;
}

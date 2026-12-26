/* Windows bitmaps with all usual headers, also from OS/2 1.x. See "Bitmap
 * Storage" in the documentation of the Windows API. */
#include "simd.h"
#include "bmp.h"
#include "bytes.h"
#ifdef CBMC
#include "proofs/memory/bitmap.h"
#endif

enum { RGB, RLE8, RLE4, MASKS, JPEG, PNG, ALPHA_MASKS };

/* One bit after the other has to be set. */
static int
read_field(uint32_t mask, Field *f)
PROMISE(
	needs(object(f, sizeof(Field)))
	writes(*f)
	gives(returned == BMP_CONTIGUOUS(mask))
	gives(!returned || BMP_FIELD(mask, *f))
)
{
	int shift = 0, bits = 0;
	for (; shift < 32 && !(mask >> shift & 1); shift++)
	LOOP(writes(shift) keeps(shift >= 0 && shift <= 32 && BMP_LOW_ZERO(mask, shift)) lessens(32 - shift));
	for (; shift + bits < 32 && mask >> (shift + bits) & 1; bits++)
	LOOP(writes(bits) keeps(bits >= 0 && bits <= 32 - shift && BMP_LOW_ONES(mask, shift, bits)) lessens(32 - shift - bits));
	if (!bits) {
		/* Without alpha, it is always 255 of 255. */
		*f = (Field) { .add = 255 * 255, .bits = 8 };
		return 1;
	}
	/* A number with fewer than 8 bits, and copies of it below, are the same part of
	 * the largest one: 5 of 31 are 165 of 1023. */
	uint32_t copies = 1;
	int all = bits;
	for (; all < 8; all *= 2)
	LOOP(writes(all, copies) keeps(all >= 1 && all <= 32 && BMP_COPIES(bits, all, copies)) lessens(32 - all))
		copies |= copies << all;
	*f = (Field) { ~0u >> (32 - bits), ~0u >> (32 - all) >> 1, 255 * copies, shift, all };
	return shift + bits == 32 || !(mask >> (shift + bits));
}

/* The places of blue, green, red and alpha in four pixels, if all of them are bytes */
static int
find_bytes(const Field *fields, int size, uint8_t *order)
PROMISE(
	needs(object(fields, 4 * sizeof(Field)) && object(order, 16) && size >= 2 && size <= 4)
	writes(bytes(order, 16))
	gives(!returned || BMP_ORDER(fields, size, order, 16))
)
{
	for (int i = 0; i < 16; i++)
	LOOP(writes(i, bytes(order, 16)) keeps(i >= 0 && i <= 16 && BMP_ORDER(fields, size, order, i)) lessens(16 - i))
	{
		const int part = i & 3;
		const Field f = fields[part == 3 ? 3 : 2 - part];
		if (f.most && (f.most != 255 || f.shift & 7))
			return 0;
		order[i] = f.most ? (i >> 2) * size + (f.shift >> 3) : 255;
	}
	return 1;
}

static int
read_table(Bitmap *b, const uint8_t *data, size_t length, size_t at, uint32_t count, int bytes)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && object(data, length) && at <= length && (bytes == 3 || bytes == 4))
	writes(bytes(b->table, sizeof(b->table)))
	gives(returned == 0 || returned == 422)
	gives(!returned == (count <= 256 && length - at >= count * bytes))
	gives(returned || BMP_TABLE(b, data, at, count, bytes, 256))
)
{
	if (count > 256 || length - at < count * bytes)
		return 422;
	for (uint32_t i = 0; i < 256; i++)
	LOOP(
		writes(i, bytes(b->table, sizeof(b->table)))
		keeps(i <= 256 && BMP_TABLE(b, data, at, count, bytes, i))
		lessens(256 - i)
	)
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
	if (!old && size != 40 && size != 52 && size != 56 && size != 108 && size != 124)
		/* OS/2 2.x has any number from 16 to 64. */
		return size >= 16 && size <= 64 ? 415 : 422;
	if (length < 14 + size)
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
	/* Only Windows CE has 2 bits for each pixel. */
	if (packing > ALPHA_MASKS || packing == JPEG || packing == PNG || (depth == 2 && packing == RGB))
		return 415;
	if (depth != 1 && depth != 4 && depth != 8 && depth != 16 && depth != 24 && depth != 32)
		return 422;
	const int masks = packing == MASKS || packing == ALPHA_MASKS;
	b->runs = packing == RLE8 || packing == RLE4;
	if (b->runs ? depth != (packing == RLE8 ? 8 : 4) || !b->up : masks && depth != 16 && depth != 32)
		return 422;
	size_t at = 14 + size;
	if (depth <= 8) {
		/* The table ends before the pixels, so it can be shorter than the header
		 * says. */
		const uint32_t all = 1u << depth, bytes = old ? 3 : 4, room = b->start > at ? (b->start - at) / bytes : 0;
		const uint32_t count = colors && colors < all ? colors : all;
		return room ? read_table(b, data, length, at, count < room ? count : room, bytes) : 422;
	}
	uint32_t fields[4] = { 0xff0000, 0xff00, 0xff, 0 };
	if (depth == 16) {
		fields[0] = 31 << 10;
		fields[1] = 31 << 5;
		fields[2] = 31;
	}
	if (masks) {
		/* They are a part of the larger headers. */
		const int count = packing == ALPHA_MASKS || size > 52 ? 4 : 3;
		if (size > 40)
			at = 54;
		if (length - at < (size_t) count * 4)
			return 422;
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(fields))
			/* Bits which a pixel doesn't have don't count. */
			fields[i] = little32(data + at + 4 * i) & (depth == 16 ? 0xffff : ~0u);
		if (!fields[0] || !fields[1] || !fields[2])
			return 422;
	}
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, bytes(b->fields, sizeof(b->fields)))
		if (!read_field(fields[i], &b->fields[i]))
			return 422;
	b->bytes = find_bytes(b->fields, depth >> 3, b->order);
	return 0;
}

#ifdef CBMC
/* Every nonempty mask of mask_shape in BmpHeader.lean is accepted and
 * recovers the same starting bit and width. Zero is covered by BMP_FIELD. */
void
bitmap_mask(unsigned low, unsigned bits)
PROMISE(needs(low < 32 && bits > 0 && bits <= 32 - low) writes())
{
	Field f;
	const uint32_t mask = BMP_ONES(bits) << low;
	const int ok = read_field(mask, &f);
	__CPROVER_assert(ok && f.shift == low && f.most == BMP_ONES(bits), "the channel has the given bits");
}

/* All bytes are arbitrary. Look at the result only when the layout is valid.
 * Proof: inline read_bitmap; unwind read_bitmap.0:5 read_bitmap.1:5 */
void
bitmap_header(const uint8_t *data, size_t length)
PROMISE(needs(object(data, length) && length <= 8388608) writes())
{
	Bitmap b;
	const int status = read_bitmap(&b, data, length);
	bitmap_says_header(data, length, &b, status);
}
#endif

/* The closest of 256 levels: n of `most` are n * 255 / most, plus a half. This divides
 * by 2^bits - 1, which is as good as adding a part of 2^bits and dividing by that. */
static inline uint32_t
level(uint32_t v, Field f)
{
	const uint64_t n = (uint64_t) (v >> f.shift & f.most) * f.factor + f.add;
	return (n + (n >> f.bits) + 1) >> f.bits;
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
	const int depth = b->depth, w = b->w, size = depth >> 3;
	int x = 0;
	if (depth <= 8) {
		for (; x < w; x++)
		COUNTS(x, w, whole(out))
		{
			const int bit = x * depth, index = in[bit >> 3] >> (8 - depth - (bit & 7)) & ((1 << depth) - 1);
			out[x] = b->table[index];
		}
		return;
	}
	const Field red = b->fields[0], green = b->fields[1], blue = b->fields[2], alpha = b->fields[3];
	if (b->bytes) {
		const v128_t order = wasm_v128_load(b->order), opaque = wasm_u32x4_splat(alpha.most ? 0 : 0xff000000);
		for (; (w - x) * size >= 16; x += 4)
		LOOP(writes(x, whole(out)) keeps(x >= 0 && x <= w) lessens(w - x))
			wasm_v128_store(out + x, wasm_v128_or(pick(wasm_v128_load(in + x * size), order), opaque));
	}
	for (; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		const uint8_t *const p = in + x * size;
		const uint32_t v = size == 2 ? little16(p) : size == 3 ? little16(p) | p[2] << 16 : little32(p);
		out[x] = level(v, blue) | level(v, green) << 8 | level(v, red) << 16 | level(v, alpha) << 24;
	}
}

/* Rows of runs, from the bottom to the top. Pixels without a value are black.
 * Proof: separate */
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

/* Windows bitmaps with all usual headers, also from OS/2 1.x. See "Bitmap
 * Storage" in the documentation of the Windows API. */
#include "simd.h"
#include "bmp.h"
#include "bytes.h"
#ifdef CBMC
#include "proofs/memory/bitmap.h"
#else
#define BMP_RESULT(code) (code)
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
	const BitmapField said = bitmap_says_field(low, bits);
	__CPROVER_assert(ok && BMP_AGREES(f, said), "the channel has the given bits");
}

/* All bytes are arbitrary. Look at the result only when the layout is valid.
 * Proof: inline read_bitmap; unwind read_bitmap.0:5 read_bitmap.1:5 */
void
bitmap_header(const uint8_t *data, size_t length)
PROMISE(needs(object(data, length) && length <= 8388608) writes())
{
	Bitmap b;
	const int status = read_bitmap(&b, data, length);
	bitmap_checks_header(data, length, &b, status);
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

#ifdef CBMC
/* There is room for the natural numbers in shifted_level, and the four
 * levels can be packed with shifts and OR without overlap. */
void
bitmap_level(uint32_t mask, uint32_t v, Field f)
PROMISE(needs(BMP_FIELD(mask, f)) writes())
{
	const uint64_t n = (uint64_t) (v >> f.shift & f.most) * f.factor + f.add;
	__CPROVER_assert(f.factor <= 255 * 585 && n < (1ull << 42), "both additions fit");
	__CPROVER_assert(((n + (n >> f.bits) + 1) >> f.bits) <= 255, "the level fits in one byte");
	__CPROVER_assert(level(v, f) == bitmap_shifted(f, v), "the level uses the expanded field");
}

/* With the order proved by bitmap_header, the shuffle and its constant
 * alpha give the same level as a separate read of the pixel. */
void
bitmap_byte(const uint8_t *p, int size, int i, Field f, uint8_t pick)
PROMISE(
	needs(object(p, 16) && size >= 2 && size <= 4 && i >= 0 && i < 16)
	needs(BMP_LANE(f, size, i) && BMP_SHUFFLE(f, size, i, pick))
	writes()
)
{
	const uint32_t v = bitmap_says_word(p + (i / 4) * size, 0, size);
	const int byte = pick < 16 ? p[pick] : 0;
	const int fill = i % 4 == 3 && !f.most ? 255 : 0;
	__CPROVER_assert(pick < 16 || pick == 255, "the relaxed shuffle has only one result");
	__CPROVER_assert((byte | fill) == bitmap_shifted(f, v), "the byte gives the field level");
}
#endif

/* The bytes of a row, without those which fill it up to a multiple of 4 */
#define ROW_SIZE(b) (((size_t) (b)->w * (b)->depth + 7) / 8)

/* The ways to write pixels. The proofs of the stores know only this
 * part of the row. The loop proves which bytes they get, and in what order. */
static inline void
paint_index(uint32_t *to, const Bitmap *b, unsigned index)
PROMISE(needs(object(to, sizeof(uint32_t)) && object(b, sizeof(Bitmap)) && index < 256) writes(*to))
{
	*to = b->table[index];
#ifdef CBMC
	__CPROVER_assert(*to == b->table[index], "the indexed pixel has the exact palette color");
#endif
}

static inline void
paint_four(uint32_t *to, const uint8_t *p, v128_t order, v128_t opaque)
PROMISE(needs(object(to, 16) && object(p, 16)) writes(bytes(to, 16)))
{
	wasm_v128_store(to, wasm_v128_or(pick(wasm_v128_load(p), order), opaque));
}

static inline uint32_t
field_pixel(const uint8_t *p, int size, Field red, Field green, Field blue, Field alpha)
PROMISE(needs(size >= 2 && size <= 4 && object(p, size)) writes())
{
	const uint32_t v = size == 2 ? little16(p) : size == 3 ? little16(p) | p[2] << 16 : little32(p);
	return level(v, blue) | level(v, green) << 8 | level(v, red) << 16 | level(v, alpha) << 24;
}

#define STORE_FIELDS(to, ...) (*(to) = field_pixel(__VA_ARGS__))

#ifdef CBMC
/* Start with the word that is splatted. In the CBMC model the halves and
 * the bytes of an arbitrary vector needn't agree, see wasm_simd128.h.
 * Proof: inline paint_four; values; bytewise */
void
bitmap_four(uint32_t *to, const uint8_t *p, v128_t order, uint32_t alpha)
PROMISE(needs(object(to, 16) && object(p, 16)) writes(bytes(to, 16)))
{
	const v128_t opaque = wasm_u32x4_splat(alpha ? 0 : 0xff000000);
	paint_four(to, p, order, opaque);
	__CPROVER_assert(every(i, 16, ((const uint8_t *) to)[i] ==
		((i % 4 == 3 && !alpha ? 255 : 0) | (order.b[i] < 16 ? p[order.b[i]] : 0))),
		"each output byte is selected by the shuffle");
}

/* Proof: inline field_pixel */
void
bitmap_fields(const uint8_t *p, int size, Field red, Field green, Field blue, Field alpha)
PROMISE(needs(size >= 2 && size <= 4 && object(p, size)) writes())
{
	const uint32_t v = bitmap_says_word(p, 0, size);
	uint32_t pixel;
	STORE_FIELDS(&pixel, p, size, red, green, blue, alpha);
	__CPROVER_assert(pixel == (bitmap_shifted(blue, v) | (bitmap_shifted(green, v) << 8) |
		(bitmap_shifted(red, v) << 16) | (bitmap_shifted(alpha, v) << 24)), "four levels in BGRA order");
}

#define paint_index(...) BMP_INDEX(__VA_ARGS__)
#define paint_four(...) BMP_FOUR(__VA_ARGS__)
#define paint_fields(...) BMP_FIELDS(__VA_ARGS__)
#else
#define paint_fields(...) STORE_FIELDS(__VA_ARGS__)
#endif

/* Proof: values; bytewise */
static void
read_row(const Bitmap *b, const uint8_t *in, uint32_t *out)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b) && object(in, ROW_SIZE(b)) && object(out, sizeof(uint32_t) * b->w))
	writes(bytes(out, sizeof(uint32_t) * b->w))
)
{
#ifdef CBMC
	int written = 0;
#endif
	const int depth = b->depth, w = b->w, size = depth >> 3;
	int x = 0;
	if (depth <= 8) {
		for (; x < w; x++)
		LOOP(writes(x, bytes(out, sizeof(uint32_t) * w), written) keeps(x >= 0 && x <= w && x == written) lessens(w - x))
		{
			const int bit = x * depth, index = in[bit >> 3] >> (8 - depth - (bit & 7)) & ((1 << depth) - 1);
			paint_index(out + x, b, index);
		}
#ifdef CBMC
		__CPROVER_assert(written == b->w, "the palette filled the row");
#endif
		return;
	}
	const Field red = b->fields[0], green = b->fields[1], blue = b->fields[2], alpha = b->fields[3];
	if (b->bytes) {
		const v128_t order = wasm_v128_load(b->order), opaque = wasm_u32x4_splat(alpha.most ? 0 : 0xff000000);
		for (; (w - x) * size >= 16; x += 4)
		LOOP(writes(x, bytes(out, sizeof(uint32_t) * w), written) keeps(x >= 0 && x <= w && x == written) lessens(w - x))
			paint_four(out + x, in + x * size, order, opaque);
	}
	for (; x < w; x++)
	LOOP(writes(x, bytes(out, sizeof(uint32_t) * w), written) keeps(x >= 0 && x <= w && x == written) lessens(w - x))
		paint_fields(out + x, in + x * size, size, red, green, blue, alpha);
#ifdef CBMC
	__CPROVER_assert(written == b->w, "the channels filled the row");
#endif
}
#undef paint_index
#undef paint_four
#undef paint_fields

static inline void
paint_black(uint32_t *to)
PROMISE(needs(object(to, sizeof(uint32_t))) writes(*to) gives(*to == 0xff000000))
{
	*to = 0xff000000;
}

#ifdef CBMC
#define paint_black(...) BMP_BLACK(__VA_ARGS__)
#define paint_index(...) BMP_PAINT(__VA_ARGS__)
#endif

/* Rows of runs, from the bottom to the top. Pixels without a value are black.
 * Proof: separate */
static int
read_runs(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels, int count)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && b->w >= 1 && b->w <= 8192 && count >= b->w && count <= MOST_BITMAP)
	needs(object(data, length) && object(pixels, sizeof(uint32_t) * count))
	writes(whole(pixels))
	gives(returned == 0 || returned == 422)
)
{
	const int four = b->depth == 4;
#ifdef CBMC
	const int watch = bitmap_pixel >= 0 && bitmap_pixel < count ? bitmap_pixel : 0;
	int painted = -2;
	BitmapCursor said = bitmap_says_begin(b->start, b->w, count);
#endif
	WIDE_LOOP
	for (int i = 0; i < count; i++)
	LOOP(writes(i, whole(pixels), painted) keeps(i >= 0 && i <= count && (i <= watch || painted == said.index)) lessens(count - i))
		paint_black(pixels + i);
	size_t at = b->start;
	/* The next pixel, and the first one of its row */
	int x = 0, row = count - b->w;
	while (row >= 0)
	LOOP(
		writes(at, x, row, whole(pixels), said, painted)
		keeps(at >= b->start && x >= 0 && x <= b->w && row <= count - b->w)
		keeps(BMP_CURSOR)
		lessens(length - at)
	)
	{
#ifdef CBMC
		const int first = x;
		const int prior = said.index;
		said = bitmap_says_step(said, data, length, b->w, b->depth, watch);
#endif
		if (at > length || length - at < 2)
			return BMP_RESULT(row || x < b->w ? 422 : 0);
		const int n = data[at], v = data[at + 1];
		at += 2;
		if (n) {
			/* One color, or two that take turns */
			for (int i = 0; i < n && x < b->w; i++, x++)
			LOOP(
				writes(i, x, whole(pixels), painted)
				keeps(i >= 0 && i <= n && x >= 0 && x <= b->w)
				keeps(BMP_RUN_PREFIX)
				lessens(n - i)
			)
				paint_index(pixels + row + x, b, !four ? v : i & 1 ? v & 15 : v >> 4);
		} else if (v == 0) {
			x = 0;
			row -= b->w;
		} else if (v == 1) {
			break;
		} else if (v == 2) {
			if (length - at < 2)
				return BMP_RESULT(422);
			x += data[at];
			row -= data[at + 1] * b->w;
			at += 2;
			if (x > b->w)
				return BMP_RESULT(422);
		} else {
			/* So many different pixels, in a multiple of two bytes */
			const size_t bytes = four ? (v + 1) / 2 : v;
			if (length - at < bytes)
				return BMP_RESULT(422);
			for (int i = 0; i < v && x < b->w; i++, x++)
			LOOP(
				writes(i, x, whole(pixels), painted)
				keeps(i >= 0 && i <= v && x >= 0 && x <= b->w)
				keeps(BMP_RUN_PREFIX)
				lessens(v - i)
			)
			{
				const int p = data[at + (four ? i >> 1 : i)];
				paint_index(pixels + row + x, b, !four ? p : i & 1 ? p & 15 : p >> 4);
			}
			at += bytes;
			at += bytes & 1 && at < length;
		}
	}
	return BMP_RESULT(0);
}
#undef paint_black
#undef paint_index

#ifdef CBMC
#define read_row(...) BMP_READ_ROW(__VA_ARGS__)
#define read_runs(...) BMP_READ_RUNS(__VA_ARGS__)
#else
#define BMP_PIXELS(code) (code)
#endif

int
read_bitmap_pixels(const Bitmap *b, const uint8_t *data, size_t length, uint32_t *pixels)
{
#ifdef CBMC
	int ran = 0, result = 0;
	BitmapRow said = bitmap_says_first(b->start, b->w, b->h, b->up);
#endif
	if (b->runs)
		return BMP_PIXELS(read_runs(b, data, length, pixels, b->w * b->h));
	const size_t size = ROW_SIZE(b), stride = (size + 3) & ~(size_t) 3;
	const int last = b->w * b->h - b->w;
	size_t at = b->start;
	for (int row = b->up ? last : 0; row >= 0 && row <= last; row += b->up ? -b->w : b->w)
	LOOP(
		writes(row, at, said, whole(pixels))
		keeps(row >= -b->w && row <= last + b->w)
		keeps(BMP_LINES && (b->up ? said.line <= last : said.line >= 0))
		lessens(b->up ? row + b->w : last + b->w - row)
	)
	{
		/* The last row may end early. */
		if (at > length || length - at < size)
			return BMP_PIXELS(422);
		read_row(b, data + at, pixels + row);
		at += stride;
	}
	return BMP_PIXELS(0);
}

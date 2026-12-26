/* The numbers of Spec/BmpPlaces.lean and Spec/BmpLevels.lean. A proof of
 * a table entry, a field or a pixel follows one of them, which can be any. */
#pragma once

anything(bitmap_entry);
anything(bitmap_lane);

/* Adding the lowest set bit carries over the first run of ones. If any
 * higher bits stay, the mask wasn't contiguous. Zero means no alpha. */
#define BMP_CONTIGUOUS(m) (!((m) & ((m) + ((m) & -(m)))))
#define BMP_ONES(n) ((uint32_t) ((1ull << (n)) - 1))
#define BMP_LOW_ZERO(m, low) (!((m) & BMP_ONES(low)))
#define BMP_LOW_ONES(m, low, n) (((m) & BMP_ONES((low) + (n))) == (uint32_t) ((uint64_t) BMP_ONES(n) << (low)))

/* No more than three doublings are needed to reach eight bits. */
#define BMP_COPIES(n, all, copies) ( \
	((all) == (n) && (copies) == 1) || \
	((all) == 2 * (n) && (n) < 8 && (copies) == 1u + (1u << (n))) || \
	((all) == 4 * (n) && (n) < 4 && (copies) == 1u + (1u << (n)) + (1u << (2 * (n))) + (1u << (3 * (n)))) || \
	((all) == 8 && (n) == 1 && (copies) == 255))

/* expand() gives the width after copying the bits and how often a unit counts. */
#define BMP_EXTEND(f, most_, bits_, times_) ((f).most == (most_) && (f).bits == (bits_) && (f).factor == 255 * (times_))
#define BMP_EXPANDED(f) (BMP_EXTEND(f, 1, 8, 255) || BMP_EXTEND(f, 3, 8, 85) || BMP_EXTEND(f, 7, 12, 585) || \
	BMP_EXTEND(f, 15, 8, 17) || BMP_EXTEND(f, 31, 10, 33) || BMP_EXTEND(f, 63, 12, 65) || BMP_EXTEND(f, 127, 14, 129) || \
	((f).bits >= 8 && (f).bits <= 32 && (f).most == BMP_ONES((f).bits) && (f).factor == 255))
#define BMP_FIELD(m, f) ((m) == 0 ? (!(f).most && !(f).shift && (f).bits == 8 && !(f).factor && (f).add == 255 * 255) : \
	((uint64_t) (f).most << (f).shift) == (m) && BMP_EXPANDED(f) && (f).add == BMP_ONES((f).bits) / 2)

/* Four bytes in each group, in blue, green, red, alpha order. */
#define BMP_PART(i) (((i) & 3) == 3 ? 3 : 2 - ((i) & 3))
#define BMP_SHUFFLE(f, size, i, byte_) ((f).most ? \
	((f).most == 255 && !((f).shift & 7) && (byte_) == ((i) / 4) * (size) + (f).shift / 8) : (byte_) == 255)
#define BMP_ORDER(fields, size, order, n) whichever(bitmap_lane, n, \
	BMP_SHUFFLE((fields)[BMP_PART(bitmap_lane)], size, bitmap_lane, (order)[bitmap_lane]))

/* A table of 256 colors. Everything behind the last entry is opaque black. */
#define BMP_BGR(p) (0xff000000u | (p)[0] | ((uint32_t) (p)[1] << 8) | ((uint32_t) (p)[2] << 16))
#define BMP_TABLE(b, data, at, count, size, n) whichever(bitmap_entry, (int) (n), \
	(b)->table[bitmap_entry] == ((uint32_t) bitmap_entry < (count) ? BMP_BGR((data) + (at) + (uint32_t) bitmap_entry * (size)) : 0xff000000u))

/* layout() and accepts(). Only files they accept make a claim. */
static uint32_t
bitmap_word(const uint8_t *p, int bytes)
{
	const uint32_t low = p[0] + 256u * p[1];
	return bytes == 2 ? low : low + 65536u * (p[2] + 256u * p[3]);
}

static void
bitmap_says_header(const uint8_t *data, size_t length, const Bitmap *b, int status)
{
	if (length < 26)
		return;
	const uint32_t start = bitmap_word(data + 10, 4), size = bitmap_word(data + 14, 4);
	const int old = size == 12;
	if ((!old && size != 40 && size != 52 && size != 56 && size != 108 && size != 124) || length < 14 + size)
		return;
	const uint32_t w = bitmap_word(data + 18, old ? 2 : 4), height = bitmap_word(data + (old ? 20 : 22), old ? 2 : 4);
	const int down = height >= 1u << 31;
	const uint32_t h = down ? 0u - height : height, depth = bitmap_word(data + (old ? 24 : 28), 2);
	const uint32_t compression = old ? 0 : bitmap_word(data + 30, 4);
	if (!w || w > 8192 || !h || h > 8192 || w * h > 4194304)
		return;
	if (compression == 0) {
		if (depth != 1 && depth != 4 && depth != 8 && depth != 24 && (old || (depth != 16 && depth != 32)))
			return;
	} else if (compression == 1 || compression == 2) {
		if (down || depth != (compression == 1 ? 8 : 4))
			return;
	} else if ((compression != 3 && compression != 6) || (depth != 16 && depth != 32))
		return;

	if (depth <= 8) {
		const uint32_t colors = old ? 0 : bitmap_word(data + 46, 4), entry = old ? 3 : 4, all = 1u << depth;
		const uint32_t room = start < 14 + size ? 0 : (start - (14 + size)) / entry;
		const uint32_t entries = !colors || colors >= all ? all : colors, count = entries < room ? entries : room;
		if (!count || 14 + size + count * entry > length)
			return;
		__CPROVER_assert(!status && BMP_TABLE(b, data, 14 + size, count, entry, 256), "the bitmap has the right palette");
	} else {
		const uint32_t limit = depth == 16 ? 65535 : UINT32_MAX;
		const int alpha = compression == 6 || size >= 56;
		if (compression && length < (alpha ? 70 : 66))
			return;
		const uint32_t r = compression ? bitmap_word(data + 54, 4) & limit : depth == 16 ? 0x7c00 : 0xff0000;
		const uint32_t g = compression ? bitmap_word(data + 58, 4) & limit : depth == 16 ? 0x03e0 : 0x00ff00;
		const uint32_t bl = compression ? bitmap_word(data + 62, 4) & limit : depth == 16 ? 0x001f : 0x0000ff;
		const uint32_t a = compression && alpha ? bitmap_word(data + 66, 4) & limit : 0;
		if (!r || !g || !bl || !BMP_CONTIGUOUS(r) || !BMP_CONTIGUOUS(g) || !BMP_CONTIGUOUS(bl) || !BMP_CONTIGUOUS(a))
			return;
		__CPROVER_assert(!status, "the bitmap has fields");
		__CPROVER_assert(BMP_FIELD(r, b->fields[0]) && BMP_FIELD(g, b->fields[1]) &&
			BMP_FIELD(bl, b->fields[2]) && BMP_FIELD(a, b->fields[3]), "the fields give the levels of the four masks");
		__CPROVER_assert(!b->bytes || BMP_ORDER(b->fields, depth / 8, b->order, 16), "the shuffle puts the bytes in BGRA order");
	}
	__CPROVER_assert(!status && b->w == w && b->h == h && b->depth == depth && b->start == start &&
		b->up == !down && b->runs == (compression == 1 || compression == 2), "the reader accepts the bitmap with the right layout");
}

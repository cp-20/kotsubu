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
#define BMP_BYTE(f, size) ((f).shift < 8 * (size) && !((f).shift & 7) && (f).most == 255 && \
	(f).bits == 8 && (f).factor == 255 && (f).add == 127)
#define BMP_LANE(f, size, i) (BMP_BYTE(f, size) || ((i) % 4 == 3 && BMP_FIELD(0, f)))

/* A table of 256 colors. Everything behind the last entry is opaque black. */
#define BMP_BGR(p) (0xff000000u | (p)[0] | ((uint32_t) (p)[1] << 8) | ((uint32_t) (p)[2] << 16))
#define BMP_TABLE(b, data, at, count, size, n) whichever(bitmap_entry, (int) (n), \
	(b)->table[bitmap_entry] == ((uint32_t) bitmap_entry < (count) ? BMP_BGR((data) + (at) + (uint32_t) bitmap_entry * (size)) : 0xff000000u))

/* layout() and accepts(). Only files they accept make a claim. */
static uint32_t
bitmap_word(const uint8_t *p, int bytes)
{
	const uint32_t low = p[0] + 256u * p[1];
	return bytes == 2 ? low : low + 65536u * (p[2] + (bytes == 3 ? 0 : 256u * p[3]));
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
		__CPROVER_assert(!b->bytes || whichever(bitmap_lane, 16,
			BMP_LANE(b->fields[BMP_PART(bitmap_lane)], depth / 8, bitmap_lane)),
			"the shuffle selects a whole byte of the pixel or an opaque alpha");
	}
	__CPROVER_assert(!status && b->w == w && b->h == h && b->depth == depth && b->start == start &&
		b->up == !down && b->runs == (compression == 1 || compression == 2), "the reader accepts the bitmap with the right layout");
}

/* shifted() in BmpLevels.lean */
static uint32_t
bitmap_shifted(Field f, uint32_t v)
{
	const uint64_t part = v >> f.shift & f.most;
	const uint64_t n = part * f.factor + f.add;
	return (n + (n >> f.bits) + 1) >> f.bits;
}

/* Each call writes the next pixel (or four). The arguments in the checks
 * are the very ones passed to the writers, evaluated just once. */
#define BMP_INDEX(to, palette, value) do { \
	uint32_t *const dest_ = (to); \
	const Bitmap *const palette_ = (palette); \
	const unsigned value_ = (value); \
	const int bit_ = written * b->depth; \
	const unsigned k_ = in[bit_ / 8] >> (8 - b->depth - bit_ % 8); \
	__CPROVER_assert(b->depth <= 8 && written < b->w && dest_ == out + written && \
		palette_ == b && value_ == k_ % (1u << b->depth), "the palette and index of the next pixel"); \
	paint_index(dest_, palette_, value_); \
	written++; \
} while (0)

#define BMP_FOUR(to, p, which, fill) do { \
	uint32_t *const dest_ = (to); \
	const uint8_t *const p_ = (p); \
	const v128_t which_ = (which), fill_ = (fill); \
	__CPROVER_assert(b->bytes && b->depth > 8 && written + 4 <= b->w && dest_ == out + written && \
		p_ == in + written * (b->depth / 8), "the next four pixels"); \
	__CPROVER_assert(whichever(bitmap_lane, 16, which_.b[bitmap_lane] == b->order[bitmap_lane] && \
		fill_.b[bitmap_lane] == ((bitmap_lane % 4 == 3 && !b->fields[3].most) ? 255 : 0)), \
		"the byte order and the opaque alpha of this layout"); \
	paint_four(dest_, p_, which_, fill_); \
	written += 4; \
} while (0)

#define BMP_SAME(f, g) ((f).most == (g).most && (f).shift == (g).shift && (f).bits == (g).bits && \
	(f).factor == (g).factor && (f).add == (g).add)
#define BMP_FIELDS(to, p, n, r, g, bl, a) do { \
	uint32_t *const dest_ = (to); \
	const uint8_t *const p_ = (p); \
	const int n_ = (n); \
	const Field r_ = (r), g_ = (g), bl_ = (bl), a_ = (a); \
	__CPROVER_assert(b->depth > 8 && written < b->w && dest_ == out + written && \
		n_ == b->depth / 8 && p_ == in + written * n_, "the next pixel word"); \
	__CPROVER_assert(BMP_SAME(r_, b->fields[0]) && BMP_SAME(g_, b->fields[1]) && \
		BMP_SAME(bl_, b->fields[2]) && BMP_SAME(a_, b->fields[3]), "the fields of this layout"); \
	STORE_FIELDS(dest_, p_, n_, r_, g_, bl_, a_); \
	written++; \
} while (0)

/* One step of runs(), naming a row by the offset of its leftmost
 * pixel and keeping the index of just one place (-1 for black). Going above the top
 * ends the picture. A last missing pad can put pos one past length. */
anything(bitmap_pixel);
enum { BMP_MORE, BMP_END, BMP_BAD };
typedef struct {
	uint64_t pos;
	int x, row, status, index;
} BitmapCursor;

static BitmapCursor
bitmap_step(const Bitmap *b, const uint8_t *data, size_t length, int watch, BitmapCursor s)
{
	const uint64_t i = s.pos;
	if (i + 2 > length) {
		s.status = s.row == 0 && s.x == b->w ? BMP_END : BMP_BAD;
		return s;
	}
	const unsigned n = data[i], v = data[i + 1];
	s.pos = i + 2;
	if (!n && v <= 2) {
		if (!v) {
			s.row -= b->w;
			s.x = 0;
		} else if (v == 1) {
			s.status = BMP_END;
		} else if (i + 4 > length || s.x + data[i + 2] > b->w) {
			s.status = BMP_BAD;
		} else {
			s.pos = i + 4;
			s.x += data[i + 2];
			s.row -= data[i + 3] * b->w;
		}
		return s;
	}
	const int four = b->depth == 4;
	const unsigned used = n ? 0 : four ? (v + 1) / 2 : v;
	if (i + 2 + used > length) {
		s.status = BMP_BAD;
		return s;
	}
	s.pos += used + used % 2;
	const int end = s.x + (int) (n ? n : v), stop = end < b->w ? end : b->w;
	if (s.row + s.x <= watch && watch < s.row + stop) {
		const unsigned k = watch - (s.row + s.x);
		const unsigned byte = data[n ? i + 1 : i + 2 + (four ? k / 2 : k)];
		s.index = four ? (k % 2 == 0 ? byte / 16 : byte % 16) : byte;
	}
	s.x = stop;
	return s;
}

/* Observe the actual calls, including the exact destination and palette. */
#define BMP_BLACK(to) do { \
	uint32_t *const where_ = (to); \
	paint_black(where_); \
	if (where_ == pixels + watch) painted = -1; \
} while (0)
#define BMP_PAINT(to, palette, value) do { \
	uint32_t *const where_ = (to); \
	const Bitmap *const palette_ = (palette); \
	const unsigned k_ = (value); \
	__CPROVER_assert(palette_ == b, "the palette for this run"); \
	paint_index(where_, palette_, k_); \
	if (where_ == pixels + watch) painted = k_; \
} while (0)
#define BMP_CURSOR (said.status == BMP_MORE && said.row == row && said.x == x && painted == said.index && \
	(said.pos == at || (at == length && said.pos == (uint64_t) length + 1)))
#define BMP_RUN_PREFIX (x == first + i && \
	painted == (row + first <= watch && watch < row + x ? said.index : prior))

static int
bitmap_result(BitmapCursor s, int index, int status)
{
	__CPROVER_assert(s.status == BMP_BAD ? status == 422 :
		(s.status == BMP_END || s.row < 0) && !status && index == s.index, "the final run has the right result");
	return status;
}
#define BMP_RESULT(code) bitmap_result(said, painted, (code))

/* A call writes one whole row, and its promise allows writing only that
 * row. The two offsets advance only on a call, with its actual arguments.
 * See walk_row in BmpRows.lean. Outside the public length limit only
 * memory safety is required. */
#define BMP_SIZE (((uint64_t) b->w * b->depth + 7) / 8)
#define BMP_END_ROWS (b->up ? line < 0 : line > b->w * b->h - b->w)
#define BMP_LINES (!b->runs && row == line && (length > 8388608 || at == pos))

#define BMP_READ_ROW(layout, from, to) do { \
	const Bitmap *const layout_ = (layout); \
	const uint8_t *const from_ = (from); \
	uint32_t *const to_ = (to); \
	__CPROVER_assert(layout_ == b && line >= 0 && line <= b->w * b->h - b->w && to_ == pixels + line && \
		(length > 8388608 || (pos + BMP_SIZE <= length && from_ == data + pos)), \
		"read_row gets the layout, file bytes and output row for this line"); \
	read_row(layout_, from_, to_); \
	line += b->up ? -b->w : b->w; \
	pos += (BMP_SIZE + 3) / 4 * 4; \
} while (0)

#define BMP_READ_RUNS(layout, from, size_, to, total) ({ \
	const Bitmap *const layout_ = (layout); \
	const uint8_t *const from_ = (from); \
	const size_t n_ = (size_); \
	uint32_t *const to_ = (to); \
	const int count_ = (total); \
	__CPROVER_assert(!ran && b->runs && layout_ == b && from_ == data && n_ == length && to_ == pixels && count_ == b->w * b->h, \
		"read_runs gets exactly this file, layout and destination"); \
	ran = 1; \
	result = read_runs(layout_, from_, n_, to_, count_); \
	result; \
})

#define BMP_PIXELS(code) ({ \
	const int status_ = (code); \
	__CPROVER_assert(b->runs ? ran && result == status_ : !ran && (length > 8388608 || \
		(BMP_END_ROWS ? !status_ : status_ == 422 && pos + BMP_SIZE > length)), \
		"all rows are present or one is short"); \
	status_; \
})

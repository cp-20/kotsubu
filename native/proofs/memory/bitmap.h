/* What bitmaps are, for the proofs of ../../bmp.c. A proof of a table
 * entry, a field or a pixel follows one of them, which can be any.
 *
 * The functions whose names begin with bitmap_says_ only calculate. lean.mjs
 * translates them to ../Spec/BmpFollowed.lean. ../Spec/BmpSame.lean and
 * BmpSameRows.lean prove that they mean the same as ../Spec/BmpPlaces.lean.
 * The macros prove that the reader has the same numbers. */
#pragma once

anything(bitmap_entry);
anything(bitmap_lane);

/* Adding the lowest set bit carries over the first run of ones. If any
 * higher bits stay, the mask wasn't contiguous. Zero means no alpha. */
#define BMP_CONTIGUOUS(m) (!((m) & ((m) + ((m) & (0u - (m))))))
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

/* ---- The header and the colors ---- */

typedef struct {
	uint32_t start, size, w, h, depth, compression, colors;
	int down;
} BitmapLayout;

/* Up to four bytes, the lowest one first */
static uint32_t
bitmap_says_word(const uint8_t *data, uint32_t at, uint32_t bytes)
{
	return data[at] + 256u * data[at + 1] + (bytes == 2 ? 0u : 65536u * data[at + 2] + (bytes == 3 ? 0u : 16777216u * data[at + 3]));
}

/* Is the whole header there? */
static int
bitmap_says_readable(const uint8_t *data, uint32_t length)
{
	if (length < 26)
		return 0;
	const uint32_t size = bitmap_says_word(data, 14, 4);
	return (size == 12 || size == 40 || size == 52 || size == 56 || size == 108 || size == 124) && 14 + size <= length;
}

static BitmapLayout
bitmap_says_layout(const uint8_t *data)
{
	const uint32_t size = bitmap_says_word(data, 14, 4), height = size == 12 ? bitmap_says_word(data, 20, 2) : bitmap_says_word(data, 22, 4);
	return (BitmapLayout) {
		.start = bitmap_says_word(data, 10, 4),
		.size = size,
		.w = size == 12 ? bitmap_says_word(data, 18, 2) : bitmap_says_word(data, 18, 4),
		.h = height >= 2147483648u ? 0u - height : height,
		.depth = size == 12 ? bitmap_says_word(data, 24, 2) : bitmap_says_word(data, 28, 2),
		.compression = size == 12 ? 0u : bitmap_says_word(data, 30, 4),
		.colors = size == 12 ? 0u : bitmap_says_word(data, 46, 4),
		.down = height >= 2147483648u,
	};
}

static int
bitmap_says_depth(BitmapLayout h)
{
	if (h.compression == 0)
		return h.depth == 1 || h.depth == 4 || h.depth == 8 || h.depth == 24 || (h.size != 12 && (h.depth == 16 || h.depth == 32));
	if (h.compression == 1 || h.compression == 2)
		return !h.down && h.depth == (h.compression == 1 ? 8u : 4u);
	return (h.compression == 3 || h.compression == 6) && (h.depth == 16 || h.depth == 32);
}

/* The palette: the bytes of a color, and how many there are */
static uint32_t
bitmap_says_entry(BitmapLayout h)
{
	return h.size == 12 ? 3u : 4u;
}

static uint32_t
bitmap_says_entries(BitmapLayout h)
{
	const uint32_t all = h.depth == 1 ? 2u : h.depth == 4 ? 16u : 256u, some = h.colors == 0 || h.colors > all ? all : h.colors;
	const uint32_t room = h.start < 14 + h.size ? 0u : (h.start - (14 + h.size)) / bitmap_says_entry(h);
	return some < room ? some : room;
}

/* A color in BGRA. Indices behind the palette are black. */
static uint32_t
bitmap_says_color(BitmapLayout h, const uint8_t *data, uint32_t index)
{
	return 4278190080u + (index < bitmap_says_entries(h) ? bitmap_says_word(data, 14 + h.size + index * bitmap_says_entry(h), 3) : 0u);
}

static int
bitmap_says_alpha(BitmapLayout h)
{
	return h.compression == 6 || h.size >= 56;
}

/* The bits of red, green, blue or alpha in a pixel */
static uint32_t
bitmap_says_mask(BitmapLayout h, const uint8_t *data, uint32_t k)
{
	if (h.compression == 0)
		return h.depth == 16 ? (k == 0 ? 31744u : k == 1 ? 992u : k == 2 ? 31u : 0u) : k == 0 ? 16711680u : k == 1 ? 65280u : k == 2 ? 255u : 0u;
	if (k == 3 && !bitmap_says_alpha(h))
		return 0;
	return h.depth == 16 ? bitmap_says_word(data, 54 + 4 * k, 4) % 65536 : bitmap_says_word(data, 54 + 4 * k, 4);
}

static int
bitmap_says_single(uint32_t mask)
{
	return BMP_CONTIGUOUS(mask);
}

static int
bitmap_says_colors_fit(BitmapLayout h, const uint8_t *data, uint32_t length)
{
	if (h.depth <= 8)
		return bitmap_says_entries(h) > 0 && 14 + h.size + bitmap_says_entries(h) * bitmap_says_entry(h) <= length;
	if (h.compression == 0)
		return 1;
	return length >= (bitmap_says_alpha(h) ? 70u : 66u) &&
		bitmap_says_mask(h, data, 0) != 0 && bitmap_says_mask(h, data, 1) != 0 && bitmap_says_mask(h, data, 2) != 0 &&
		bitmap_says_single(bitmap_says_mask(h, data, 0)) && bitmap_says_single(bitmap_says_mask(h, data, 1)) &&
		bitmap_says_single(bitmap_says_mask(h, data, 2)) && bitmap_says_single(bitmap_says_mask(h, data, 3));
}

/* The reader has to take all of these files. It may refuse others or read them in any way. */
static int
bitmap_says_accepts(const uint8_t *data, uint32_t length)
{
	if (!bitmap_says_readable(data, length))
		return 0;
	const BitmapLayout h = bitmap_says_layout(data);
	return h.w >= 1 && h.w <= 8192 && h.h >= 1 && h.h <= 8192 && h.w * h.h <= 4194304 && bitmap_says_depth(h) &&
		bitmap_says_colors_fit(h, data, length);
}

/* ---- Levels ---- */

/* The members of Field without their limits */
typedef struct {
	uint32_t most, add, factor, shift, bits;
} BitmapField;
#define BMP_SAID(f) ((BitmapField) { .most = (f).most, .add = (f).add, .factor = (f).factor, .shift = (f).shift, .bits = (f).bits })
#define BMP_AGREES(f, g) ((f).most == (g).most && (f).shift == (g).shift && (f).bits == (g).bits && \
	(f).factor == (g).factor && (f).add == (g).add)

/* The largest number with n bits */
static uint32_t
bitmap_says_most(uint32_t n)
{
	return (uint32_t) ((1ull << n) - 1);
}

/* n bits from bit `low` on, or none, which is opaque */
static BitmapField
bitmap_says_field(uint32_t low, uint32_t n)
{
	const uint32_t bits = n == 3 || n == 6 ? 12u : n == 5 ? 10u : n == 7 ? 14u : n < 8 ? 8u : n;
	const uint32_t times = n == 1 ? 255u : n == 2 ? 85u : n == 3 ? 585u : n == 4 ? 17u : n == 5 ? 33u : n == 6 ? 65u : n == 7 ? 129u : 1u;
	if (n == 0)
		return (BitmapField) { .most = 0, .add = 65025, .factor = 0, .shift = 0, .bits = 8 };
	return (BitmapField) { .most = bitmap_says_most(n), .add = bitmap_says_most(bits) / 2, .factor = 255 * times, .shift = low, .bits = bits };
}

static uint32_t
bitmap_says_level(BitmapField f, uint32_t v)
{
	const uint64_t n = (uint64_t) (v >> f.shift & f.most) * f.factor + f.add;
	return (uint32_t) ((n + (n >> f.bits) + 1) >> f.bits);
}
#define bitmap_shifted(f, v) bitmap_says_level(BMP_SAID(f), v)

/* ---- The header of the reader ---- */

/* Any channel, and any place for its bits */
extern int any_bitmap_channel, any_bitmap_low, any_bitmap_bits;

static void
bitmap_checks_header(const uint8_t *data, size_t length, const Bitmap *b, int status)
{
	if (!bitmap_says_accepts(data, length))
		return;
	const BitmapLayout h = bitmap_says_layout(data);
	__CPROVER_assert(!status && b->w == h.w && b->h == h.h && b->depth == h.depth && b->start == h.start &&
		b->up == !h.down && b->runs == (h.compression == 1 || h.compression == 2), "the reader accepts the bitmap with the right layout");
	if (h.depth <= 8) {
		__CPROVER_assert(whichever(bitmap_entry, 256, b->table[bitmap_entry] == bitmap_says_color(h, data, bitmap_entry)),
			"the bitmap has the right palette");
		return;
	}
	const uint32_t k = any_bitmap_channel & 3, low = any_bitmap_low, n = any_bitmap_bits;
	if (low <= 32 && n <= 32 && low + n <= 32 && bitmap_says_mask(h, data, k) == (uint32_t) ((uint64_t) bitmap_says_most(n) << low)) {
		const BitmapField f = bitmap_says_field(low, n);
		__CPROVER_assert(BMP_AGREES(b->fields[k], f), "each field gives the levels of its mask");
	}
	__CPROVER_assert(BMP_FIELD(bitmap_says_mask(h, data, 0), b->fields[0]) && BMP_FIELD(bitmap_says_mask(h, data, 1), b->fields[1]) &&
		BMP_FIELD(bitmap_says_mask(h, data, 2), b->fields[2]) && BMP_FIELD(bitmap_says_mask(h, data, 3), b->fields[3]),
		"the fields belong to the four masks");
	__CPROVER_assert(!b->bytes || BMP_ORDER(b->fields, (int) h.depth / 8, b->order, 16), "the shuffle puts the bytes in BGRA order");
	__CPROVER_assert(!b->bytes || whichever(bitmap_lane, 16,
		BMP_LANE(b->fields[BMP_PART(bitmap_lane)], (int) h.depth / 8, bitmap_lane)),
		"the shuffle selects a whole byte of the pixel or an opaque alpha");
}

/* ---- Rows ---- */

/* Pixel x of a row, if it is an index */
static uint32_t
bitmap_says_index(const uint8_t *in, uint32_t depth, uint32_t x)
{
	const uint32_t byte = in[x * depth / 8], bit = x * depth % 8;
	return depth == 8 ? byte : depth == 4 ? (bit == 0 ? byte / 16 : byte % 16) : (byte >> (7 - bit)) % 2;
}

/* Each call writes the next pixel (or four). The arguments in the checks
 * are the very ones passed to the writers, evaluated just once. */
#define BMP_INDEX(to, palette, value) do { \
	uint32_t *const dest_ = (to); \
	const Bitmap *const palette_ = (palette); \
	const unsigned value_ = (value); \
	__CPROVER_assert(b->depth <= 8 && written < b->w && dest_ == out + written && \
		palette_ == b && value_ == bitmap_says_index(in, b->depth, written), "the palette and index of the next pixel"); \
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

#define BMP_FIELDS(to, p, n, r, g, bl, a) do { \
	uint32_t *const dest_ = (to); \
	const uint8_t *const p_ = (p); \
	const int n_ = (n); \
	const Field r_ = (r), g_ = (g), bl_ = (bl), a_ = (a); \
	__CPROVER_assert(b->depth > 8 && written < b->w && dest_ == out + written && \
		n_ == b->depth / 8 && p_ == in + written * n_, "the next pixel word"); \
	__CPROVER_assert(BMP_AGREES(r_, b->fields[0]) && BMP_AGREES(g_, b->fields[1]) && \
		BMP_AGREES(bl_, b->fields[2]) && BMP_AGREES(a_, b->fields[3]), "the fields of this layout"); \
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

/* At the start of the last row, before any color */
static BitmapCursor
bitmap_says_begin(uint64_t start, int w, int count)
{
	return (BitmapCursor) { .pos = start, .x = 0, .row = count - w, .status = BMP_MORE, .index = -1 };
}

/* Index k of a run */
static int
bitmap_says_run(const uint8_t *data, uint64_t at, int depth, uint32_t k)
{
	return depth != 4 ? data[at + k] : k % 2 == 0 ? data[at + k / 2] / 16 : data[at + k / 2] % 16;
}

static BitmapCursor
bitmap_says_step(BitmapCursor now, const uint8_t *data, uint64_t length, int w, int depth, int watch)
{
	const uint64_t at = now.pos;
	if (at + 2 > length)
		return (BitmapCursor) { .pos = at, .x = now.x, .row = now.row, .status = now.row == 0 && now.x == w ? BMP_END : BMP_BAD, .index = now.index };
	const uint32_t n = data[at], v = data[at + 1];
	if (n == 0 && v == 0)
		return (BitmapCursor) { .pos = at + 2, .x = 0, .row = now.row - w, .status = BMP_MORE, .index = now.index };
	if (n == 0 && v == 1)
		return (BitmapCursor) { .pos = at + 2, .x = now.x, .row = now.row, .status = BMP_END, .index = now.index };
	if (n == 0 && v == 2) {
		if (at + 4 > length || now.x + data[at + 2] > w)
			return (BitmapCursor) { .pos = at + 2, .x = now.x, .row = now.row, .status = BMP_BAD, .index = now.index };
		return (BitmapCursor) { .pos = at + 4, .x = now.x + data[at + 2], .row = now.row - data[at + 3] * w, .status = BMP_MORE, .index = now.index };
	}
	/* One color, or two that take turns, or so many different pixels in a multiple of two bytes */
	const uint32_t count = n != 0 ? n : v, used = n != 0 ? 0u : depth == 4 ? (v + 1) / 2 : v;
	if (at + 2 + used > length)
		return (BitmapCursor) { .pos = at + 2, .x = now.x, .row = now.row, .status = BMP_BAD, .index = now.index };
	const int stop = now.x + (int) count < w ? now.x + (int) count : w;
	const uint32_t k = watch - (now.row + now.x);
	return (BitmapCursor) { .pos = at + 2 + used + used % 2, .x = stop, .row = now.row, .status = BMP_MORE,
		.index = now.row + now.x <= watch && watch < now.row + stop ?
			bitmap_says_run(data, n != 0 ? at + 1 : at + 2, depth, n == 0 ? k : depth == 4 ? k % 2 : 0u) : now.index };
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
typedef struct {
	uint64_t pos;                /* in the file */
	int line;                    /* its first pixel */
} BitmapRow;

static uint64_t
bitmap_says_size(int w, int depth)
{
	return ((uint64_t) w * (uint64_t) depth + 7) / 8;
}

static BitmapRow
bitmap_says_first(uint64_t start, int w, int h, int up)
{
	return (BitmapRow) { .pos = start, .line = up ? w * h - w : 0 };
}

static BitmapRow
bitmap_says_next(BitmapRow now, int w, int depth, int up)
{
	return (BitmapRow) { .pos = now.pos + (bitmap_says_size(w, depth) + 3) / 4 * 4, .line = up ? now.line - w : now.line + w };
}

/* Is there such a row? */
static int
bitmap_says_inside(BitmapRow now, int w, int h)
{
	return now.line >= 0 && now.line <= w * h - w;
}

#define BMP_SIZE bitmap_says_size(b->w, b->depth)
#define BMP_LINES (!b->runs && row == said.line && (length > 8388608 || at == said.pos))

#define BMP_READ_ROW(layout, from, to) do { \
	const Bitmap *const layout_ = (layout); \
	const uint8_t *const from_ = (from); \
	uint32_t *const to_ = (to); \
	__CPROVER_assert(layout_ == b && bitmap_says_inside(said, b->w, b->h) && to_ == pixels + said.line && \
		(length > 8388608 || (said.pos + BMP_SIZE <= length && from_ == data + said.pos)), \
		"read_row gets the layout, file bytes and output row for this line"); \
	read_row(layout_, from_, to_); \
	said = bitmap_says_next(said, b->w, b->depth, b->up); \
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
		(!bitmap_says_inside(said, b->w, b->h) ? !status_ : status_ == 422 && said.pos + BMP_SIZE > length)), \
		"all rows are present or one is short"); \
	status_; \
})

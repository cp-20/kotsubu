#ifdef CBMC
/* The column behind the pointers of store_changed() that the proofs follow */
static int shown;
#define PNG_VARIABLES , shown
#define PNG_MOVIE_PRIVATE
#endif
#include "png-writer.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "color-table.h"
#include "deflate.h"
#include "geometry.h"
#include "longer.h"
#include "planned.h"
#include "png-chunks.h"
#include "simd.h"

enum { GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6 };
enum { COLORS = 256, SLOTS = 1024, WIDEST = 8192 };
enum { NONE, SUB, UP, AVERAGE, PAETH, FILTERS };

/* How rows get their filters: some of them together the best one, or none. Or each one
 * gets the best one of its own, with a patient or a quick search for copies. Or none has
 * one, not even if it is a copy. Then the compressor takes its time in small pictures. */
enum Ways { IN_GROUPS, EACH_ROW, EACH_QUICKLY, NO_FILTER, NOTHING };

/* The colors, and where to find them */
typedef struct {
	int count;
	uint32_t factor;             /* see color-table.h */
	uint32_t colors[COLORS], key[SLOTS];
	uint8_t index[SLOTS];
} Palette;

typedef struct {
	PngPicture from;
	size_t stride;                 /* bytes from one row of pixels to the next */
	Output *out;
	size_t most;                   /* bytes in the file */
	size_t enough;                 /* size_of() can stop if there are more bytes than this. 0: never */
	Deflater *deflater;
	Palette *palette;              /* only for pictures */
	int kind, depth, unit;         /* bits in a channel or index, and bytes in a pixel */
	int direct;                    /* the kind without a palette */
	enum Ways way;
	size_t row;                    /* bytes in a row */
	vec order;                     /* which bytes of four pixels the file has */
	int filter;
	int patient;                   /* Take some time for a small picture. */
	enum Ways search;              /* Try deflate_small() in this way, */
	size_t least;                  /* unless it takes more bytes than the usual one. 0: always */
	uint8_t *indices;              /* a row with one of them in each byte, only for pictures */
} Writer;

enum { INDICES = WIDEST + VECTOR };

/* In promises: the pixels, */
#define SIDES(p) ((p)->w >= 1 && (p)->w <= WIDEST && (p)->h >= 1 && (p)->h <= WIDEST)
#define ROWS_OF(p, stride) object((p)->pixels, PRODUCT((p)->h - 1, stride) + 4 * (p)->w)
#define SOURCE(w) (SIDES(&(w)->from) && (w)->stride >= 4 * (size_t) (w)->from.w && (w)->stride <= 4 * WIDEST && \
	PRODUCT((w)->from.h - 1, (uint32_t) (w)->stride) <= 1 << 28 && ROWS_OF(&(w)->from, (uint32_t) (w)->stride))
/* what the file has, */
#define KIND(w) ((w)->kind == PALETTE ? (w)->depth == 1 || (w)->depth == 2 || (w)->depth == 4 || (w)->depth == 8 : \
	(w)->depth == 8 && ((w)->kind == GRAY || (w)->kind == RGB || (w)->kind == GRAY_ALPHA || (w)->kind == RGBA))
#define MEASURED(w) (KIND(w) && (w)->unit == ((w)->kind == RGB ? 3 : (w)->kind == RGBA ? 4 : (w)->kind == GRAY_ALPHA ? 2 : 1) && \
	(w)->row == ((w)->depth == 8 ? (size_t) (w)->from.w * (w)->unit : ((size_t) (w)->from.w * (w)->depth + 7) / 8))
/* and where it goes */
#define TARGET(w) (object((w)->out, sizeof(Output)) && object((w)->deflater, sizeof(Deflater)) && BUFFERS((w)->deflater))
#define COLORS_OF(w) ((w)->kind != PALETTE || object((w)->palette, sizeof(Palette))) && ((w)->kind != PALETTE || object((w)->indices, INDICES))
#define NEW_DATA(w) (w)->filter, (w)->way, (w)->search, (w)->least, *(w)->out, heap, ALL_OF((w)->deflater)

/* ---- Chunks ---- */

typedef struct {
	uint8_t *start;
	size_t before;                 /* bytes of the file before its data */
	uint32_t crc;
} Chunk;

/* The length and the type. The length is still unknown. */
static int
start_chunk(Chunk *c, uint32_t type, Output *out)
PROMISE(
	needs(object(c, sizeof(Chunk)) && object(out, sizeof(Output)))
	writes(pointer(c->start), c->before, c->crc, *out, heap)
	gives(!returned || object(c->start, 8))
)
{
	c->start = output_add(out, 8);
	if (!c->start)
		return 0;
	put_big32(c->start + 4, type);
	c->crc = crc_of(0, c->start + 4, 4);
	c->before = out->size;
	return 1;
}

static int
finish_chunk(const Chunk *c, Output *out)
PROMISE(
	needs(object(c, sizeof(Chunk)) && object(c->start, 8) && object(out, sizeof(Output)))
	writes(bytes(c->start, 8), *out, heap)
)
{
	put_big32(c->start, out->size - c->before);
	uint8_t *const end = output_add(out, 4);
	if (!end)
		return 0;
	put_big32(end, c->crc);
	return 1;
}

static int
write_chunk(uint32_t type, const uint8_t *data, size_t n, Output *out)
PROMISE(
	needs(n <= INT32_MAX && object(data, n) && object(out, sizeof(Output)))
	writes(*out, heap)
)
{
	Chunk c;
	if (!start_chunk(&c, type, out) || !output_write(out, data, n))
		return 0;
	c.crc = crc_of(c.crc, data, n);
	return finish_chunk(&c, out);
}

/* ---- Which kind of file ---- */

INLINE uint32_t
pixel_at(const uint8_t *pixels, size_t i)
{
	uint32_t color;
	memcpy(&color, pixels + 4 * i, 4);
	return color;
}

#define PIXELS(pixels, n) (n >= 1 && n <= WIDEST * WIDEST && object(pixels, 4 * n))

/* Do all pixels have these bits, or none of them? */
STEP int
all_opaque(const uint8_t *pixels, size_t n)
PROMISE(needs(PIXELS(pixels, n)) writes())
{
	size_t i = 0;
	for (; i + 16 <= n; i += 16)
	LOOP(writes(i) keeps(i <= n) lessens(n - i)) {
		const uint8_t *const q = pixels + 4 * i;
		const vec all = wasm_v128_and(wasm_v128_and(wasm_v128_load(q), wasm_v128_load(q + 16)), wasm_v128_and(wasm_v128_load(q + 32), wasm_v128_load(q + 48)));
		if ((wasm_i8x16_bitmask(wasm_i8x16_eq(all, wasm_i32x4_const_splat(-1))) & 0x8888) != 0x8888)
			return 0;
	}
	for (; i < n; i++) COUNTS(i, n)
		if (pixel_at(pixels, i) >> 24 != 255)
			return 0;
	return 1;
}

STEP int
all_gray(const uint8_t *pixels, size_t n)
PROMISE(needs(PIXELS(pixels, n)) writes())
{
	size_t i = 0;
	const vec colors = SPLAT32(0xffff);
	for (; i + 4 <= n; i += 4)
	LOOP(writes(i) keeps(i <= n) lessens(n - i)) {
		const vec v = wasm_v128_load(pixels + 4 * i);
		if (wasm_v128_any_true(wasm_v128_and(wasm_v128_xor(v, wasm_u32x4_shr(v, 8)), colors)))
			return 0;
	}
	for (; i < n; i++) COUNTS(i, n) {
		const uint32_t color = pixel_at(pixels, i);
		if ((color ^ color >> 8) & 0xffff)
			return 0;
	}
	return 1;
}

/* The place of a color, or the one for it if it isn't there. Some are always free. */
static unsigned
find_slot(const uint32_t *key, const uint8_t *used, uint32_t factor, uint32_t color)
PROMISE(
	needs(object(key, 4 * SLOTS) && object(used, SLOTS))
	writes()
	gives(returned < SLOTS)
)
{
	unsigned slot = color_place(color, factor, 10);
	for (int left = SLOTS; left && used[slot] && key[slot] != color; left--)
	LOOP(writes(left, slot) keeps(left >= 0 && slot < SLOTS) lessens(left))
		slot = (slot + 1) % SLOTS;
	return slot;
}

#define FAR_FROM(slot, factor, color) (((slot) - color_place(color, factor, 10)) % SLOTS)

/* Move all colors to where another factor puts them. Returns how far one of them is from its place, at most. */
static unsigned
move_colors(Palette *p, uint8_t used[SLOTS], uint32_t factor)
PROMISE(
	needs(object(p, sizeof(Palette)) && object(used, SLOTS) && p->count >= 0 && p->count <= COLORS)
	writes(bytes(p->key, sizeof(p->key)), bytes(used, SLOTS))
)
{
	unsigned far = 0;
	memset(used, 0, SLOTS);
	for (int i = 0; i < p->count; i++) COUNTS(i, p->count, far, bytes(p->key, sizeof(p->key)), bytes(used, SLOTS)) {
		const unsigned slot = find_slot(p->key, used, factor, p->colors[i]), n = FAR_FROM(slot, factor, p->colors[i]);
		used[slot] = 1;
		p->key[slot] = p->colors[i];
		far = n > far ? n : far;
	}
	return far;
}

/* The colors which are not opaque come first, because only these need a tRNS chunk. */
static void
png_sort_colors(uint32_t *colors, int count)
PROMISE(needs(count >= 0 && count <= COLORS && object(colors, 4 * COLORS)) writes(bytes(colors, 4 * COLORS)))
{
	uint32_t opaque[COLORS];
	int n = 0, clear = 0;
	for (int i = 0; i < count; i++)
	LOOP(writes(i, n, clear, whole(opaque), bytes(colors, 4 * COLORS)) keeps(i >= 0 && i <= count && n >= 0 && n <= i && clear == i - n) lessens(count - i))
		if (colors[i] >> 24 == 255)
			opaque[n++] = colors[i];
		else
			colors[clear++] = colors[i];
	memcpy(colors + clear, opaque, 4 * n);
}

/* Collect the colors, unless there are too many. */
STEP int
find_colors(Palette *p, const uint8_t *pixels, size_t n)
PROMISE(
	needs(object(p, sizeof(Palette)) && PIXELS(pixels, n))
	writes(whole(p))
	gives(p->count >= 0 && p->count <= COLORS)
)
{
	uint8_t used[SLOTS] = { 0 };
	p->count = 0;
	uint32_t factor = FIRST_FACTOR;
	int moves = 0;
	uint32_t previous = ~pixel_at(pixels, 0);
	for (size_t i = 0; i < n; i++)
	LOOP(writes(i, previous, factor, moves, whole(used), whole(p)) keeps(i <= n && moves >= 0 && moves <= MOST_MOVES && p->count >= 0 && p->count <= COLORS) lessens(n - i)) {
		/* Skip what is the same as the pixels before. */
		while (i && i + 4 <= n && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(pixels + 4 * i), wasm_v128_load(pixels + 4 * i - 4))))
		LOOP(writes(i) keeps(i >= entered(i) && i <= n) lessens(n - i))
			i += 4;
		if (i == n)
			break;
		const uint32_t color = pixel_at(pixels, i);
		if (color == previous)
			continue;
		previous = color;
		const unsigned slot = find_slot(p->key, used, factor, color);
		if (used[slot])
			continue;
		if (p->count == COLORS)
			return 0;
		used[slot] = 1;
		p->key[slot] = color;
		p->colors[p->count++] = color;
		for (unsigned far = FAR_FROM(slot, factor, color); far >= FAR_PLACE && moves < MOST_MOVES; moves++)
		LOOP(
			writes(far, moves, factor, bytes(p->key, sizeof(p->key)), whole(used))
			keeps(moves >= 0 && moves <= MOST_MOVES)
			lessens(MOST_MOVES - moves)
		)
			far = move_colors(p, used, factor = NEXT_FACTOR(factor));
	}
	p->factor = factor;
	png_sort_colors(p->colors, p->count);
	for (int i = 0; i < p->count; i++)
	LOOP(writes(i, bytes(p->index, sizeof(p->index))) keeps(i >= 0 && i <= p->count) lessens(p->count - i))
		p->index[find_slot(p->key, used, factor, p->colors[i])] = i;
	return 1;
}

static void
choose_kind(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && w->stride == 4 * (size_t) w->from.w && object(w->palette, sizeof(Palette)))
	writes(w->kind, w->depth, w->direct, whole(w->palette))
	gives(w->direct == GRAY || w->direct == GRAY_ALPHA || w->direct == RGB || w->direct == RGBA)
	gives(KIND(w) && w->palette->count >= 0 && w->palette->count <= COLORS)
)
{
	const uint8_t *const p = w->from.pixels;
	const size_t pixels = picture_size(w->from.w, w->from.h) / 4;
	const int few = find_colors(w->palette, p, pixels) && w->palette->count <= (int) (pixels / 12), count = w->palette->count;
	/* Gray files can't have a profile for RGB. */
	const int opaque = all_opaque(p, pixels), gray = !w->from.profile_size && all_gray(p, pixels);
	w->direct = gray ? opaque ? GRAY : GRAY_ALPHA : opaque ? RGB : RGBA;
	w->kind = w->direct;
	w->depth = 8;
	if (few && (!gray || !opaque || count <= 16)) {
		w->kind = PALETTE;
		w->depth = count > 16 ? 8 : count > 4 ? 4 : count > 2 ? 2 : 1;
	}
}

/* What follows from the kind and the width */
static void
measure_rows(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && KIND(w) && w->from.w >= 1 && w->from.w <= WIDEST)
	writes(w->order, w->unit, w->row)
	gives(MEASURED(w))
)
{
	static const int8_t orders[][16] = {
		[GRAY] = { 0, 4, 8, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1 },
		[GRAY_ALPHA] = { 0, 3, 4, 7, 8, 11, 12, 15, -1, -1, -1, -1, -1, -1, -1, -1 },
		[RGB] = { 2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, -1, -1, -1, -1 },
		[RGBA] = { 2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15 },
	};
	w->order = wasm_v128_load(orders[w->kind]);
	w->unit = w->kind == RGB ? 3 : w->kind == RGBA ? 4 : w->kind == GRAY_ALPHA ? 2 : 1;
	w->row = w->depth == 8 ? (size_t) w->from.w * w->unit : ((size_t) w->from.w * w->depth + 7) / 8;
}

/* ---- Palettes ---- */

static uint8_t
index_of(const Palette *p, uint32_t factor, uint32_t color)
PROMISE(needs(object(p, sizeof(Palette))) writes())
{
	unsigned slot = color_place(color, factor, 10);
	for (int left = SLOTS; left && p->key[slot] != color; left--)
	LOOP(writes(left, slot) keeps(left >= 0 && slot < SLOTS) lessens(left))
		slot = (slot + 1) % SLOTS;
	return p->index[slot];
}

/* The number of each color in a row */
STEP void
find_indices(const Palette *p, const uint8_t *row, uint8_t *to, int width)
PROMISE(
	needs(width >= 1 && width <= WIDEST && object(p, sizeof(Palette)) && object(row, 4 * width) && object(to, width))
	writes(whole(to))
)
{
	const uint32_t factor = p->factor;
	uint32_t color = ~little32(row);
	uint8_t index = 0;
	for (int x = 0; x < width;)
	LOOP(writes(x, color, index, whole(to)) keeps(x >= 0 && x <= width) lessens(width - x)) {
		if (x + 16 <= width) {
			const vec same = wasm_i32x4_splat(color);
			const uint8_t *const q = row + 4 * x;
			if (wasm_i32x4_all_true(wasm_v128_and(
				wasm_v128_and(wasm_i32x4_eq(wasm_v128_load(q), same), wasm_i32x4_eq(wasm_v128_load(q + 16), same)),
				wasm_v128_and(wasm_i32x4_eq(wasm_v128_load(q + 32), same), wasm_i32x4_eq(wasm_v128_load(q + 48), same))))) {
				wasm_v128_store(to + x, wasm_i8x16_splat(index));
				x += 16;
				continue;
			}
		}
		const int end = x + 16 < width ? x + 16 : width;
		for (; x < end; x++) COUNTS(x, end, color, index, whole(to)) {
			const uint32_t next = pixel_at(row, x);
			if (next != color) {
				color = next;
				index = index_of(p, factor, color);
			}
			to[x] = index;
		}
	}
}

/* Several indices in each byte. The first one has the highest bits. */
STEP void
pack_indexes(uint8_t *out, const uint8_t *from, int width, int depth)
PROMISE(
	needs(width >= 1 && width <= WIDEST && (depth == 1 || depth == 2 || depth == 4))
	needs(object(from, width + 15) && object(out, (width + 15) / 16 * 2 * depth))
	writes(whole(out))
)
{
	const vec low = wasm_i16x8_const_splat(255), reversed = wasm_i8x16_const(7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8);
	for (int x = 0; x < width; x += 16)
	LOOP(writes(x, whole(out)) keeps(x >= 0 && x < width + 16 && x % 16 == 0) lessens(width + 16 - x)) {
		uint8_t *const to = out + x / 8 * depth;
		vec v = wasm_v128_load(from + x);
		if (depth == 1) {
			const uint16_t bits = wasm_i8x16_bitmask(wasm_i8x16_shl(pick(v, reversed), 7));
			memcpy(to, &bits, 2);
			continue;
		}
		v = wasm_v128_and(wasm_v128_or(wasm_i16x8_shl(v, depth), wasm_u16x8_shr(v, 8)), low);
		v = wasm_u8x16_narrow_i16x8(v, v);
		if (depth == 2) {
			v = wasm_v128_and(wasm_v128_or(wasm_i16x8_shl(v, 4), wasm_u16x8_shr(v, 8)), low);
			wasm_v128_store32_lane(to, wasm_u8x16_narrow_i16x8(v, v), 0);
		}
		else
			wasm_v128_store64_lane(to, v, 0);
	}
}

/* ---- Filters ---- */

/* Half of the sum, rounded down */
INLINE vec
half_sum(vec a, vec b)
{
	return wasm_i8x16_sub(wasm_u8x16_avgr(a, b), wasm_v128_and(wasm_v128_xor(a, b), SPLAT8(1)));
}

/* The one of the three which is the nearest to a + b - c, where c is the pixel
 * between the others. The first one wins if there are several.
 * The distances for a and b are |b - c| and |a - c|. The one for c is their sum
 * if both have the same direction, so it can't be the smallest one, or the
 * difference between them. */
INLINE vec
paeth(vec a, vec b, vec c)
{
	const vec zero = wasm_i32x4_const_splat(0);
	const vec a_up = wasm_u8x16_sub_sat(a, c), a_down = wasm_u8x16_sub_sat(c, a);
	const vec b_up = wasm_u8x16_sub_sat(b, c), b_down = wasm_u8x16_sub_sat(c, b);
	const vec for_a = wasm_v128_or(b_up, b_down), for_b = wasm_v128_or(a_up, a_down);
	/* The smaller distance, or 0 for the same direction */
	const vec least = wasm_v128_or(wasm_u8x16_min(a_up, b_down), wasm_u8x16_min(a_down, b_up));
	const vec more = wasm_u8x16_sub_sat(for_a, for_b), less = wasm_u8x16_sub_sat(for_b, for_a);
	const vec best = wasm_v128_bitselect(a, b, wasm_i8x16_eq(more, zero));
	return wasm_v128_bitselect(best, c, wasm_i8x16_eq(wasm_u8x16_sub_sat(least, wasm_v128_or(more, less)), zero));
}

INLINE vec
filtered(int filter, vec here, vec left, vec above, vec corner)
{
	switch (filter) {
	case SUB: return wasm_i8x16_sub(here, left);
	case UP: return wasm_i8x16_sub(here, above);
	case AVERAGE: return wasm_i8x16_sub(here, half_sum(left, above));
	case PAETH: return wasm_i8x16_sub(here, paeth(left, above, corner));
	default: return here;
	}
}

/* Four pixels, and those to their left. The last ones of the vector before are
 * among these. */
#define LEFT_OF(before, here) wasm_i32x4_shuffle(before, here, 3, 4, 5, 6)

/* Write a row of at least four pixels, which has `stride` bytes more than the one above it.
 * It writes up to a vector behind the end. */
#define FILTER_NEEDS \
	needs(width >= 4 && width <= WIDEST && unit >= 1 && unit <= 4 && stride <= 4 * WIDEST) \
	needs(object(above, stride + 4 * width) && object(to, width * unit + sizeof(vec))) \
	writes(whole(to))
INLINE void
filter_pixels(const uint8_t *above, size_t stride, uint8_t *to, int width, int unit, vec order, const int filter)
{
	vec left = wasm_i32x4_const_splat(0), corner = left;
	const uint8_t *const first = above, *row = above + stride, *const last = row + 4 * (width - 4);
	uint8_t *const out = to;
	(void) first, (void) out;
	for (;; row += sizeof(vec), above += sizeof(vec), to += 4 * unit)
	LOOP(
		writes(row, above, to, left, corner, whole(to))
		keeps(together(above, first) && moved(above, first) <= 4 * (width - 4) && moved(above, first) % 16 == 0)
		keeps(together(row, first) && moved(row, first) == stride + moved(above, first))
		keeps(together(to, out) && 4 * moved(to, out) == unit * moved(above, first))
		lessens(4 * width - moved(above, first))
	) {
		remember(row, first);
		remember(above, first);
		remember(to, out);
		const vec here = wasm_v128_load(row), up = filter == SUB || filter == NONE ? left : wasm_v128_load(above);
		wasm_v128_store(to, pick(filtered(filter, here, LEFT_OF(left, here), up, LEFT_OF(corner, up)), order));
		left = here;
		corner = up;
		if (row + sizeof(vec) > last)
			break;
	}
	/* The rest, together with some which are there already */
	const int again = (row + sizeof(vec) - last) / 4;
	if (again == 4)
		return;
	row = last;
	above += sizeof(vec) - 4 * again;
	to += 4 * unit - again * unit;
	const vec up = wasm_v128_load(above);
	wasm_v128_store(to, pick(filtered(filter, wasm_v128_load(row), wasm_v128_load(row - 4), up, wasm_v128_load(above - 4)), order));
}

#define FILTER_ROW(name, filter) STEP void \
name(const uint8_t *above, size_t stride, uint8_t *to, int width, int unit, vec order) \
PROMISE(FILTER_NEEDS) \
{ \
	filter_pixels(above, stride, to, width, unit, order, filter); \
}
FILTER_ROW(copy_pixels, NONE)
FILTER_ROW(filter_sub, SUB)
FILTER_ROW(filter_up, UP)
FILTER_ROW(filter_average, AVERAGE)
FILTER_ROW(filter_paeth, PAETH)

static void
write_filtered(int filter, const uint8_t *above, size_t stride, uint8_t *to, int width, int unit, vec order)
PROMISE(FILTER_NEEDS)
{
	switch (filter) {
	case SUB: filter_sub(above, stride, to, width, unit, order); break;
	case UP: filter_up(above, stride, to, width, unit, order); break;
	case AVERAGE: filter_average(above, stride, to, width, unit, order); break;
	case PAETH: filter_paeth(above, stride, to, width, unit, order); break;
	default: copy_pixels(above, stride, to, width, unit, order);
	}
}

/* ---- The choice of a filter ---- */

/* Rows can stay as they are, and the compressor finds pixels which are the same
 * as others before. Or a filter leaves only small differences, which have short
 * codes. These functions estimate for one row how much either takes, in eighths
 * of a bit. The numbers were fitted to the real sizes of many pictures. */

enum { BLOCK = 16 };               /* pixels */

/* They look at so many blocks behind the first pixel of a row, which has `stride` bytes
 * more than the one above it. */
#define BLOCKS_NEEDS needs(blocks >= 1 && blocks <= WIDEST / BLOCK && stride <= 4 * WIDEST && object(above, stride + 4 * (BLOCK * blocks + 1)))
#define BLOCKS PROMISE(BLOCKS_NEEDS writes())

/* One bit for each pixel of a block, from four masks */
INLINE uint32_t
pixel_bits(const vec masks[4])
{
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(masks[0], masks[1]), wasm_i16x8_narrow_i32x4(masks[2], masks[3])));
}

INLINE uint32_t
sum_of(vec sums)
{
	const vec pairs = wasm_i32x4_add(sums, swap_halves(sums));
	return wasm_u32x4_extract_lane(pairs, 0) + wasm_u32x4_extract_lane(pairs, 1);
}

/* The row as it is. New bytes are literals. Each pixel that doesn't continue a
 * repetition or a copy of the row above needs a match. */
STEP uint32_t
plain_cost(const uint8_t *above, size_t stride, int blocks)
BLOCKS
{
	const vec one = SPLAT8(1);
	vec changed = wasm_i32x4_const_splat(0);
	uint32_t matches = 0, left_bits = 0, up_bits = 0;
	above += 4;
	for (int i = 0; i < blocks; i++) COUNTS(i, blocks, changed, matches, left_bits, up_bits) {
		vec left_same[4], up_same[4];
		const uint8_t *const over = above + 4 * BLOCK * i, *const row = over + stride;
		for (int k = 0; k < 4; k++) COUNTS(k, 4, changed, whole(left_same), whole(up_same)) {
			const vec here = wasm_v128_load(row + 16 * k), left = wasm_v128_load(row + 16 * k - 4), up = wasm_v128_load(over + 16 * k);
			left_same[k] = wasm_i32x4_eq(here, left);
			up_same[k] = wasm_i32x4_eq(here, up);
			const vec known = wasm_v128_or(wasm_i8x16_eq(here, left), wasm_i8x16_eq(here, up));
			changed = wasm_i16x8_add(changed, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_andnot(one, known)));
		}
		left_bits = left_bits >> BLOCK | pixel_bits(left_same) << BLOCK;
		up_bits = up_bits >> BLOCK | pixel_bits(up_same) << BLOCK;
		const uint32_t continued = (left_bits & left_bits << 1) | (up_bits & up_bits << 1);
		matches += __builtin_popcount(~continued >> BLOCK);
	}
	return 114 + 96 * matches + 40 * sum_of(wasm_u32x4_extadd_pairwise_u16x8(changed));
}

/* The row with each filter. It returns the best one. */
STEP int
best_filter(const uint8_t *above, size_t stride, int blocks, uint32_t *costs)
PROMISE(BLOCKS_NEEDS needs(object(costs, 4 * FILTERS)) writes(whole(costs)) gives(returned >= SUB && returned < FILTERS))
{
	/* log2(1 + x) in eighths of a bit, for 0 to 15, and what the higher bits add */
	const vec small = KEPT8(0, 8, 13, 16, 19, 21, 22, 24, 25, 27, 28, 29, 30, 30, 31, 32);
	const vec large = KEPT8(0, 5, 11, 14, 17, 19, 21, 23, 24, 24, 24, 24, 24, 24, 24, 24);
	const vec nibble = SPLAT8(15), zero = wasm_i32x4_const_splat(0), one = SPLAT8(1);
	vec sums[FILTERS] = { zero, zero, zero, zero, zero }, counts[FILTERS] = { zero, zero, zero, zero, zero };
	uint32_t runs[FILTERS] = { 0 }, bits[FILTERS] = { 0 };
	above += 4;
	WALKS(above);
	for (int i = 0; i < blocks; i++, above += 4 * BLOCK)
	LOOP(
		writes(i, above, whole(sums), whole(counts), whole(runs), whole(bits))
		keeps(i >= 0 && i <= blocks && WALKED(above, 4 * BLOCK * i))
		lessens(blocks - i)
	) {
		AGAIN(above);
		vec zeros[FILTERS][4], part[FILTERS] = { zero, zero, zero, zero, zero };
		const uint8_t *const over = above, *const row = over + stride;
		for (int k = 0; k < 4; k++) COUNTS(k, 4, whole(zeros), whole(part), whole(counts)) {
			const vec here = wasm_v128_load(row + 16 * k), left = wasm_v128_load(row + 16 * k - 4);
			const vec up = wasm_v128_load(over + 16 * k), corner = wasm_v128_load(over + 16 * k - 4);
#define TRY(filter) do { \
	const vec rest = filtered(filter, here, left, up, corner), size = wasm_i8x16_abs(rest); \
	const vec cost = wasm_i8x16_add(pick(small, wasm_u8x16_min(size, nibble)), pick(large, wasm_v128_and(wasm_u16x8_shr(size, 4), nibble))); \
	part[filter] = wasm_i16x8_add(part[filter], wasm_u16x8_extadd_pairwise_u8x16(cost)); \
	counts[filter] = wasm_i16x8_add(counts[filter], wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_andnot(one, wasm_i8x16_eq(rest, zero)))); \
	zeros[filter][k] = wasm_i32x4_eq(rest, zero); \
} while (0)
			TRY(SUB);
			TRY(UP);
			TRY(AVERAGE);
			TRY(PAETH);
		}
		/* Where a pixel without a difference is followed by one with some */
		for (int j = SUB; j < FILTERS; j++) COUNTS(j, FILTERS, whole(sums), whole(runs), whole(bits)) {
			sums[j] = wasm_i32x4_add(sums[j], wasm_u32x4_extadd_pairwise_u16x8(part[j]));
			bits[j] = bits[j] >> BLOCK | pixel_bits(zeros[j]) << BLOCK;
			runs[j] += __builtin_popcount((~bits[j] & bits[j] << 1) >> BLOCK);
		}
	}
	int best = SUB;
	uint32_t least = UINT32_MAX;
	for (int j = SUB; j < FILTERS; j++)
	LOOP(writes(j, best, least, whole(costs)) keeps(j >= SUB && j <= FILTERS && best >= SUB && best < FILTERS) lessens(FILTERS - j)) {
		costs[j] = 978 + 116 * runs[j] + sum_of(sums[j]) + 30 * sum_of(wasm_u32x4_extadd_pairwise_u16x8(counts[j]));
		if (sum_of(sums[j]) < least) {
			least = sum_of(sums[j]);
			best = j;
		}
	}
	return best;
}

/* In a narrow row, all pixels count. A wide one has enough of them in whole blocks. A row
 * that costs less than BLANK as it is needs no filter. */
enum { NARROW = 8 * BLOCK, BLANK = 800 };

/* Which filter is the best one for rows like the one below this? With `always`, it has to be
 * one of them. */
static int
choose_filter(const uint8_t *above, size_t stride, int width, int previous, int always)
PROMISE(
	needs(width >= 1 && width <= WIDEST && stride <= 4 * WIDEST && object(above, stride + 4 * width))
	writes()
	gives(returned >= NONE && returned < FILTERS)
)
{
	uint8_t small[2][4 * (NARROW + 1)];
	if (width <= NARROW) {
		/* Repeat the last pixel until there are whole blocks. */
		const int full = width <= BLOCK ? BLOCK + 1 : (width + BLOCK - 2) / BLOCK * BLOCK + 1;
		memcpy(small[0], above, 4 * width);
		memcpy(small[1], above + stride, 4 * width);
		WIDE_LOOP
		for (int i = 4 * width; i < 4 * full; i++) COUNTS(i, 4 * full, whole(small)) {
			small[0][i] = small[0][i - 4];
			small[1][i] = small[1][i - 4];
		}
		above = small[0];
		stride = sizeof(small[0]);
		width = full;
	}
	const int blocks = (width - 1) / BLOCK;
	uint32_t costs[FILTERS];
	if (always)
		return best_filter(above, stride, blocks, costs);
	const uint32_t plain = plain_cost(above, stride, blocks);
	if (plain < BLANK)
		return NONE;
	const int best = best_filter(above, stride, blocks, costs);
	/* Every change of the way costs something as well. */
	return costs[best] < plain / 16 * (previous < 0 ? 16 : previous ? 19 : 13) ? best : NONE;
}

/* ---- Rows ---- */

enum { GROUP = 8 };                /* rows with the same filter */

/* The row above another one of the picture. That is `stride` bytes further. */
INLINE const uint8_t *
row_above(const Writer *w, int y)
{
	return w->from.pixels + row_offset(y - 1, w->from.h, w->stride);
}

STEP void
fill_filtered(const Writer *w, int y, int filter, uint8_t *to)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && w->unit >= 1 && w->unit <= 4 && y >= 0 && y < w->from.h)
	needs(filter >= NONE && filter < FILTERS && object(to, w->from.w * w->unit + sizeof(vec)))
	writes(whole(to))
)
{
	const int width = w->from.w;
	/* Nothing looks above the first row. */
	const uint8_t *const above = y ? row_above(w, y) : w->from.pixels;
	const size_t stride = y ? w->stride : 0;
	if (width >= 4) {
		write_filtered(filter, above, stride, to, width, w->unit, w->order);
		return;
	}
	uint8_t small[2 * sizeof(vec)] = { 0 };
	if (y)
		memcpy(small, above, 4 * width);
	memcpy(small + sizeof(vec), above + stride, 4 * width);
	uint8_t result[2 * sizeof(vec)];
	write_filtered(filter, small, sizeof(vec), result, 4, w->unit, w->order);
	memcpy(to, result, width * w->unit);
}

/* Write some rows into the window of the compressor. */
static void
fill_rows(Writer *w, int y, int n, uint8_t *to)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(n >= 1 && n <= GROUP && y >= 0 && y < w->from.h && n <= w->from.h - y && w->filter >= NONE && w->filter < FILTERS)
	needs(object(to, n * (w->row + 1) + sizeof(vec)))
	writes(whole(to), w->filter)
	writes(w->kind == PALETTE: whole(w->indices))
	gives(w->filter >= NONE && w->filter < FILTERS)
)
{
	const int width = w->from.w;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(to), w->filter; w->kind == PALETTE: whole(w->indices))
		keeps(i >= 0 && i <= n && w->filter >= NONE && w->filter < FILTERS)
		lessens(n - i)
	) {
		uint8_t *const at = to + i * (w->row + 1);
		if (w->kind == PALETTE) {
			const uint8_t *const row = w->from.pixels + row_offset(y + i, w->from.h, w->stride);
			at[0] = NONE;
			if (w->depth == 8)
				find_indices(w->palette, row, at + 1, width);
			else {
				find_indices(w->palette, row, w->indices, width);
				memset(w->indices + width, 0, sizeof(vec));
				pack_indexes(at + 1, w->indices, width, w->depth);
			}
			continue;
		}
		if (w->way == EACH_ROW || w->way == EACH_QUICKLY)
			w->filter = y + i ? choose_filter(row_above(w, y + i), w->stride, width, -1, 1) : SUB;
		at[0] = y + i || !w->filter ? w->filter : SUB;
		fill_filtered(w, y + i, at[0], at + 1);
	}
}

/* Is the row below this one the same? Proof: any-loads */
STEP int
same_row(const uint8_t *above, size_t stride, int width)
PROMISE(
	needs(width >= 1 && width <= WIDEST && stride <= 4 * WIDEST && object(above, stride + 4 * width))
	writes()
)
{
	const uint8_t *const row = above + stride;
	int x = 0;
	for (; x + 16 <= width; x += 16)
	LOOP(writes(x) keeps(x >= 0 && x <= width) lessens(width - x)) {
		const uint8_t *const a = row + 4 * x, *const b = above + 4 * x;
#define OTHER(i) wasm_v128_xor(wasm_v128_load(a + 16 * (i)), wasm_v128_load(b + 16 * (i)))
		if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(OTHER(0), OTHER(1)), wasm_v128_or(OTHER(2), OTHER(3)))))
			return 0;
#undef OTHER
	}
	for (; x < width; x++) COUNTS(x, width)
		if (pixel_at(row, x) != pixel_at(above, x))
			return 0;
	return 1;
}

/* A few rows at once are in the fastest memory. */
enum { FAST = 16384 };
/* The time for the choice of filters and blocks. Pictures that are WIDE have 0.3 % more bytes with less of it, but some have
 * up to 14 %. All others get the best choice. In LARGE ones without a palette, more blocks take 2 % of the time. */
enum { WIDE = 512, LARGE = 400000 };
/* Pictures that are too large for deflate_small() can still get the cheapest path, but only with a palette: for others, the
 * usual search is often better, because it looks for whole pixels. */
/* In promises: this is the only path for this writer, and the memory for it stays. */
#define FIRST_PATH(w) needs(!HAS_PATH(w) || missing(w->deflater->paths))
#define PATH_GIVES(w) gives(SAME_BUFFERS(w->deflater)) gives(HAS_PATH(w) || SAME_PATHS(w->deflater)) gives(!HAS_PATH(w) || PATHS_KNOWN(w->deflater))
#define HAS_PATH(w) ((w)->from.effort == EFFORT_SMALL && (w)->kind == PALETTE && ((w)->row + 1) * (w)->from.h > SMALL_ROOM)

/* The compressor gets all rows of a small picture at once, and takes its time.
 * With a limit, see deflate_measure(). */
static int
compress_well(Writer *w, uint32_t crc, size_t limit)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w) && TARGET(w))
	writes(NEW_DATA(w))
	writes(w->kind == PALETTE: whole(w->indices))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	const size_t line = w->row + 1;
	deflate_start(w->deflater, line, w->unit, crc, w->out);
	if (w->from.effort == EFFORT_FAST)
		deflate_quickly(w->deflater);
	if (limit)
		deflate_measure(w->deflater, limit);
	uint8_t *const to = deflate_small_room(w->deflater);
	size_t size = 0;
	for (int y = 0; y < w->from.h; y++, size += line)
	LOOP(
		writes(y, size, w->filter, whole(w->deflater->window); w->kind == PALETTE: whole(w->indices))
		keeps(y >= 0 && y <= w->from.h && size <= SMALL_ROOM && (y == 0 || size > 0))
		lessens(w->from.h - y)
	) {
		if (size + line > SMALL_ROOM)
			return 0;
		w->filter = NONE;
		fill_rows(w, y, 1, to + size);
	}
	return deflate_small(w->deflater, size);
}

#if defined(CBMC) && !defined(WITH_PATH)
#define WITH_PATH (HAS_PATH(w) && !limit)
#endif
/* Compress all rows. With a limit, see deflate_measure(). Proof: cases WITH_PATH */
static int
compress_rows(Writer *w, uint32_t crc, size_t limit)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && !WITH_PATH == !(HAS_PATH(w) && !limit))
	needs(!WITH_PATH || missing(w->deflater->paths))
	writes(NEW_DATA(w))
	writes(w->kind == PALETTE: whole(w->indices))
	gives(SAME_BUFFERS(w->deflater))
	gives(WITH_PATH || SAME_PATHS(w->deflater))
	gives(!WITH_PATH || PATHS_KNOWN(w->deflater))
)
{
	Deflater *const d = w->deflater;
	const size_t line = w->row + 1, stride = w->stride;
	const int width = w->from.w, height = w->from.h, copies = w->way != NO_FILTER;
	deflate_start(d, line, w->unit, crc, w->out);
	if (w->from.effort == EFFORT_FAST)
		deflate_quickly(d);
	if (limit)
		deflate_measure(d, limit);
	if (limit == SIZE_MAX && w->enough)
		deflate_give_up(d, w->enough);
	if (w->patient && (w->way == EACH_ROW || w->way == NO_FILTER || w->kind == PALETTE))
		deflate_patiently(d, w->kind != PALETTE && width > WIDE && width * height > LARGE ? SEARCHING : PATIENT);
	if (HAS_PATH(w) && !limit && !deflate_thoroughly(d, line * height))
		return 0;
	w->filter = NONE;
	for (int y = 0, chosen = -GROUP, n; y < height; y += n)
	LOOP(
		writes(y, chosen, n, w->filter, *w->out, NEW_ROWS(d); w->kind == PALETTE: whole(w->indices); WITH_PATH: NEW_WALK(d))
		keeps(y >= 0 && y <= height && chosen >= -GROUP && chosen <= y && w->filter >= NONE && w->filter < FILTERS)
		keeps(GOES_ON(d) && d->thorough >= 0 && (WITH_PATH || d->thorough == 0) && (y == 0 || d->filled - d->oldest >= d->row))
		lessens(height - y)
	) {
		if (y && copies && same_row(row_above(w, y), stride, width)) {
			n = 1;
			if (!deflate_same_row(d, UP))
				return 0;
			continue;
		}
		for (n = 1; n < GROUP && (n + 1) * line <= FAST && y + n < height && !(copies && same_row(row_above(w, y + n), stride, width));)
		LOOP(writes(n) keeps(n >= 1 && n <= GROUP && n <= height - y && (n == 1 || n * line <= FAST)) lessens(GROUP - n))
			n++;
		if (w->way == IN_GROUPS && w->kind != PALETTE && y - chosen >= GROUP && y + n / 2) {
			w->filter = choose_filter(row_above(w, y + n / 2), stride, width, chosen < 0 ? -1 : w->filter, 0);
			chosen = y;
		}
		fill_rows(w, y, n, deflate_room(d, n * line));
		if (!deflate_push(d, n * line, w->filter ? FILTERED : PLAIN) || w->out->size > w->most)
			return 0;
	}
	return deflate_end(d);
}

/* ---- Filters or none? ---- */

/* Mixed rows help neither the search for copies nor the codes for small differences. So one
 * decision for the whole picture is better, except in photos. */

enum {
	ICON = 1 << 10, TINY = 1 << 12, /* pixels: Try everything, or almost. */
	SMALL = 1 << 14,               /* pixels: Each row gets its own filter. */
	LOOKS = 32,                    /* rows that tell about the others */
	FEW_LOOKS = 8,                 /* and some at other distances, to notice what those can't see */
	PAIR_BITS = 12,
	LEAST_SEEN = 50,               /* A few pixels don't tell much. */
	BANDS = 8, BAND = 8,           /* parts of the picture for a trial or a sample, and their rows */
	/* rows: A trial takes little of the time. If the picture is WIDE, a sample has to do, and the estimate for no filters
	 * has to be clearer, because that search takes longer. */
	TALL = 256,
	FEW_BANDS = 5, APART = 48,     /* A sample has a band for so many rows, but at least a few. */
	PART = 192,                    /* pixels of a row in a sample */
};

/* What some rows tell */
typedef struct {
	uint64_t plain, filtered;      /* about how much they take, see plain_cost() */
	uint32_t new_ones, known;      /* pixels unlike their neighbours, and those of them with a pair that was there before */
	uint64_t own, other;           /* rows with their best way, and with that of the row before */
} Impression;

/* Count pixels that differ from the one on the left and the one above. After a filter, all
 * of them take space. But if the same two pixels were somewhere before, a copy is short. */
STEP void
count_new(Impression *to, uint32_t *pairs, const uint8_t *above, size_t stride, int width)
PROMISE(
	needs(object(to, sizeof(Impression)) && object(pairs, 4 << PAIR_BITS))
	needs(width >= 1 && width <= WIDEST && stride <= 4 * WIDEST && object(above, stride + 4 * width))
	writes(to->new_ones, to->known, whole(pairs))
)
{
	const uint8_t *const row = above + stride;
	uint32_t left = pixel_at(row, 0);
	for (int x = 1; x < width; x++) COUNTS(x, width, left, to->new_ones, to->known, whole(pairs)) {
		const uint32_t color = pixel_at(row, x);
		if (color != left && color != pixel_at(above, x)) {
			const uint32_t pair = (color * 0x85ebca77 ^ left) * 0x9e3779b1;
			uint32_t *const slot = pairs + (pair >> (32 - PAIR_BITS));
			to->new_ones++;
			to->known += *slot == pair;
			*slot = pair;
		}
		left = color;
	}
}

/* The i-th of n places below `room`, at distances that are never the same. With equal ones, all
 * places can be on the lines of a table, or none. */
INLINE int
place_of(int i, int n, int room)
PROMISE(
	needs(n >= 1 && n <= LOOKS && i >= 0 && i < n && room >= 1 && room <= WIDEST)
	writes()
	gives(returned >= 0 && returned < room)
)
{
	const int behind = (633 * i + 512) & 1023; /* The golden ratio never comes close to a period. */
	const int place = ((i << 10) + behind) * room / (n << 10);
	return place < room ? place : room - 1;
}

/* How much smaller are filtered rows? The result is 1024 if both ways are about equal, and
 * more if filters are better. The numbers were fitted to the real sizes of 480 pictures in
 * three sizes. The usual LOOKS rows have equal distances, and fewer have others. `mixed` says
 * whether some of them need another way than the ones before, like lines on a gradient. */
static uint32_t
rate_filters(const Writer *w, int looks, int *mixed)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && w->from.w > BLOCK && w->from.h >= 2 && looks >= 1 && looks <= LOOKS && object(mixed, sizeof(int)))
	writes(*mixed)
	gives(returned <= 4096)
)
{
	uint32_t pairs[1 << PAIR_BITS] = { 0 };
	Impression seen = { 0 };
	const int width = w->from.w, height = w->from.h, rows = height - 1 < looks ? height - 1 : looks;
	int before = -1;
	for (int i = 0; i < rows; i++)
	LOOP(
		writes(i, seen, whole(pairs), before)
		keeps(i >= 0 && i <= rows && seen.plain <= (uint64_t) i << 32 && seen.filtered <= (uint64_t) i << 32)
		keeps(before >= -1 && before < FILTERS && seen.own <= (uint64_t) i << 32 && seen.other <= (uint64_t) i << 32)
		lessens(rows - i)
	) {
		const int even = (2 * i + 1) * (height - 1) / (2 * rows), y = 1 + (looks == LOOKS ? even : place_of(i, rows, height - 1));
		const uint8_t *const above = row_above(w, y < height ? y : height - 1);
		uint32_t costs[FILTERS];
		const int best = best_filter(above, w->stride, (width - 1) / BLOCK, costs);
		costs[NONE] = plain_cost(above, w->stride, (width - 1) / BLOCK);
		seen.filtered += costs[best];
		seen.plain += costs[NONE];
		const int own = costs[NONE] < BLANK || costs[NONE] < costs[best] ? NONE : best;
		seen.own += costs[own];
		seen.other += costs[before < 0 ? own : before];
		before = own;
		count_new(&seen, pairs, above, w->stride, width);
	}
	*mixed = 4 * seen.other > 5 * seen.own;
	/* Gray has so few colors that this says nothing. */
	const uint32_t known = w->kind == GRAY ? 0 : 1024 * (uint64_t) seen.known / ((uint64_t) seen.new_ones + LEAST_SEEN);
	/* 1.05, and up to 0.48 more */
	const uint32_t limit = 1075 + 614 * (known < 819 ? known : 819) / 1024;
	const uint64_t rate = (seen.plain << 20) / (seen.filtered * limit + 1);
	return rate < 4096 ? rate : 4096;
}

/* The bytes of the pixels, if they are written in this way. SIZE_MAX if there are more than `enough`. */
static size_t
size_of(Writer *w, enum Ways way)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w))
	writes(NEW_DATA(w))
	writes(w->kind == PALETTE: whole(w->indices))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	w->way = way;
	return compress_rows(w, 0, SIZE_MAX) ? deflate_measured(w->deflater) : SIZE_MAX;
}

/* The same for some rows */
static size_t
size_of_band(const Writer *w, int first, int rows, enum Ways way)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE && first >= 0 && rows >= 1 && rows <= w->from.h && first <= w->from.h - rows)
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	Writer band = *w;
	inside(first, rows - 1, w->from.h - 1, w->stride);
	band.from.pixels += row_offset(first, w->from.h, w->stride);
	band.from.h = rows;
	return size_of(&band, way);
}

/* Try both ways with some bands of the picture. Proof: unwind try_bands.0:9 */
static enum Ways
try_bands(const Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE && w->from.h >= TALL)
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(returned == NO_FILTER || returned == IN_GROUPS)
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	size_t none = 0, some = 0;
	for (int i = 0; i < BANDS; i++) {
		const int first = (2 * i + 1) * (w->from.h - BAND) / (2 * BANDS);
		none += size_of_band(w, first, BAND, NO_FILTER);
		some += size_of_band(w, first, BAND, IN_GROUPS);
	}
	return none < some ? NO_FILTER : IN_GROUPS;
}

/* Copy one of the bands for a sample: a part of a few rows. */
static void
take_band(const Writer *w, int band, int bands, int width, int rows, int even, uint8_t *to)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && band >= 0 && band < bands && bands <= BANDS)
	needs(width >= 1 && width <= PART && width <= w->from.w && rows >= 1 && rows <= BAND && bands * rows <= w->from.h)
	needs(object(to, 4 * PART * rows))
	writes(whole(to))
)
{
	const int first = even ? (2 * band + 1) * (w->from.h - rows) / (2 * bands) : rows * band + place_of(band, bands, w->from.h - bands * rows + 1);
	const int left = (2 * band + 1) * (w->from.w - width) / (2 * bands);
	for (int y = 0; y < rows; y++)
	LOOP(writes(y, whole(to)) keeps(y >= 0 && y <= rows) lessens(rows - y))
		memcpy(to + 4 * PART * y, w->from.pixels + row_offset(first + y, w->from.h, w->stride) + 4 * left, 4 * width);
}

/* Is the usual way much worse than another one? Compress a sample: bands from the whole
 * height, and a part of their rows, further right in each one. All of them are one small
 * picture. So it shows if pixels or differences repeat, which the estimate can't see: with a
 * light gradient, each pixel is new, but the differences are the same again and again.
 * A sample is wrong by some percent, so only a big difference counts.
 * If there is doubt, the bands have unequal distances, and both ways with filters can win.
 * Proof: products; unwind try_sample.0:9 */
static enum Ways
try_sample(const Writer *w, enum Ways usual, int doubt)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE && usual >= IN_GROUPS && usual <= NO_FILTER)
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(returned == NO_FILTER || returned == IN_GROUPS || returned == EACH_ROW || returned == EACH_QUICKLY)
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	uint8_t pixels[4 * PART * BAND * BANDS];
	const int width = w->from.w < PART ? w->from.w : PART, rows = w->from.h < BAND ? w->from.h : BAND;
	const int many = w->from.h / APART, most = w->from.h / rows, few = most < FEW_BANDS ? most : FEW_BANDS;
	const int bands = many < few ? few : many < BANDS ? many : BANDS;
	for (int i = 0; i < bands; i++)
		take_band(w, i, bands, width, rows, !doubt, pixels + 4 * PART * rows * i);
	Writer sample = *w;
	sample.from.pixels = pixels;
	sample.from.w = width;
	sample.from.h = rows * bands;
	sample.stride = 4 * PART;
	sample.patient = 0;
	measure_rows(&sample);
	const size_t none = size_of(&sample, NO_FILTER), each = size_of(&sample, EACH_QUICKLY);
	const enum Ways filtered = 2 * each < none ? EACH_ROW : EACH_QUICKLY;
	if (usual == NO_FILTER && !doubt)
		return 6 * each < 5 * none ? filtered : NO_FILTER;
	/* A filter for some rows can be a bad one, too. */
	if (!doubt && 3 * each < 2 * none)
		return 6 * each < 5 * size_of(&sample, IN_GROUPS) ? filtered : IN_GROUPS;
	/* In a sample, they easily get the right one by chance. If they don't in the picture, it
	 * has up to fifty times as many bytes. */
	const size_t some = doubt ? size_of(&sample, IN_GROUPS) : each, least = some < each ? some : each;
	if (3 * least < 2 * none)
		return each < 2 * some ? filtered : IN_GROUPS;
	return 11 * none < 10 * least ? NO_FILTER : usual;
}

/* Choose the filters for a picture without a palette, and return the bytes if they were
 * measured. For a small picture, there is time to compare. */
static size_t
choose_way(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE)
	writes(NEW_DATA(w))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	const int area = w->from.w * w->from.h;
	const int narrow = w->from.w <= BLOCK || w->from.h == 1;
	int mixed;
	const uint32_t rate = narrow || area <= TINY ? 1024 : rate_filters(w, LOOKS, &mixed);
	w->least = 0;
	w->search = NOTHING;
	if (area <= SMALL && rate < 1208) {
		const size_t each = size_of(w, EACH_ROW);
		/* Probably no filters. But the search will tell. */
		if (rate < 1024) {
			w->way = EACH_ROW;
			w->search = NO_FILTER;
			return w->least = each;
		}
		const size_t none = size_of(w, NO_FILTER);
		w->way = each < none ? EACH_ROW : NO_FILTER;
		/* The search saves some percent, but in vain it takes long. */
		if (area <= ICON)
			w->search = w->way;
		else if (none - none / 16 < each)
			w->search = NO_FILTER;
		return w->least = each < none ? each : none;
	}
	if (area <= SMALL)
		w->way = EACH_ROW;
	else if (rate >= 1100)
		w->way = IN_GROUPS;
	else if (!narrow && w->from.h >= TALL && w->from.w <= WIDE && rate >= 800)
		w->way = try_bands(w);
	else
		w->way = try_sample(w, rate < (w->from.h >= TALL && w->from.w > WIDE ? 900 : 1024) ? NO_FILTER : IN_GROUPS, 0);
	if (area > SMALL && !narrow) {
		/* Rows at other distances shouldn't tell anything else. */
		const uint32_t again = rate_filters(w, FEW_LOOKS, &mixed);
		if (mixed || 2 * again > 3 * rate || 2 * rate > 3 * again)
			w->way = try_sample(w, w->way, 1);
	}
	/* If the estimate was for filters, it's mostly noise. There, the search takes long
	 * and saves little. */
	if (w->way == NO_FILTER && rate < 1024)
		w->search = NO_FILTER;
	return 0;
}

/* Compress the rows in the way that was chosen. */
static int
compress_chosen(Writer *w, uint32_t crc)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w))
	FIRST_PATH(w)
	writes(NEW_DATA(w))
	writes(w->kind == PALETTE: whole(w->indices))
	PATH_GIVES(w)
)
{
	/* In less than six bytes, no match saves anything, and the search would need more than a megabyte. */
	const size_t size = (w->row + 1) * w->from.h;
	if (w->patient && w->search != NOTHING && size >= 6 && size <= SMALL_ROOM) {
		const enum Ways usual = w->way;
		w->way = w->search;
		if (!compress_well(w, crc, w->least))
			return 0;
		if (deflate_written(w->deflater))
			return 1;
		w->way = usual;
	}
	return compress_rows(w, crc, 0);
}

static int
write_data(Writer *w, Chunk c, int choose)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && object(c.start, 8) && !(choose && HAS_PATH(w)))
	FIRST_PATH(w)
	writes(w->from.effort, NEW_DATA(w), bytes(c.start, 8))
	writes(w->kind == PALETTE: whole(w->indices))
	gives(w->from.effort == before(w->from.effort))
	PATH_GIVES(w)
)
{
	/* A small frame often wins without filters, also when both sizes are
	 * equal. Give the second attempt the chance to write it at once. */
	if (choose) {
		const size_t each = size_of(w, EACH_ROW);
		w->way = NO_FILTER;
		if (!compress_rows(w, c.crc, each))
			return 0;
		if (deflate_measured(w->deflater) > each)
			w->way = EACH_ROW;
	}
	const Place start = output_end(w->out);
	const size_t before = w->out->size;
	const int path = HAS_PATH(w);
	int written = (choose && deflate_written(w->deflater)) || compress_chosen(w, c.crc);
	uint32_t crc = deflate_crc(w->deflater);
	/* The path gives up if it would take too long. It also doesn't look at all matches, so the usual search can be better.
	 * Its size is without the six bytes around the data. */
	if (path) {
		const size_t size = w->out->size - before;
		w->from.effort = EFFORT_BALANCED;
		if (!written || size_of(w, w->way) < size - 6) {
			output_cut(w->out, start, before);
			written = compress_rows(w, c.crc, 0);
			crc = deflate_crc(w->deflater);
		}
		w->from.effort = EFFORT_SMALL;
	}
	if (!written)
		return 0;
	c.crc = crc;
	return finish_chunk(&c, w->out);
}

/* ---- The file ---- */

#define PROFILE_OF(p) ((p)->profile_size <= INT32_MAX && growing((p)->profile, (p)->profile_size, (p)->profile_size))

static int
write_profile(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && TARGET(w) && w->from.profile_size >= 1 && w->from.profile_size <= INT32_MAX)
	needs(object(w->from.profile, w->from.profile_size))
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	Chunk c;
	Deflater *const d = w->deflater;
	/* A name, and the kind of compression */
	static const uint8_t start[5] = "ICC\0";
	if (!start_chunk(&c, ICCP, w->out) || !output_write(w->out, start, 5))
		return 0;
	c.crc = crc_of(c.crc, start, 5);
	deflate_start(d, DEFLATE_ROOM, 1, c.crc, w->out);
	deflate_patiently(d, PATIENT);
	const size_t size = w->from.profile_size;
	for (size_t i = 0, n; i < size; i += n)
	LOOP(writes(i, n, *w->out, NEW_ROWS(d)) keeps(i <= size && READY(d) && FITS(d)) lessens(size - i)) {
		n = size - i < DEFLATE_ROOM ? size - i : DEFLATE_ROOM;
		memcpy(deflate_room(d, n), w->from.profile + i, n);
		if (!deflate_push(d, n, PLAIN))
			return 0;
	}
	if (!deflate_end(d))
		return 0;
	c.crc = deflate_crc(d);
	return finish_chunk(&c, w->out);
}

/* The start of the file */
static int
write_header(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && TARGET(w) && PROFILE_OF(&w->from))
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	static const uint8_t signature[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
	uint8_t data[13] = { [8] = w->depth, w->kind };
	put_big32(data, w->from.w);
	put_big32(data + 4, w->from.h);
	return output_write(w->out, signature, 8) && write_chunk(IHDR, data, 13, w->out) &&
		(!w->from.profile_size || write_profile(w));
}

static int
write_palette(const Palette *p, Output *out)
PROMISE(
	needs(object(p, sizeof(Palette)) && p->count >= 0 && p->count <= COLORS && object(out, sizeof(Output)))
	writes(*out, heap)
)
{
	uint8_t colors[3 * COLORS], alpha[COLORS];
	int clear = 0;
	for (int i = 0; i < p->count; i++)
	LOOP(writes(i, clear, whole(colors), whole(alpha)) keeps(i >= 0 && i <= p->count && clear >= 0 && clear <= i) lessens(p->count - i)) {
		const uint32_t color = p->colors[i];
		colors[3 * i] = color >> 16;
		colors[3 * i + 1] = color >> 8;
		colors[3 * i + 2] = color;
		if (color >> 24 != 255)
			alpha[clear++] = color >> 24;
	}
	return write_chunk(PLTE, colors, 3 * p->count, out) && (!clear || write_chunk(TRNS, alpha, clear, out));
}

/* The bytes of the chunks for a palette, see write_palette() */
static size_t
palette_size(const Palette *p)
{
	int clear = 0;
	for (int i = 0; i < p->count; i++)
	LOOP(writes(i, clear) keeps(i >= 0 && i <= p->count && clear >= 0 && clear <= i) lessens(p->count - i))
		clear = p->colors[i] >> 24 != 255 ? i + 1 : clear;
	return EMPTY_CHUNK + 3 * p->count + (clear ? EMPTY_CHUNK + clear : 0);
}

/* Are most rows unlike the one before? Then zeros for a row that repeats would only interrupt
 * the matches of the others. */
static int
rows_differ(const Writer *w)
PROMISE(needs(object(w, sizeof(Writer)) && SOURCE(w)) writes() gives(returned == 0 || returned == 1))
{
	if (w->from.h < 16)
		return 0;
	int same = 0;
	for (int i = 1; i < 16; i++) LOOP(writes(i, same) keeps(i >= 1 && i <= 16 && same >= 0 && same < i) lessens(16 - i))
		same += !!same_row(row_above(w, i * w->from.h / 16), w->stride, w->from.w);
	return same < 8;
}

/* In a small picture, a palette can take more than it saves. */
static void
choose_layout(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && w->stride == 4 * (size_t) w->from.w && object(w->palette, sizeof(Palette)))
	needs(object(w->indices, INDICES) && TARGET(w))
	writes(w->kind, w->depth, w->direct, w->order, w->unit, w->row, whole(w->palette), whole(w->indices), NEW_DATA(w))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
	gives(MEASURED(w) && w->palette->count >= 0 && w->palette->count <= COLORS)
)
{
	const int area = w->from.w * w->from.h;
	choose_kind(w);
	measure_rows(w);
	if (w->kind != PALETTE) {
		choose_way(w);
		return;
	}
	w->way = area > SMALL && !(w->depth == 8 && rows_differ(w)) ? IN_GROUPS : NO_FILTER;
	w->search = NO_FILTER;
	w->least = 0;
	if (area > TINY)
		return;
	const size_t least = size_of(w, NO_FILTER);
	const int depth = w->depth;
	w->kind = w->direct;
	w->depth = 8;
	measure_rows(w);
	if (choose_way(w) < least + palette_size(w->palette))
		return;
	w->kind = PALETTE;
	w->depth = depth;
	w->way = NO_FILTER;
	w->search = NO_FILTER;
	w->least = least;
	measure_rows(w);
}

static int
write_file(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && w->stride == 4 * (size_t) w->from.w && object(w->palette, sizeof(Palette)))
	needs(object(w->indices, INDICES) && TARGET(w) && PROFILE_OF(&w->from) && missing(w->deflater->paths))
	writes(w->kind, w->depth, w->direct, w->order, w->unit, w->row, w->from.effort, whole(w->palette), whole(w->indices), NEW_DATA(w))
	gives(SAME_BUFFERS(w->deflater))
	gives(PATHS_KNOWN(w->deflater))
)
{
	choose_layout(w);
	Chunk c;
	return write_header(w) && (w->kind != PALETTE || write_palette(w->palette, w->out)) &&
		start_chunk(&c, IDAT, w->out) && write_data(w, c, 0) && write_chunk(IEND, (const uint8_t *) "", 0, w->out);
}

int
png_write(const PngPicture *p, Output *out)
{
	Writer w = { .from = *p, .stride = 4 * (size_t) p->w, .out = out, .most = SIZE_MAX, .patient = 1 };
	w.palette = malloc(planned_constant(sizeof(Palette), PLAN_PNG_PALETTE));
	w.indices = malloc(planned_constant(INDICES, PLAN_PNG_INDICES));
	w.deflater = deflate_new();
	(void) picture_size(p->w, p->h);
	const int good = w.palette && w.indices && w.deflater && write_file(&w);
	deflate_free(w.deflater);
	free(w.palette);
	free(w.indices);
	return good;
}

/* ---- Animations ---- */

enum { PLAN = EMPTY_CHUNK + 8, FRAME = 26, CONTROL = EMPTY_CHUNK + FRAME };

struct PngMovie {
	only_proof(uint8_t ready;)
	Writer writer;
	PngPicture canvas;
	uint8_t *plan;                 /* the acTL chunk, whose numbers are known at the end */
	unsigned frames;
	uint32_t number;               /* of the next chunk for a frame */
	uint8_t *last;                 /* the fcTL chunk of the last frame, or NULL */
	uint32_t time;                 /* and how many milliseconds that frame stays */
};
#ifdef CBMC
const size_t png_movie_bytes = sizeof(PngMovie);
#endif

/* In promises: what stays the same about an animation */
#define MOVIE(m) (SIDES(&(m)->canvas) && object((m)->canvas.pixels, 4 * PRODUCT((m)->canvas.h, (m)->canvas.w)) && \
	(m)->writer.stride == 4 * (size_t) (m)->canvas.w)

/* and what is true between two calls. say is needs or gives. */
#define MOVIE_STATE(say, m) \
	say(SIDES(&(m)->canvas) && (m)->writer.stride == 4 * (size_t) (m)->canvas.w) \
	say((m)->frames == 0 || ((m)->writer.kind == RGBA && (m)->writer.depth == 8)) say((m)->writer.kind != PALETTE) \
	say((m)->plan == NULL || object((m)->plan, PLAN)) say((m)->last == NULL || object((m)->last, CONTROL)) \
	say((m)->writer.deflater == NULL || object((m)->writer.deflater, sizeof(Deflater))) \
	say((m)->writer.deflater == NULL || BUFFERS((m)->writer.deflater)) \
	say((m)->writer.deflater == NULL || missing((m)->writer.deflater->paths))

#ifdef CBMC
/* The plan belongs to the output. It stays at the same place until finish,
 * which has to forget the pointer even if writing the end fails. */
#define WHEN_PNG(condition) needs(m == NULL || (condition))
#define PNG_MOVIE_START MOVIE_STATE(WHEN_PNG, m)
#define PNG_MOVIE_RELEASE(d) frees(m != NULL && (d) != NULL: (d), (d)->window, (d)->tables, (d)->found, \
	(d)->block.literals, (d)->block.list, (d)->block.bits.packed)
#define PNG_MOVIE_DISCARD PNG_MOVIE_RELEASE(m->writer.deflater)
#define PNG_MOVIE_COMPRESS writes(m->writer.deflater != NULL: ALL_OF(m->writer.deflater))
#define PNG_MOVIE_COMPLETE writes(m->plan != NULL: bytes(m->plan, PLAN)) gives(m->plan == NULL && (before(m->plan) != NULL || !returned))
#define PNG_MOVIE_LONGER writes(m->last != NULL: bytes(m->last, CONTROL))
#include "png-movie.h"
#endif

/* The constructor checks the first state. Each later step needs those same
 * conditions and has to establish them again before returning the movie. */
static inline void
open_state(PngMovie *m)
PROMISE(
	needs(object(m, sizeof(PngMovie)))
	MOVIE_STATE(needs, m)
	writes(m->ready)
	gives(!PNG_CHECKED(m))
)
{
	(void) m;
	only_proof(m->ready = 0;)
}

static inline void
check_state(PngMovie *m)
PROMISE(
	needs(object(m, sizeof(PngMovie)))
	MOVIE_STATE(needs, m)
	writes(m->ready)
	gives(PNG_CHECKED(m))
)
{
	(void) m;
	only_proof(m->ready = 1;)
}

PngMovie *
png_movie_new(const PngPicture *canvas)
{
	PngMovie *const m = calloc(1, planned_constant(sizeof(PngMovie), PLAN_VP8L));
	if (!m)
		return NULL;
	m->canvas = m->writer.from = *canvas;
	m->writer.stride = 4 * (size_t) canvas->w;
	m->writer.most = MOST_MOVIE - EMPTY_CHUNK;
	m->writer.patient = canvas->effort == EFFORT_SMALL;
	check_state(m);
	return m;
}

void
png_movie_trim(PngMovie *m)
{
	open_state(m);
	deflate_free(m->writer.deflater);
	m->writer.deflater = NULL;
	check_state(m);
}

void
png_movie_free(PngMovie *m)
{
	if (m)
		png_movie_trim(m);
	free(m);
}

/* All frames share the header, so they have to be of the same kind. */
static int
start_movie(PngMovie *m)
PROMISE(
	needs(object(m, sizeof(PngMovie)) && TARGET(&m->writer) && PROFILE_OF(&m->writer.from))
	writes(m->writer.kind, m->writer.depth, pointer(m->plan), *m->writer.out, heap, ALL_OF(m->writer.deflater))
	gives(SAME_BUFFERS(m->writer.deflater) && SAME_PATHS(m->writer.deflater))
	gives(m->plan == NULL || object(m->plan, PLAN))
	gives((returned != 0) == (m->plan != NULL) && m->writer.kind == RGBA && m->writer.depth == 8)
)
{
	Writer *const w = &m->writer;
	w->kind = RGBA;
	w->depth = 8;
	m->plan = write_header(w) ? output_add(w->out, PLAN) : NULL;
	return m->plan != NULL;
}

/* A fcTL chunk gets this time, in units of a second, and a new sum. */
static void
put_time(uint8_t chunk[CONTROL], unsigned time, unsigned unit)
PROMISE(
	needs(object(chunk, CONTROL) && time <= UINT16_MAX && unit <= UINT16_MAX)
	writes(bytes(chunk, CONTROL))
)
{
	put_big32(chunk + 28, time << 16 | unit);
	put_big32(chunk + 8 + FRAME, crc_of(0, chunk + 4, 4 + FRAME));
}

/* Where a frame is and how long it stays. If it is only `over` the last one, that shows through its
 * transparent pixels. */
static int
write_control(PngMovie *m, unsigned duration, Rect r, int over)
PROMISE(
	needs(object(m, sizeof(PngMovie)) && object(m->writer.out, sizeof(Output)))
	writes(m->number, pointer(m->last), m->time, *m->writer.out, heap)
	gives(m->last == NULL || object(m->last, CONTROL))
)
{
	/* The time is a fraction of a second, of two numbers with 16 bits. */
	unsigned unit = 1000;
	while ((uint64_t) duration * unit > 65535 * 1000)
	LOOP(writes(unit) keeps(unit <= 1000) lessens(unit))
		unit /= 10;
	const unsigned time = ((uint64_t) duration * unit + 500) / 1000;
	/* The frame stays for the next one. Usually it replaces all pixels of its rectangle, also with
	 * transparent ones. */
	uint8_t *const p = m->last = output_add(m->writer.out, CONTROL);
	if (!p)
		return 0;
	m->time = duration;
	put_big32(p, FRAME);
	put_big32(p + 4, FCTL);
	put_big32(p + 8, m->number++);
	put_big32(p + 12, r.w);
	put_big32(p + 16, r.h);
	put_big32(p + 20, r.x);
	put_big32(p + 24, r.y);
	p[32] = 0;
	p[33] = over;
	put_time(p, time, unit);
	only_proof(output_notes(m->writer.out, p, CONTROL);)
	return 1;
}

/* Begin with a frame, and with the chunk for its pixels. From now on, these are the picture of the writer. */
static int
start_frame(PngMovie *m, unsigned duration, Rect r, int over, Chunk *c)
{
	Writer *const w = &m->writer;
	/* The last row ends before the canvas does. */
	const uint32_t rows = m->canvas.h, first = line_start(r.y, rows, w->stride);
	inside(r.y, r.h - 1, rows, w->stride);
	inside(rows - 1, 1, rows, w->stride);
	(void) picture_size(m->canvas.w, rows);
	w->from.pixels = m->canvas.pixels + first + 4 * r.x;
	w->from.w = r.w;
	w->from.h = r.h;
	measure_rows(w);
	if (!write_control(m, duration, r, over) || !start_chunk(c, m->frames ? FDAT : IDAT, w->out))
		return 0;
	if (m->frames++) {
		uint8_t number[4];
		put_big32(number, m->number++);
		if (!output_write(w->out, number, 4))
			return 0;
		c->crc = crc_of(c->crc, number, 4);
	}
	return 1;
}

/* A frame gets the same time as a still picture. But that way is a guess, so the usual one can be better: then take that. */
static int
write_patiently(Writer *w, Chunk c)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->kind != PALETTE)
	needs(TARGET(w) && object(c.start, 8))
	writes(w->patient, w->from.effort, NEW_DATA(w), bytes(c.start, 8))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	const Place start = output_end(w->out);
	const size_t before = w->out->size;
	const int small = w->from.w * w->from.h <= SMALL;
	choose_way(w);
	const int usual = !small && w->way == IN_GROUPS && w->search == NOTHING;
	int written = write_data(w, c, 0) && w->out->size <= w->most;
	if (usual)
		return written;
	/* These sizes are without the start and the checksum of a stream, and that of the chunk. */
	const size_t size = w->out->size - before;
	w->patient = 0;
	size_t least = size_of(w, small ? EACH_ROW : IN_GROUPS);
	if (small) {
		const size_t none = size_of(w, NO_FILTER);
		least = none < least ? none : least;
	}
	if (!written || least < size - 10) {
		output_cut(w->out, start, before);
		w->way = IN_GROUPS;
		written = write_data(w, c, small);
	}
	w->patient = 1;
	return written;
}

static int
add_frame(PngMovie *m, unsigned duration, Rect r)
PROMISE(
	needs(object(m, sizeof(PngMovie)) && MOVIE(m) && (m->frames == 0 || (m->writer.kind == RGBA && m->writer.depth == 8)) && m->writer.kind != PALETTE)
	needs(TARGET(&m->writer) && (m->plan == NULL || object(m->plan, PLAN)) && (m->last == NULL || object(m->last, CONTROL)))
	needs(PROFILE_OF(&m->writer.from) && m->writer.from.w == m->canvas.w)
	needs(IN_CANVAS(r, m->canvas.w, m->canvas.h))
	writes(m->writer.kind, m->writer.depth, m->writer.order, m->writer.unit, m->writer.row, m->writer.from, m->writer.patient, m->number, m->frames, pointer(m->plan), pointer(m->last), m->time, NEW_DATA(&m->writer))
	gives(SAME_BUFFERS(m->writer.deflater) && SAME_PATHS(m->writer.deflater) && (m->frames == 0 || (m->writer.kind == RGBA && m->writer.depth == 8)) && m->writer.kind != PALETTE)
	gives(before(m->frames) ? points(m->plan, before(m->plan)) : m->plan == NULL || object(m->plan, PLAN))
	gives(m->last == NULL || (m->last == before(m->last) ? points(m->last, before(m->last)) : object(m->last, CONTROL)))
)
{
	Writer *const w = &m->writer;
	/* The first frame is the whole canvas. One that changes nothing still needs a pixel. */
	if (!m->frames)
		r = (Rect) { 0, 0, m->canvas.w, m->canvas.h };
	else if (rect_empty(r))
		r = (Rect) { 0, 0, 1, 1 };
	Chunk c;
	if ((!m->frames && !start_movie(m)) || !start_frame(m, duration, r, 0, &c))
		return 0;
	w->way = IN_GROUPS;
	if (r.w == 1 && r.h == 1) {
		/* All filters tie on the first pixel. This also covers a frame
		 * which only extends the duration of the one before. */
		const uint8_t *const p = w->from.pixels;
		const uint8_t row[5] = { NONE, p[2], p[1], p[0], p[3] };
		uint8_t data[13];
		deflate_pixel(data, row);
		c.crc = crc_of(c.crc, data, sizeof(data));
		return output_write(w->out, data, sizeof(data)) && finish_chunk(&c, w->out) && w->out->size <= w->most;
	}
	return (w->patient ? write_patiently(w, c) : write_data(w, c, r.w * r.h <= SMALL)) && w->out->size <= w->most;
}

/* ---- Only what changed ---- */

/* A frame can also lie over the last one: with the new pixels where a mark is, and transparent ones where
 * nothing changed. That is much smaller if something moves in front of a picture. But where the picture is
 * a simple pattern, the gaps can take more than the pattern. So this is a second way, for which there is
 * no guess: if it isn't certain that it is smaller, it is as if it had never been there. */

typedef struct {
	const uint16_t *marks;         /* from the first row of the frame on */
	int words;                     /* in a row */
	int left;                      /* the first column of the frame */
} Changes;
#define CHANGES(c, w) ((c)->left >= 0 && (c)->left <= WIDEST - (w)->from.w && \
	(c)->words >= MARK_WORDS((c)->left + (w)->from.w) && (c)->words <= MARK_WORDS(WIDEST) && PRODUCT((w)->from.h, (c)->words) <= 1 << 23 && \
	object((c)->marks, 2 * PRODUCT((w)->from.h, (c)->words) + 2))

/* What such a row has to be: the proofs follow the pixel in any column. */
anything(any_column);
#ifdef CBMC
/* The four bytes in the file are the pixel, and it is opaque. Or they are zeros. */
#define SHOWS(to, from, i) ((to)[4 * (i)] == (from)[4 * (i) + 2] && (to)[4 * (i) + 1] == (from)[4 * (i) + 1] && (to)[4 * (i) + 2] == (from)[4 * (i)] && \
	(to)[4 * (i) + 3] == 255 && (from)[4 * (i) + 3] == 255)
#define EMPTY(to, i) ((to)[4 * (i)] == 0 && (to)[4 * (i) + 1] == 0 && (to)[4 * (i) + 2] == 0 && (to)[4 * (i) + 3] == 0)
#define ONLY_CHANGES(to, from, i, mark) ((mark) ? SHOWS(to, from, i) : EMPTY(to, i))
#endif

/* Store 16 pixels, but zeros for those without a mark. Returns 0 if one with a mark isn't opaque, so it can't
 * hide the old one. Proof: values */
INLINE int
store_changed(uint8_t *to, const uint8_t *from, unsigned marks)
PROMISE(
	needs(object(to, 64) && object(from, 64))
	writes(bytes(to, 64))
	gives(!returned || shown < 0 || shown >= 16 || ONLY_CHANGES(to, from, shown, marks >> shown & 1))
)
{
	const vec bits[4] = { wasm_i32x4_const(1, 2, 4, 8), wasm_i32x4_const(16, 32, 64, 128), wasm_i32x4_const(256, 512, 1024, 2048), wasm_i32x4_const(4096, 8192, 16384, 32768) };
	const vec here = wasm_i32x4_splat(marks);
	vec common = SPLAT32(-1);
#define STORE_FOUR(i) do { \
	const vec none = wasm_i32x4_eq(wasm_v128_and(here, bits[i]), SPLAT32(0)), p = wasm_v128_load(from + 16 * (i)); \
	common = wasm_v128_and(common, wasm_v128_or(p, none)); \
	wasm_v128_store(to + 16 * (i), wasm_v128_andnot(wasm_i8x16_shuffle(p, p, 2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15), none)); \
} while (0)
	STORE_FOUR(0);
	STORE_FOUR(1);
	STORE_FOUR(2);
	STORE_FOUR(3);
#undef STORE_FOUR
	return wasm_i32x4_all_true(wasm_u32x4_gt(common, SPLAT32(0xfeffffff)));
}

/* A row with only the changed pixels, behind its filter. Returns 0 if one of them isn't opaque. Proof: z3; separate */
STEP int
fill_changes(const Writer *w, const Changes *c, int y, uint8_t *to)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->unit == 4 && y >= 0 && y < w->from.h)
	needs(object(c, sizeof(Changes)) && CHANGES(c, w) && object(to, w->row + 1))
	writes(bytes(to, w->row + 1), shown)
	gives(!returned || to[0] == NONE)
	gives(!returned || any_column < 0 || any_column >= w->from.w || ONLY_CHANGES(to + 1, w->from.pixels + PRODUCT(y, (uint32_t) w->stride), any_column,
		(c->marks + PRODUCT(y, c->words))[(c->left + any_column) >> 4] >> ((c->left + any_column) & 15) & 1))
)
{
	const int width = w->from.w;
	const uint8_t *const from = w->from.pixels + row_offset(y, w->from.h, w->stride);
	const uint16_t *const marks = c->marks + line_start(y, w->from.h, c->words);
	*to++ = NONE;
	int x = 0;
	for (; x + 16 <= width; x += 16)
	LOOP(
		writes(x, whole(to) only_proof(, shown))
		keeps(x >= 0 && x <= width && x % 16 == 0 && to[-1] == NONE)
		keeps(any_column < 0 || any_column >= x || ONLY_CHANGES(to, from, any_column, marks[(c->left + any_column) >> 4] >> ((c->left + any_column) & 15) & 1))
		lessens(width - x)
	) {
		const unsigned some = marks_from(marks, c->left + x);
		only_proof(shown = any_column < 0 || any_column >= width ? -1 : any_column - x;)
		if (!some)
			memset(to + 4 * x, 0, 64);
		else if (!store_changed(to + 4 * x, from + 4 * x, some))
			return 0;
	}
	if (x == width)
		return 1;
	uint8_t last[64] = { 0 }, result[64];
	memcpy(last, from + 4 * x, 4 * (width - x));
	only_proof(shown = any_column < 0 || any_column >= width ? -1 : any_column - x;)
	const int good = store_changed(result, last, marks_from(marks, c->left + x) & ((1 << (width - x)) - 1));
	memcpy(to + 4 * x, result, 4 * (width - x));
	return good;
}

/* The same for some rows */
static int
fill_group(const Writer *w, const Changes *c, int y, int n, uint8_t *to)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->unit == 4)
	needs(n >= 1 && n <= GROUP && y >= 0 && y < w->from.h && n <= w->from.h - y)
	needs(object(c, sizeof(Changes)) && CHANGES(c, w) && object(to, n * (w->row + 1)))
	writes(whole(to), shown)
)
{
	for (int i = 0; i < n; i++)
	LOOP(writes(i, whole(to) only_proof(, shown)) keeps(i >= 0 && i <= n) lessens(n - i))
		if (!fill_changes(w, c, y + i, to + i * (w->row + 1)))
			return 0;
	return 1;
}

/* Write them, and compress them. Returns 0 if the file gets too large, or if fill_changes() does. */
static int
push_changes(const Writer *w, const Changes *c, int y, int n)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->unit == 4 && TARGET(w))
	needs(n >= 1 && n <= GROUP && y >= 0 && y < w->from.h && n <= w->from.h - y && (n == 1 || n * (w->row + 1) <= FAST))
	needs(object(c, sizeof(Changes)) && CHANGES(c, w))
	needs(READY(w->deflater) && FITS(w->deflater) && points(w->deflater->block.bits.to, w->out) && w->deflater->row == w->row + 1)
	writes(*w->out, NEW_ROWS(w->deflater), shown)
	gives(!returned || (READY(w->deflater) && FITS(w->deflater)))
)
{
	const size_t size = n * (w->row + 1);
	return fill_group(w, c, y, n, deflate_room(w->deflater, size)) && deflate_push(w->deflater, size, PLAIN) && w->out->size <= w->most;
}

/* Compress a frame that has only the changed pixels. Proof: z3 */
static int
compress_changes(const Writer *w, const Changes *c, uint32_t crc)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->unit == 4 && TARGET(w))
	needs(object(c, sizeof(Changes)) && CHANGES(c, w))
	writes(*w->out, heap, ALL_OF(w->deflater), shown)
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	Deflater *const d = w->deflater;
	const size_t line = w->row + 1;
	const int height = w->from.h, fast = FAST / line, group = fast < 1 ? 1 : fast < GROUP ? fast : GROUP;
	deflate_start(d, line, w->unit, crc, w->out);
	for (int y = 0, n; y < height; y += n)
	LOOP(
		writes(y, n, *w->out, NEW_ROWS(d) only_proof(, shown))
		keeps(y >= 0 && y <= height && READY(d) && FITS(d))
		lessens(height - y)
	) {
		n = group < height - y ? group : height - y;
		if (!push_changes(w, c, y, n))
			return 0;
	}
	return deflate_end(d);
}

/* Is it certain that all pixels of the rectangle take more bytes than this? */
static int
takes_more(Writer *w, size_t bytes)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && w->kind != PALETTE && TARGET(w))
	writes(w->enough, w->patient, NEW_DATA(w))
	gives(SAME_BUFFERS(w->deflater) && SAME_PATHS(w->deflater))
)
{
	const int small = w->from.w * w->from.h <= SMALL;
	const int patient = w->patient;
	/* These sizes are without the start and the checksum of a stream. And patience can't stop at a limit. */
	w->patient = 0;
	w->enough = bytes - 6;
	const int more = size_of(w, small ? EACH_ROW : IN_GROUPS) == SIZE_MAX && (!small || size_of(w, NO_FILTER) == SIZE_MAX);
	w->enough = 0;
	w->patient = patient;
	return more;
}

enum { LEAST_AREA = 64, LOOKED = 12, EDGE = 8 };

/* The second way takes time. So it has to look good in some rows. Where nothing has changed, two
 * neighbors of different colors are an edge that is gone. But both ends of the changed pixels are new
 * ones, and in the middle of a color that costs even more. An edge is worth as much as so many
 * changed pixels. */
static int
worth_trying(const PngPicture *canvas, Rect r, const uint16_t *marks)
PROMISE(
	needs(PNG_PICTURE(canvas) && object(canvas->pixels, 4 * PRODUCT(canvas->h, canvas->w)) && IN_CANVAS(r, canvas->w, canvas->h))
	needs(PNG_MARKS(marks, canvas->w, canvas->h))
	writes()
)
{
	const int words = MARK_WORDS(canvas->w), step = (r.h + LOOKED - 1) / LOOKED, end = r.x + r.w;
	if (r.w * r.h < LEAST_AREA)
		return 0;
	int score = 0;
	(void) picture_size(canvas->w, canvas->h);
	exchanged(canvas->w, canvas->h);
/* A pixel counts this much at most. */
#define MOST_SCORE (2 * EDGE + 1)
	for (int y = r.y + step / 2; y < r.y + r.h; y += step)
	LOOP(
		writes(y, score)
		keeps(y >= r.y && y < r.y + r.h + step && score <= MOST_SCORE * WIDEST * (y - r.y) && score >= -MOST_SCORE * WIDEST * (y - r.y))
		lessens(r.y + r.h - y + step)
	) {
		const uint8_t *const row = canvas->pixels + 4 * (size_t) line_start(y, canvas->h, canvas->w);
		const uint16_t *const line = marks + line_start(y, canvas->h, words);
		uint32_t last = pixel_at(row, r.x);
		int before = line[r.x >> 4] >> (r.x & 15) & 1;
		for (int x = r.x + 1; x < end; x++)
		LOOP(
			writes(x, last, before, score)
			keeps(x > r.x && x <= end && (before == 0 || before == 1))
			keeps(score <= entered(score) + MOST_SCORE * (x - r.x) && score >= entered(score) - MOST_SCORE * (x - r.x))
			lessens(end - x)
		) {
			const uint32_t here = pixel_at(row, x);
			const int changed = line[x >> 4] >> (x & 15) & 1;
			if (changed != before)
				score -= EDGE * (1 + (here == last));
			else if (!changed)
				score += EDGE * (here != last);
			score -= changed;
			last = here;
			before = changed;
		}
	}
#undef MOST_SCORE
	return score > 0;
}

/* Returns 0 if the other way is better. Then only the picture of the writer isn't as before. */
static int
add_changes(PngMovie *m, unsigned duration, Rect r, const uint16_t *marks)
PROMISE(
	needs(object(m, sizeof(PngMovie)) && MOVIE(m) && m->frames > 0 && KIND(&m->writer) && m->writer.kind == RGBA && TARGET(&m->writer))
	needs(m->writer.from.w == m->canvas.w && IN_CANVAS(r, m->canvas.w, m->canvas.h) && r.w >= 1 && r.h >= 1)
	needs(PNG_MARKS(marks, m->canvas.w, m->canvas.h))
	writes(m->writer.order, m->writer.unit, m->writer.row, pointer(m->writer.from.pixels), m->writer.from.w, m->writer.from.h)
	writes(m->writer.enough, m->writer.patient, m->number, m->frames, pointer(m->last), m->time, NEW_DATA(&m->writer), shown)
	gives(m->last == NULL || (m->last == before(m->last) ? points(m->last, before(m->last)) : object(m->last, CONTROL)))
	gives(SAME_BUFFERS(m->writer.deflater) && SAME_PATHS(m->writer.deflater))
	gives(returned || (m->number == before(m->number) && m->frames == before(m->frames)))
)
{
	Writer *const w = &m->writer;
	const Place end = output_end(w->out);
	const size_t size = w->out->size;
	const uint32_t number = m->number;
	const unsigned frames = m->frames;
	const int words = MARK_WORDS(m->canvas.w);
	inside(r.y, r.h, m->canvas.h, words);
	const Changes changes = { marks + line_start(r.y, m->canvas.h, words), words, r.x };
	Chunk c;
	if (start_frame(m, duration, r, 1, &c)) {
		const size_t start = w->out->size;
		if (compress_changes(w, &changes, c.crc)) {
			const size_t bytes = w->out->size - start;
			c.crc = deflate_crc(w->deflater);
			if (finish_chunk(&c, w->out) && w->out->size <= w->most && takes_more(w, bytes))
				return 1;
		}
	}
	output_cut(w->out, end, size);
	m->number = number;
	m->frames = frames;
	return 0;
}

int
png_movie_add(PngMovie *m, const PngPicture *canvas, unsigned duration, Rect r, const uint16_t *marks, Output *out)
{
	open_state(m);
	Writer *const w = &m->writer;
	if (!w->deflater)
		w->deflater = deflate_new();
	int good = w->deflater && canvas->w == m->canvas.w && canvas->h == m->canvas.h;
	if (good) {
		m->canvas = w->from = *canvas;
		w->out = out;
		good = m->frames && marks && !rect_empty(r) && worth_trying(canvas, r, marks) && add_changes(m, duration, r, marks);
		if (!good) {
			w->from = *canvas;
			good = add_frame(m, duration, r);
		}
	}
	check_state(m);
	return good;
}

int
png_movie_longer(PngMovie *m, unsigned duration)
{
	open_state(m);
	/* So far, the time is exact: a number with 16 bits, in units of 1 ms. */
	const uint32_t all = m->last ? longer_time(m->time, duration, UINT16_MAX) : 0;
	if (all) {
		put_time(m->last, all, 1000);
		m->time = all;
	}
	check_state(m);
	return all > 0;
}

int
png_movie_finish(PngMovie *m, unsigned loops, Output *out)
{
	open_state(m);
	uint8_t *const p = m->plan;
	if (p) {
		put_big32(p, 8);
		put_big32(p + 4, ACTL);
		put_big32(p + 8, m->frames);
		/* There are 31 bits for this number. */
		put_big32(p + 12, loops < INT32_MAX ? loops : INT32_MAX);
		put_big32(p + 16, crc_of(0, p + 4, 12));
	}
	const int good = p && write_chunk(IEND, (const uint8_t *) "", 0, out);
	/* From now on, the output belongs to the caller alone. */
	m->plan = NULL;
	m->last = NULL;
	check_state(m);
	return good;
}

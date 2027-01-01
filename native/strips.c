#define KNOWS_STRIPS
#include "strips.h"
#include <stdlib.h>
#include <string.h>
#include "finish.h"
#include "geometry.h"
#include "simd.h"

/* ---- Pixels with 16 bits ---- */

/* Rows of 16 bits have the channels of two pixels next to each other, for the products with
 * two weights: both blues, both greens, and so on. */
#define FIRST_TWO KEPT8(0, -1, 4, -1, 1, -1, 5, -1, 2, -1, 6, -1, 3, -1, 7, -1)
#define LAST_TWO KEPT8(8, -1, 12, -1, 9, -1, 13, -1, 10, -1, 14, -1, 11, -1, 15, -1)
#define FIRST_ALPHA KEPT8(3, -1, 7, -1, 3, -1, 7, -1, 3, -1, 7, -1, 3, -1, 7, -1)
#define LAST_ALPHA KEPT8(11, -1, 15, -1, 11, -1, 15, -1, 11, -1, 15, -1, 11, -1, 15, -1)

/* 16-bit pixels: colors, or colors times alpha minus 32768 */
STEP void
widen(const uint8_t *row, int16_t *out, int w, int alpha)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && object(row, 4 * w) && object(out, 8 * PADDED(w)))
	writes(whole(out))
)
{
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768);
	const vec first = FIRST_TWO, last = LAST_TWO, first_alpha = FIRST_ALPHA, last_alpha = LAST_ALPHA;
	WALKS(row);
	WALKS(out);
	for (; w > 0; w -= 4, out += 16)
	LOOP(
		writes(w, row, out, whole(out))
		keeps(w > -4 && w <= entered(w) && (entered(w) - w) % 4 == 0 &&
			(w <= 0 || (WALKED(row, 4 * (entered(w) - w)) && WALKED(out, 8 * (entered(w) - w)))))
		lessens(w + 3)
	)
	{
		AGAIN(row);
		AGAIN(out);
		vec v;
		if (w >= 4) {
			v = wasm_v128_load(row);
			row += 16;
		}
		else {
			uint32_t rest[4] = { 0 };
			memcpy(rest, row, 4 * w);
			v = wasm_v128_load(rest);
		}
		const vec full = wasm_v128_or(v, opaque);
		vec low = pick(full, first), high = pick(full, last);
		if (alpha) {
			low = wasm_v128_xor(wasm_i16x8_mul(low, pick(v, first_alpha)), flip);
			high = wasm_v128_xor(wasm_i16x8_mul(high, pick(v, last_alpha)), flip);
		}
		wasm_v128_store(out, low);
		wasm_v128_store(out + 8, high);
	}
}

/* ---- Blocks ---- */

typedef struct {
	vec first, last, first_alpha, last_alpha, opaque, flip, ones;
	vec pairs, rest;           /* the colors of four pixels in pairs, and of the last ones in a block */
	vec bias, less;            /* for rounding, see below */
	int bits;                  /* products lose so many */
} Adding;

/* The colors of n pixels in a row, where 4 * i and 4 * i + 2 are in the first number of a
 * pair, and the ones behind them in the second one */
INLINE vec
add_colors(const uint8_t *p, int n, const Adding *k)
{
	vec sum = wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p + 4 * (n - 1 & ~3)), k->rest));
	if (n > 4)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p), k->pairs)));
	if (n > 8)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p + 16), k->pairs)));
	return sum;
}

/* Two pixels: colors times alpha minus 32768 */
INLINE vec
add_products(vec v, vec colors, vec alphas, int both, const Adding *k)
{
	const vec products = wasm_v128_xor(wasm_i16x8_mul(pick(wasm_v128_or(v, k->opaque), colors), pick(v, alphas)), k->flip);
	return wasm_i32x4_dot_i16x8(products, both ? k->ones : wasm_u32x4_shr(k->ones, 16));
}

/* Four pixels of a block, or the last ones in it */
INLINE vec
add_four_products(const uint8_t *p, int n, const Adding *k)
{
	const vec v = wasm_v128_load(p), sum = add_products(v, k->first, k->first_alpha, n > 1, k);
	return n > 2 ? wasm_i32x4_add(sum, add_products(v, k->last, k->last_alpha, n > 3, k)) : sum;
}

INLINE vec
add_block_products(const uint8_t *p, int n, const Adding *k)
{
	vec sum = add_four_products(p, n, k);
	if (n > 4)
		sum = wasm_i32x4_add(sum, add_four_products(p + 16, n - 4, k));
	if (n > 8)
		sum = wasm_i32x4_add(sum, add_four_products(p + 32, n - 8, k));
	return sum;
}

INLINE vec
rounded_products(vec sum, const Adding *k)
{
	return wasm_i32x4_shr(wasm_i32x4_add(sum, k->bias), k->bits);
}

/* The sums of two blocks next to each other in each pair */
INLINE vec
join_blocks(vec a, vec b)
{
	return wasm_v128_or(a, wasm_i32x4_shl(b, 16));
}

/* Are 2 * n pixels opaque? Some of them can be looked at twice. */
INLINE int
all_opaque(const uint8_t *p, int n, const Adding *k)
{
	vec all = wasm_v128_load(p + 8 * n - 16);
	for (int i = 0; i < n / 2; i++)
	COUNTS(i, n / 2, all)
		all = wasm_v128_and(all, wasm_v128_load(p + 16 * i));
	return wasm_i32x4_all_true(wasm_u32x4_ge(all, k->opaque));
}

/* The pixels behind a pair of blocks that a load for the last ones can have */
#define BEHIND(n) ((n) == 2 ? 0 : -(n) & 3)

/* Add n pixels of a row to each block, or colors of two rows which are `step` bytes apart.
 * Sums with alpha get the products of a row without the last bits, rounded once. Those of colors can be `new`: then nothing
 * is in their places yet. */
INLINE void
add_blocks(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int alpha, int bits, int new)
{
	const vec old = wasm_i16x8_splat(new ? 0 : -1);
	const Adding k = { FIRST_TWO, LAST_TWO, FIRST_ALPHA, LAST_ALPHA, SPLAT32(0xff000000), SPLAT16(-32768), SPLAT16(1),
		KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15),
		(n & 3) == 1 ? KEPT8(0, -1, -1, -1, 1, -1, -1, -1, 2, -1, -1, -1, 3, -1, -1, -1)
			: (n & 3) == 2 ? KEPT8(0, 4, -1, -1, 1, 5, -1, -1, 2, 6, -1, -1, 3, 7, -1, -1)
			: (n & 3) == 3 ? KEPT8(0, 4, 8, -1, 1, 5, 9, -1, 2, 6, 10, -1, 3, 7, 11, -1)
			: KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15),
		wasm_i32x4_splat(32768 * n + (1 << bits >> 1)), wasm_i16x8_splat((1 << bits >> 1) - 1), bits };
	WALKS(row);
	WALKS(sums);
	for (int i = 0; i < pairs; i++, row += 8 * n, sums += 8)
	LOOP(
		writes(i, row, sums, whole(sums))
		keeps(i >= 0 && i <= pairs && WALKED(row, 8 * n * i) && WALKED(sums, 16 * i))
		lessens(pairs - i)
	)
	{
		AGAIN(row);
		AGAIN(sums);
		vec sum;
		if (alpha && !all_opaque(row, n, &k)) {
			vec a, b;
			if (n == 2) {
				const vec v = wasm_v128_load(row);
				a = add_products(v, k.first, k.first_alpha, 1, &k);
				b = add_products(v, k.last, k.last_alpha, 1, &k);
			}
			else {
				a = add_block_products(row, n, &k);
				b = add_block_products(row + 4 * n, n, &k);
			}
			sum = join_blocks(rounded_products(a, &k), rounded_products(b, &k));
		}
		else {
			if (n == 2) {
				sum = wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(row), k.pairs));
				if (step)
					sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(row + step), k.pairs)));
			}
			else {
				vec a = add_colors(row, n, &k), b = add_colors(row + 4 * n, n, &k);
				if (step) {
					a = wasm_i16x8_add(a, add_colors(row + step, n, &k));
					b = wasm_i16x8_add(b, add_colors(row + step + 4 * n, n, &k));
				}
				sum = join_blocks(wasm_i32x4_dot_i16x8(a, k.ones), wasm_i32x4_dot_i16x8(b, k.ones));
			}
			if (!alpha)
				sum = wasm_i16x8_shl(sum, 7 - bits);
			else /* Colors times 255 = 256 - 1, rounded like the products */
				sum = wasm_i16x8_sub(wasm_i16x8_shl(sum, 8 - bits), wasm_u16x8_shr(wasm_i16x8_add(sum, k.less), bits));
		}
		wasm_v128_store(sums, wasm_i16x8_add(alpha ? wasm_v128_load(sums) : wasm_v128_and(wasm_v128_load(sums), old), sum));
	}
}

/* So many pairs of blocks */
#define MOST_BLOCK_PAIRS (MOST_SOURCE / 4)
#define ADDS_BLOCKS(name, side, alpha) \
	STEP void \
	name(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int bits, int new) \
	PROMISE( \
		needs(n >= 2 && n <= MOST_BLOCK && (side) == n && pairs >= 0 && pairs <= MOST_BLOCK_PAIRS && step <= MOST_ROW_STRIDE) \
		needs(object(row, step + 8 * n * pairs + 4 * BEHIND(n)) && object(sums, 16 * pairs) && bits >= 2 && bits <= 7) \
		writes(whole(sums)) \
	) \
	{ \
		(void) n; \
		if (step && !(alpha)) \
			add_blocks(row, step, sums, side, pairs, alpha, bits, new); \
		else \
			add_blocks(row, 0, sums, side, pairs, alpha, bits, new); \
	}
ADDS_BLOCKS(add_blocks_of_two, 2, 0)
ADDS_BLOCKS(add_blocks_of_three, 3, 0)
ADDS_BLOCKS(add_blocks_of_four, 4, 0)
ADDS_BLOCKS(add_any_blocks, n, 0)
ADDS_BLOCKS(add_clear_blocks_of_two, 2, 1)
ADDS_BLOCKS(add_clear_blocks_of_three, 3, 1)
ADDS_BLOCKS(add_any_clear_blocks, n, 1)

static void
add_pairs_of_blocks(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int alpha, int bits, int new)
PROMISE(
	needs(n >= 2 && n <= MOST_BLOCK && pairs >= 0 && pairs <= MOST_BLOCK_PAIRS && step <= MOST_ROW_STRIDE)
	needs(object(row, step + 8 * n * pairs + 4 * BEHIND(n)) && object(sums, 16 * pairs) && bits >= 2 && bits <= 7)
	writes(whole(sums))
)
{
	if (alpha) {
		if (n == 2)
			add_clear_blocks_of_two(row, step, sums, n, pairs, bits, new);
		else if (n == 3)
			add_clear_blocks_of_three(row, step, sums, n, pairs, bits, new);
		else
			add_any_clear_blocks(row, step, sums, n, pairs, bits, new);
	}
	else if (n == 2)
		add_blocks_of_two(row, step, sums, n, pairs, bits, new);
	else if (n == 3)
		add_blocks_of_three(row, step, sums, n, pairs, bits, new);
	else if (n == 4)
		add_blocks_of_four(row, step, sums, n, pairs, bits, new);
	else
		add_any_blocks(row, step, sums, n, pairs, bits, new);
}

/* Add the first n pixels of a row to a block which lacks some columns: the mean of those that it
 * has counts for all of them. It is rounded like the sums of other blocks. */
static void
add_short_block(const Strips *s, const uint8_t *row, int n, int16_t *sums, int block)
PROMISE(
	needs(STRIPS_BLOCKS(s) && s->block.w >= 2 && n >= 1 && n <= MOST_BLOCK && object(row, 4 * n))
	needs(object(sums, BLOCK_ROW(s)) && block >= 0 && block < s->blocks)
	writes(whole(sums))
)
{
	for (int c = 0; c < 4; c++)
	COUNTS(c, 4, whole(sums))
	{
		int sum = 0;
		WIDE_LOOP
		for (int i = 0; i < n; i++)
		LOOP(writes(i, sum) keeps(i >= 0 && i <= n && sum >= 0 && sum <= 65025 * i) lessens(n - i))
		{
			const uint8_t *const p = row + 4 * i;
			sum += s->alpha ? (c == 3 ? 255 : p[c]) * p[3] : p[c];
		}
		const int parts = s->alpha ? n << s->block.bits : n;
		sums[8 * (block / 2) + 2 * c + block % 2] += (2 * s->block.w * (s->alpha ? sum : sum << (7 - s->block.bits)) + parts) / (2 * parts);
	}
}

/* Add a source row, or two opaque ones, to the blocks from `block` on. These are one or two pairs, some of which
 * can lack columns. */
static void
add_few_blocks(const Strips *s, const uint8_t *row, size_t step, int16_t *sums, int block, int pairs)
PROMISE(
	needs(STRIPS_BLOCKS(s) && s->block.w >= 2 && step <= MOST_ROW_STRIDE && object(row, step + 4 * s->w) && object(sums, BLOCK_ROW(s)))
	needs(pairs >= 1 && pairs <= 2 && block >= 0 && block % 2 == 0 && block / 2 + pairs <= (s->blocks + 1) / 2)
	writes(whole(sums))
)
{
	/* The pixels of whole blocks. The others stay empty, and add nothing. */
	enum { ROOM = 4 * MOST_BLOCK + 4 };
	uint32_t whole[2][ROOM] = { 0 };
	const int w = s->w, n = s->block.w;
	for (int i = 0; i < 2 * pairs; i++)
	COUNTS(i, 2 * pairs, whole(whole), whole(sums))
	{
		if (block + i >= s->blocks)
			break;
		const int start = block_start(w, n, s->blocks, block + i), size = between(0, block_start(w, n, s->blocks, block + i + 1) - start, w - start);
		if (size < n) {
			if (size > 0)
				add_short_block(s, row + 4 * start, size, sums, block + i);
			if (size > 0 && step)
				add_short_block(s, row + step + 4 * start, size, sums, block + i);
			continue;
		}
		memcpy(&whole[0][n * i], row + 4 * start, 4 * n);
		if (step)
			memcpy(&whole[1][n * i], row + step + 4 * start, 4 * n);
	}
	add_pairs_of_blocks((const uint8_t *) whole, step ? sizeof(whole[0]) : 0, sums + 4 * block, n, pairs, s->alpha, s->block.bits, 0);
}

/* These blocks lack some rows, and have only so many. Their means count for all rows. */
static void
fill_blocks(const Strips *s, int16_t *sums, int there)
PROMISE(
	needs(STRIPS_BLOCKS(s) && s->block.w >= 2 && object(sums, BLOCK_ROW(s)) && there >= 1 && there <= s->block.h)
	writes(whole(sums))
)
{
	const int start = s->alpha ? 32768 : 0, n = BLOCK_ROW(s) / 2;
	WIDE_LOOP
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(sums))
		sums[i] = (2 * s->block.h * (sums[i] + start) + there) / (2 * there) - start;
}

/* Add a source row to the blocks below it, or two opaque ones which are `step` bytes apart. If the sums are `new`, their places
 * can have anything. */
static void
add_to_blocks(const Strips *s, const uint8_t *row, size_t step, int16_t *sums, int new)
PROMISE(
	needs(STRIPS_BLOCKS(s) && s->block.w >= 2 && step <= MOST_ROW_STRIDE)
	needs(object(row, step + 4 * s->w) && object(sums, BLOCK_ROW(s)))
	writes(whole(sums))
)
{
	/* The first and the last block can lack columns. The loop for many pairs can read some pixels behind them. */
	const int n = s->block.w, bits = s->block.bits, blocks = s->blocks, out = block_out(s->w, n, blocks), first = out ? 2 : 0;
	int last = blocks - (out > 0) & ~1;
	if (s->w - (n * last - out) < BEHIND(n))
		last -= 2;
	last = between(first, last, blocks);
	if (new && first)
		memset(sums, 0, 16);
	if (new && last < blocks)
		memset(sums + 4 * last, 0, 2 * (BLOCK_ROW(s) / 2 - 4 * last));
	if (first)
		add_few_blocks(s, row, step, sums, 0, 1);
	if (first < last)
		add_pairs_of_blocks(row + 4 * (n * first - out), step, sums + 4 * first, n, (last - first) / 2, s->alpha, bits, new);
	if (last < blocks)
		add_few_blocks(s, row, step, sums, last, between(1, (blocks + 1 - last) / 2, 2));
}

/* ---- Groups ---- */

/* Lines have fewer rows than this. */
enum { NEVER = 32767 };

/* The source samples that a strip needs: pairs of them, from an even one on */
typedef struct {
	int first, pairs;
} Span;
#define SPAN(s, span) ((span).first >= 0 && (span).first <= MOST_SOURCE && (span).first % 2 == 0 && (span).pairs >= (s)->column_pairs && (span).pairs <= MOST_PAIRS && \
	(span).first + 2 * (span).pairs <= EVEN((s)->blocks))

/* All of these limits hold anyway. This is what makes sure of it. */
static Span
span_of(const Strips *s, int i)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_COLUMNS(s) && i >= 0 && i < s->count)
	writes()
	gives(SPAN(s, returned))
)
{
	const int x = STRIP * i, last = between(x, x + STRIP - 1, s->out_w - 1), all = (s->blocks + 1) / 2;
	const Pair *const table = s->columns;
	const uint32_t size = PADDED(s->out_w);
	const int first = between(0, table[line_start(x, size, s->column_pairs)].offset / 2, all - s->column_pairs);
	const int end = table[line_start(last, size, s->column_pairs)].offset / 2;
	return (Span) { 2 * first, between(0, end - first, all - s->column_pairs - first) + s->column_pairs };
}

/* The weights for the columns of a strip */
static const Pair *
strip_table(const Strips *s, int i)
{
	return s->columns + line_start(STRIP * i, PADDED(s->out_w), s->column_pairs);
}

/* The largest of the four places where rows begin */
#define LAST_PLACE(at) LARGER(LARGER((at)[0], (at)[1]), LARGER((at)[2], (at)[3]))
#define LARGER(a, b) ((a) > (b) ? (a) : (b))
#define PLACES(at) (object(at, 4 * sizeof(*(at))) && (at)[0] <= 1 << 30 && (at)[1] <= 1 << 30 && (at)[2] <= 1 << 30 && (at)[3] <= 1 << 30)

/* Four source pixels of four opaque rows. Each eight bytes are for one channel of two pixels: both of the first
 * row, both of the second one, and so on. */
INLINE void
pack_four(vec a, vec b, vec c, vec d, uint8_t *out, vec order)
{
	a = pick(a, order), b = pick(b, order), c = pick(c, order), d = pick(d, order);
	const vec low_ab = zip_low16(a, b), low_cd = zip_low16(c, d), high_ab = zip_high16(a, b), high_cd = zip_high16(c, d);
	const vec blue = zip_low32(low_ab, low_cd), green = zip_high32(low_ab, low_cd), red = zip_low32(high_ab, high_cd);
	wasm_v128_store(out, low_halves(blue, green));
	wasm_v128_store(out + 16, wasm_i64x2_shuffle(red, blue, 0, 3));
	wasm_v128_store(out + 32, high_halves(green, red));
}

/* Do that for pairs of pixels in rows which begin at these offsets, and have w pixels from there on. Returns the bits
 * that all of these have. */
INLINE vec
pack_rows(const uint8_t *rows, const uint32_t *at, int pairs, int w, uint8_t *out, const int look)
{
	const uint8_t *a = rows + at[0], *b = rows + at[1], *c = rows + at[2], *d = rows + at[3];
	const vec order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	vec all = wasm_i32x4_const_splat(-1);
	WALKS(a);
	WALKS(b);
	WALKS(c);
	WALKS(d);
	WALKS(out);
#define WAY (entered(w) - w)
	for (; pairs > 0; pairs -= 2, w -= 4, out += 48)
	LOOP(
		writes(pairs, w, a, b, c, d, out, all, whole(out))
		keeps(pairs >= -1 && pairs <= entered(pairs) && (entered(pairs) - pairs) % 2 == 0 && w == entered(w) - 2 * (entered(pairs) - pairs) && WALKED(out, 12 * WAY))
		keeps(pairs <= 0 || (WALKED(a, 4 * WAY) && WALKED(b, 4 * WAY) && WALKED(c, 4 * WAY) && WALKED(d, 4 * WAY)))
		lessens(pairs + 1)
	)
	{
		AGAIN(a);
		AGAIN(b);
		AGAIN(c);
		AGAIN(d);
		AGAIN(out);
		vec v0, v1, v2, v3;
		if (w >= 4) {
			v0 = wasm_v128_load(a), v1 = wasm_v128_load(b), v2 = wasm_v128_load(c), v3 = wasm_v128_load(d);
			a += 16, b += 16, c += 16, d += 16;
		}
		else { /* Nothing may follow the last pixel. */
			uint8_t rest[4][16];
			memset(rest, 0xff, sizeof(rest));
			memcpy(rest[0], a, 4 * w);
			memcpy(rest[1], b, 4 * w);
			memcpy(rest[2], c, 4 * w);
			memcpy(rest[3], d, 4 * w);
			v0 = wasm_v128_load(rest[0]), v1 = wasm_v128_load(rest[1]), v2 = wasm_v128_load(rest[2]), v3 = wasm_v128_load(rest[3]);
		}
		if (look)
			all = wasm_v128_and(all, wasm_v128_and(wasm_v128_and(v0, v1), wasm_v128_and(v2, v3)));
		pack_four(v0, v1, v2, v3, out, order);
	}
#undef WAY
	return all;
}

#define PACKS(rows, at, pairs, w, out) PROMISE( \
	needs((pairs) >= 1 && (pairs) <= MOST_PAIRS && (w) >= 1 && (w) <= MOST_SOURCE && 2 * (pairs) <= (w) + 1 && PLACES(at)) \
	needs(object(rows, LAST_PLACE(at) + 4 * (w)) && object(out, PACKED_BYTES(pairs))) \
	writes(whole(out)) \
)
#define PACKED_BYTES(pairs) (48 * (((pairs) + 1) / 2))

STEP void
pack_opaque(const uint8_t *rows, const uint32_t *at, int pairs, int w, uint8_t *out)
PACKS(rows, at, pairs, w, out)
{
	(void) pack_rows(rows, at, pairs, w, out, 0);
}

/* The same if all of these pixels are opaque. Returns whether they are. */
STEP int
pack_if_opaque(const uint8_t *rows, const uint32_t *at, int pairs, int w, uint8_t *out)
PACKS(rows, at, pairs, w, out)
{
	return wasm_i32x4_all_true(wasm_u32x4_ge(pack_rows(rows, at, pairs, w, out, 1), SPLAT32(0xff000000)));
}

/* What stands in the results for four lines of a new pixel: one channel after the other */
typedef struct {
	vec blue, green, red;
} Colors;

/* LLVM would load everything first, and that takes many more registers than there are. */
#define SUMS_IN_ORDER(a, b, c) do { \
	IN_ORDER(a); \
	IN_ORDER(b); \
	IN_ORDER(c); \
} while (0)

/* A new pixel from four packed rows */
INLINE Colors
packed_colors(const uint8_t *p, const Pair *weights, int pairs, vec start)
PROMISE(
	needs(pairs >= 1 && pairs <= MOST_PAIRS && object(p, 24 * pairs) && object(weights, sizeof(Pair) * pairs))
	writes()
)
{
	vec blue = start, green = start, red = start;
	int k = 0;
	/* V8 checks each load, so load two pairs at once: blue and green, red and blue, green and red */
	for (; k + 2 <= pairs; k += 2)
	LOOP(writes(k, blue, green, red) keeps(k >= 0 && k <= pairs && k % 2 == 0) lessens(pairs - k))
	{
		const vec both = wasm_v128_load(weights + k), one = wasm_i32x4_shuffle(both, both, 1, 1, 1, 1), two = wasm_i32x4_shuffle(both, both, 3, 3, 3, 3);
		const vec first = wasm_v128_load(p + 24 * k), second = wasm_v128_load(p + 24 * k + 16), third = wasm_v128_load(p + 24 * k + 32);
#define ADD(sum, extend, bytes, weight) sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(extend(bytes), weight))
		ADD(blue, wasm_u16x8_extend_low_u8x16, first, one);
		ADD(green, wasm_u16x8_extend_high_u8x16, first, one);
		ADD(red, wasm_u16x8_extend_low_u8x16, second, one);
		SUMS_IN_ORDER(red, green, blue);
		ADD(blue, wasm_u16x8_extend_high_u8x16, second, two);
		ADD(green, wasm_u16x8_extend_low_u8x16, third, two);
		ADD(red, wasm_u16x8_extend_high_u8x16, third, two);
#undef ADD
		SUMS_IN_ORDER(red, green, blue);
	}
	if (k < pairs) {
		const vec weight = wasm_v128_load32_splat(weights[k].weight);
		red = wasm_i32x4_add(red, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 24 * k + 16), weight));
		green = wasm_i32x4_add(green, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 24 * k + 8), weight));
		blue = wasm_i32x4_add(blue, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 24 * k), weight));
		SUMS_IN_ORDER(red, green, blue);
	}
	return (Colors) { blue, green, red };
}

/* 255 times as much and rounded, like the products of colors and alpha */
INLINE vec
times_opaque(vec sum, vec half)
{
	return wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(sum, 8), sum), half), 16);
}

/* The weights for the columns of a strip */
#define STRIP_TABLE(table, pairs, n) ((n) >= 1 && (n) <= STRIP && (pairs) >= 1 && (pairs) <= MOST_PAIRS && \
	PRODUCT(EVEN(n), pairs) >= (uint32_t) (pairs) && PRODUCT(EVEN(n), pairs) <= 1 << 26 && object(table, sizeof(Pair) * PRODUCT(EVEN(n), pairs)))
/* A group for them */
#define NEW_GROUP(out, alpha) object(out, 2 * GROUP_NUMBERS(alpha))
#define PACKED_COLUMNS(packed, size, table, pairs, n, out, alpha) PROMISE( \
	needs(STRIP_TABLE(table, pairs, n) && (size) >= 24 * (uint32_t) (pairs) && (size) <= 24 * MOST_PAIRS && object(packed, size) && NEW_GROUP(out, alpha)) \
	writes(whole(out)) \
)

/* Reduce the columns of a strip in four packed rows with `size` bytes from its first sample on. The results have 6 more bits
 * than colors, or a quarter of the products with alpha. */
INLINE void
packed_columns(const uint8_t *packed, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out, const int alpha)
PACKED_COLUMNS(packed, size, table, pairs, n, out, alpha)
{
	const vec start = wasm_i32x4_splat(alpha ? 0 : 1 << 7), half = SPLAT32(1 << 15), opaque = wasm_i32x4_splat(255 * 255 >> 2);
	const uint32_t last = size - 24 * pairs;
	(void) product(0, pairs);
	WALKS(table);
	WALKS(out);
	for (int x = 0; x < n; x += 2, table += 2 * pairs)
	LOOP(
		writes(x, table, out, whole(out))
		keeps(x >= 0 && x % 2 == 0 && x <= EVEN(n) && WALKED(table, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(out, (alpha ? 32 : 24) * x))
		lessens(EVEN(n) - x)
	)
	{
		inside(x, 2, EVEN(n), pairs);
		AGAIN(table);
		AGAIN(out);
#define PLACE(p) ({ const uint32_t at_ = 12 * ((uint32_t) (p)->offset - (uint32_t) first); packed + (at_ < last ? at_ : last); })
		Colors a = packed_colors(PLACE(table), table, pairs, start), b = packed_colors(PLACE(table + pairs), table + pairs, pairs, start);
#undef PLACE
		if (alpha) {
#define TIMES(v) v = times_opaque(v, half)
			TIMES(a.blue); TIMES(a.green); TIMES(a.red); TIMES(b.blue); TIMES(b.green); TIMES(b.red);
#undef TIMES
			wasm_v128_store(out, wasm_i16x8_narrow_i32x4(a.blue, a.green));
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.red, opaque));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.blue, b.green));
			wasm_v128_store(out + 24, wasm_i16x8_narrow_i32x4(b.red, opaque));
			out += 32;
		}
		else {
#define JOIN(p, q) wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(p, 8), wasm_i32x4_shr(q, 8))
			wasm_v128_store(out, JOIN(a.blue, a.green));
			wasm_v128_store(out + 8, JOIN(a.red, b.blue));
			wasm_v128_store(out + 16, JOIN(b.green, b.red));
#undef JOIN
			out += 24;
		}
	}
}

/* The usual kernels are short enough to unroll. */
#define BY_PAIRS(pairs, call) switch (SLIM ? 0 : pairs) { \
	case 4: call(4); break; \
	case 5: call(5); break; \
	case 6: call(6); break; \
	case 7: call(7); break; \
	case 8: call(8); break; \
	case 9: call(9); break; \
	case 10: call(10); break; \
	case 11: call(11); break; \
	case 12: call(12); break; \
	case 13: call(13); break; \
	default: call(pairs); \
}

STEP void
packed_strip(const uint8_t *packed, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out)
PACKED_COLUMNS(packed, size, table, pairs, n, out, 0)
{
#define CALL(count) packed_columns(packed, size, table, first, count, n, out, 0)
	BY_PAIRS(pairs, CALL)
#undef CALL
}

/* Opaque rows of a picture with alpha */
STEP void
packed_clear_strip(const uint8_t *packed, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out)
PACKED_COLUMNS(packed, size, table, pairs, n, out, 1)
{
#define CALL(count) packed_columns(packed, size, table, first, count, n, out, 1)
	BY_PAIRS(pairs, CALL)
#undef CALL
}

#define WIDE_LINES(wide, at, size, pairs) (PLACES(at) && (pairs) >= 1 && (pairs) <= MOST_PAIRS && (size) >= 16 * (uint32_t) (pairs) && (size) <= 16 * MOST_PAIRS && \
	object(wide, LAST_PLACE(at) + (size)))
#define WIDE_COLUMNS(wide, at, size, table, pairs, n, out, alpha) \
	needs(WIDE_LINES(wide, at, size, pairs) && STRIP_TABLE(table, pairs, n) && NEW_GROUP(out, alpha)) \
	writes(whole(out))

/* The channels of a new pixel for four lines */
typedef struct {
	vec a, b, c, d;
} Lines;

/* Its first sample is in these places. */
INLINE Lines
wide_sums(const int16_t *wide, uint32_t at0, uint32_t at1, uint32_t at2, uint32_t at3, const Pair *weights, int pairs, vec start)
PROMISE(
	needs(pairs >= 1 && pairs <= MOST_PAIRS && object(weights, sizeof(Pair) * pairs))
	needs(at0 <= 1u << 31 && at1 <= 1u << 31 && at2 <= 1u << 31 && at3 <= 1u << 31 && object(wide, LARGER(LARGER(at0, at1), LARGER(at2, at3)) + 16 * pairs))
	writes()
)
{
	const char *const p0 = (const char *) wide + at0, *const p1 = (const char *) wide + at1;
	const char *const p2 = (const char *) wide + at2, *const p3 = (const char *) wide + at3;
	vec a = start, b = start, c = start, d = start;
	for (int k = 0; k < pairs; k++)
	COUNTS(k, pairs, a, b, c, d)
	{
		const vec weight = wasm_v128_load32_splat(weights[k].weight);
		a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p0 + 16 * k), weight));
		b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p1 + 16 * k), weight));
		c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(p2 + 16 * k), weight));
		d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(p3 + 16 * k), weight));
		SUMS_IN_ORDER(a, b, c);
		IN_ORDER(d);
	}
	return (Lines) { a, b, c, d };
}

/* The same for four lines with 16 bits for each number, and all four channels of two samples next to each other. They begin at
 * these offsets. Here each product is for a single line, and the sums change places: that is less than moving everything before. */
INLINE void
wide_columns(const int16_t *wide, const uint32_t *at, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out,
	const int alpha, vec start, const int shift)
PROMISE(WIDE_COLUMNS(wide, at, size, table, pairs, n, out, alpha))
{
	const uint32_t at0 = at[0], at1 = at[1], at2 = at[2], at3 = at[3];
	const uint32_t last = size - 16 * pairs;
	vec behind = start;
	(void) product(0, pairs);
	WALKS(table);
	WALKS(out);
	for (int x = 0; x < EVEN(n); x++, table += pairs)
	LOOP(
		writes(x, table, out, behind, whole(out))
		keeps(x >= 0 && x <= EVEN(n) && WALKED(table, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(out, alpha ? 32 * x : 24 * x - 8 * (x % 2)))
		lessens(EVEN(n) - x)
	)
	{
		inside(x, 1, EVEN(n), pairs);
		AGAIN(table);
		AGAIN(out);
		const uint32_t from = 8 * ((uint32_t) table->offset - (uint32_t) first), place = from < last ? from : last;
		const Lines v = wide_sums(wide, at0 + place, at1 + place, at2 + place, at3 + place, table, pairs, start);
		const vec ab = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(v.a, shift), wasm_i32x4_shr(v.b, shift));
		const vec cd = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(v.c, shift), wasm_i32x4_shr(v.d, shift));
		const vec even = zip_low16(ab, cd), odd = zip_high16(ab, cd);
		/* Blue and green, then red and alpha */
		const vec low = zip_low16(even, odd), high = zip_high16(even, odd);
		if (alpha) {
			wasm_v128_store(out, low);
			wasm_v128_store(out + 8, high);
			out += 16;
		}
		else if (x & 1) {
			wasm_v128_store(out, low_halves(behind, low));
			wasm_v128_store(out + 8, wasm_i64x2_shuffle(low, high, 1, 2));
			out += 16;
		}
		else {
			wasm_v128_store(out, low);
			behind = high;
			out += 8;
		}
	}
}

/* Lines of opaque blocks */
STEP void
wide_strip(const int16_t *wide, const uint32_t *at, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out)
PROMISE(WIDE_COLUMNS(wide, at, size, table, pairs, n, out, 0))
{
	const vec start = wasm_i32x4_splat(1 << 14);
#define CALL(count) wide_columns(wide, at, size, table, first, count, n, out, 0, start, 15)
	BY_PAIRS(pairs, CALL)
#undef CALL
}

/* Colors times alpha minus 32768, of pixels or of blocks. The weights have the sum `one`. */
STEP void
wide_clear_strip(const int16_t *wide, const uint32_t *at, uint32_t size, const Pair *table, int first, int pairs, int n, int16_t *out, int one)
PROMISE(needs(one >= LANCZOS_ONE && one < 2 * LANCZOS_ONE) WIDE_COLUMNS(wide, at, size, table, pairs, n, out, 1))
{
	const vec start = wasm_i32x4_splat(32768 * one + (1 << 15));
#define CALL(count) wide_columns(wide, at, size, table, first, count, n, out, 1, start, 16)
	BY_PAIRS(pairs, CALL)
#undef CALL
}

/* Are there so many groups from this place on? */
#define THERE(s, place, n) ((n) >= 1 && (n) <= (s)->room && STRIPS_PLACES(s) >= (uint32_t) (n) && (place) <= STRIPS_PLACES(s) - (n))

/* The first group of a strip that the next new row needs, from `head` on. Its groups begin at this place. */
static int
first_group(const Strips *s, uint32_t place, int head, int groups)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_BEGIN(s) && head >= 0 && head < groups && THERE(s, place, groups))
	writes()
	gives(returned >= 0 && returned < groups)
)
{
	const int16_t *const begin = s->begin + 4 * place;
	while (head + 1 < groups && begin[4 * head + 4] <= s->window.start)
	LOOP(writes(head) keeps(head >= 0 && head < groups) lessens(groups - head))
		head++;
	return head;
}

/* Strip i has room for n more groups. */
#define HAS_ROOM(s, i, n) (any_strip != (i) || GROUPS_FIT(s, n))

/* Strip i gets another group. (A caller that looks at any other strip doesn't know how small this number is.) */
#define ONE_MORE(s, i) ((uint32_t) (s)->strip[i].groups == (uint32_t) before((s)->strip[i].groups) + 1)

/* The builds for tests stop if this happens. */
#if __has_feature(address_sanitizer) && !defined(CBMC)
#define NEVER_IF(wrong) do if (wrong) __builtin_trap(); while (0)
#else
#define NEVER_IF(wrong) ((void) 0)
#endif

/* Move the groups of a strip which are still necessary to its start, if that is where there is room for `more` ones.
 * Proof: choose */
static void
make_room(Strips *s, int i, int more)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_GROUPS(s) && i >= 0 && i < s->count && more >= 1 && more <= MOST_LINES / 4)
	needs(choose(any_strip, i) && HAS_ROOM(s, i, 0))
	writes(s->strip[i].head, s->strip[i].groups, whole(s->values), whole(s->begin))
	gives(s->strip[i].groups >= 0 && s->strip[i].groups <= s->room - more)
)
{
	ColumnStrip *const t = s->strip + i;
	const int groups = t->groups;
	if (groups + more <= s->room)
		return;
	const uint32_t place = line_start(i, s->count, s->room), size = GROUP_NUMBERS(s->alpha);
	const int first = first_group(s, place, between(0, t->head, groups - 1), groups), last = groups + more - s->room;
	/* What STRIPS_ROOM says makes sure that the ones from `first` on have room. */
	NEVER_IF(first < last);
	const int head = first < last ? last : first, n = groups - head;
	memmove(s->values + size * place, s->values + size * (place + head), 2 * size * n);
	memmove(s->begin + 4 * place, s->begin + 4 * (place + head), 8 * n);
	t->head = 0;
	t->groups = n;
}

/* Get the place for the next group of a strip. Its lines count from these ones on. */
static uint32_t
next_group(Strips *s, int i, const int16_t *begin)
PROMISE(
	needs(STRIPS_SELF(s) && object(s->strip, sizeof(ColumnStrip) * s->count) && STRIPS_BEGIN(s) && i >= 0 && i < s->count && object(begin, 4 * sizeof(*begin)))
	needs(s->strip[i].groups >= 0 && s->strip[i].groups < s->room)
	writes(s->strip[i].groups, whole(s->begin))
	gives(returned < STRIPS_PLACES(s) && ONE_MORE(s, i))
)
{
	ColumnStrip *const t = s->strip + i;
	const int groups = t->groups;
	const uint32_t place = line_start(i, s->count, s->room) + groups;
	int16_t *const all = s->begin + 4 * place;
	memcpy(all, begin, 4 * sizeof(*begin));
	/* Places that the last group didn't use are never the ones that count. */
	for (int k = 1; groups && k < 4; k++)
		if (all[-k] == NEVER)
			all[-k] = begin[0];
	t->groups = groups + 1;
	return place;
}

/* ---- Rows ---- */

/* Four sums from two vectors, each of which has the first two lines of a number, and then the other two */
INLINE vec
join_lines(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* Four pixels from twelve colors */
INLINE vec
opaque_pixels(vec a, vec b, vec c, vec order, vec opaque)
{
	return wasm_v128_or(pick(narrow_pixels(a, b, c, c), order), opaque);
}
#define COLOR_ORDER KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1)

#define SUMS_GROUPS(values, lanes, groups, line, alpha) PROMISE( \
	needs((groups) >= 1 && (groups) <= MOST_GROUPS && object(values, 2 * GROUP_NUMBERS(alpha) * (groups)) && object(lanes, 16 * (groups)) && object(line, 4 * STRIP)) \
	writes(whole(line)) \
)

/* A strip of a new row: the sum of these groups with their weights */
INLINE void
opaque_strip(const int16_t *values, const int16_t *lanes, const int groups, uint8_t *line)
{
	/* Half of the last bit, once for each number */
	const vec start = wasm_i32x4_const(1 << 19, 0, 1 << 19, 0), order = COLOR_ORDER, opaque = SPLAT32(0xff000000);
	WALKS(values);
	WALKS(line);
	for (int x = 0; x < STRIP; x += 4, values += 48, line += 16)
	LOOP(
		writes(x, values, line, whole(line))
		keeps(x >= 0 && x <= STRIP && x % 4 == 0 && WALKED(values, 24 * x) && WALKED(line, 4 * x))
		lessens(STRIP - x)
	)
	{
		AGAIN(values);
		AGAIN(line);
		vec a = start, b = start, c = start, d = start, e = start, f = start;
		for (int g = 0; g < groups; g++)
		COUNTS(g, groups, a, b, c, d, e, f)
		{
			const vec weights = wasm_v128_load(lanes + 8 * g);
#define ADD(sum, i) sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(wasm_v128_load(values + GROUP_NUMBERS(0) * g + 8 * (i)), weights))
			ADD(f, 5);
			ADD(e, 4);
			ADD(d, 3);
			ADD(c, 2);
			ADD(b, 1);
			ADD(a, 0);
#undef ADD
		}
		/* The lobes of the kernel can leave the range. Narrowing clips. */
		wasm_v128_store(line, opaque_pixels(wasm_i32x4_shr(join_lines(a, b), 20), wasm_i32x4_shr(join_lines(c, d), 20),
			wasm_i32x4_shr(join_lines(e, f), 20), order, opaque));
	}
}

INLINE void
clear_strip(const int16_t *values, const int16_t *lanes, const int groups, uint8_t *line)
{
	const Finish k = FINISH(1.f / (255 * 4096));
	WALKS(values);
	WALKS(line);
	for (int x = 0; x < STRIP; x += 4, values += 64, line += 16)
	LOOP(
		writes(x, values, line, whole(line))
		keeps(x >= 0 && x <= STRIP && x % 4 == 0 && WALKED(values, 32 * x) && WALKED(line, 4 * x))
		lessens(STRIP - x)
	)
	{
		AGAIN(values);
		AGAIN(line);
		vec pixels[4];
		for (int half = 0; half < 2; half++)
		COUNTS(half, 2, whole(pixels))
		{
			vec a = k.zero, b = a, c = a, d = a;
			for (int g = 0; g < groups; g++)
			COUNTS(g, groups, a, b, c, d)
			{
				const vec weights = wasm_v128_load(lanes + 8 * g);
#define ADD(sum, i) sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(wasm_v128_load(values + GROUP_NUMBERS(1) * g + 32 * half + 8 * (i)), weights))
				ADD(d, 3);
				ADD(c, 2);
				ADD(b, 1);
				ADD(a, 0);
#undef ADD
			}
			pixels[2 * half] = join_lines(a, b);
			pixels[2 * half + 1] = join_lines(c, d);
		}
		wasm_v128_store(line, clear_pixels(pixels[0], pixels[1], pixels[2], pixels[3], &k, 1));
	}
}

STEP void
sum_opaque(const int16_t *values, const int16_t *lanes, int groups, uint8_t *line)
SUMS_GROUPS(values, lanes, groups, line, 0)
{
	opaque_strip(values, lanes, groups, line);
}

STEP void
sum_clear(const int16_t *values, const int16_t *lanes, int groups, uint8_t *line)
SUMS_GROUPS(values, lanes, groups, line, 1)
{
	clear_strip(values, lanes, groups, line);
}

/* The same if a single line of a group has all of the weights */
static const int16_t only[4][8] = {
	{ LANCZOS_ONE, 0, 0, 0, LANCZOS_ONE }, { 0, LANCZOS_ONE, 0, 0, 0, LANCZOS_ONE },
	{ 0, 0, LANCZOS_ONE, 0, 0, 0, LANCZOS_ONE }, { 0, 0, 0, LANCZOS_ONE, 0, 0, 0, LANCZOS_ONE },
};

STEP void
copy_opaque(const int16_t *values, int lane, uint8_t *line)
PROMISE(needs(NEW_GROUP(values, 0) && lane >= 0 && lane <= 3 && object(line, 4 * STRIP)) writes(whole(line)))
{
	opaque_strip(values, only[lane], 1, line);
}

STEP void
copy_clear(const int16_t *values, int lane, uint8_t *line)
PROMISE(needs(NEW_GROUP(values, 1) && lane >= 0 && lane <= 3 && object(line, 4 * STRIP)) writes(whole(line)))
{
	clear_strip(values, only[lane], 1, line);
}

/* Add up the weights of the next new row: partial[k] is the sum of the first k ones. */
static void
sum_weights(Strips *s)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_ROWS(s) && s->done >= 0 && s->done < s->out_h)
	writes(whole(s->partial))
)
{
	const Pair *const table = s->rows + line_start(s->done, PADDED(s->out_h), s->row_pairs);
	int sum = 0;
	for (int k = 0; k < s->row_pairs; k++)
	LOOP(
		writes(k, sum, whole(s->partial))
		keeps(k >= 0 && k <= s->row_pairs && sum >= -65536 * k && sum <= 65536 * k)
		lessens(s->row_pairs - k)
	)
	{
		s->partial[2 * k] = sum;
		sum += table[k].weight[0];
		s->partial[2 * k + 1] = sum;
		sum += table[k].weight[1];
	}
	s->partial[2 * s->row_pairs] = sum;
}

/* Groups which follow each other, from this place on */
typedef struct {
	uint32_t place;
	int count;
} Groups;
#define GROUPS_THERE(s, g) THERE(s, (g).place, (g).count)

/* The groups with the lines of the next new row for a strip */
static Groups
groups_of(Strips *s, int i)
PROMISE(
	needs(STRIPS_SELF(s) && object(s->strip, sizeof(ColumnStrip) * s->count) && STRIPS_BEGIN(s) && i >= 0 && i < s->count)
	writes(s->strip[i].head)
	gives(GROUPS_THERE(s, returned))
)
{
	ColumnStrip *const t = s->strip + i;
	const uint32_t place = line_start(i, s->count, s->room);
	const int16_t *const begin = s->begin + 4 * place;
	int groups = between(1, t->groups, s->room);
	const int head = t->head = first_group(s, place, between(0, t->head, groups - 1), groups);
	/* The last ones can be behind the window. */
	while (groups > head + 1 && begin[4 * groups - 4] >= s->window.end)
	LOOP(writes(groups) keeps(groups > head && groups <= s->room) lessens(groups))
		groups--;
	return (Groups) { place + head, groups - head };
}

/* The weights for these groups: those of all lines until the next one counts */
static void
spread_weights(Strips *s, Groups g)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_BEGIN(s) && object(s->partial, 2 * (2 * s->row_pairs + 1)) && object(s->lanes, 16 * s->room))
	needs(GROUPS_THERE(s, g) && s->window.start >= 0 && s->window.start <= MOST_SOURCE)
	writes(whole(s->lanes))
)
{
	const int16_t *const begin = s->begin + 4 * g.place;
	const int n = 2 * s->row_pairs, start = s->window.start;
	int last = 0;
	for (int k = 0; k < 4 * g.count; k++)
	LOOP(
		writes(k, last, whole(s->lanes))
		keeps(k >= 0 && k <= 4 * g.count && last >= 0 && last <= n)
		lessens(4 * g.count - k)
	)
	{
		const int next = k + 1 < 4 * g.count ? between(0, begin[k + 1] - start, n) : n;
		int16_t *const lanes = s->lanes + 8 * (k / 4) + k % 4;
		lanes[0] = lanes[4] = s->partial[next] - s->partial[last];
		last = next;
	}
}

/* Which line of the first group is the first one of the next new row, if that has no others? Otherwise -1. */
static int
only_line(const Strips *s, Groups g)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_BEGIN(s) && GROUPS_THERE(s, g))
	writes()
	gives(returned >= -1 && returned <= 3)
)
{
	const int16_t *const begin = s->begin + 4 * g.place;
	const int start = s->window.start;
	const int line = begin[1] > start ? 0 : begin[2] > start ? 1 : begin[3] > start ? 2 : 3;
	return (line == 3 && g.count == 1) || begin[line + 1] >= s->window.end ? line : -1;
}

static void
copy_strip(const Strips *s, const int16_t *values, int lane, uint8_t *line)
{
	if (s->alpha)
		copy_clear(values, lane, line);
	else
		copy_opaque(values, lane, line);
}

static void
sum_strip(const Strips *s, const int16_t *values, int groups, uint8_t *line)
{
	if (s->alpha)
		sum_clear(values, s->lanes, groups, line);
	else
		sum_opaque(values, s->lanes, groups, line);
}

int
strips_ready(const Strips *s)
{
	return s->done < s->out_h && s->window.end <= s->lines;
}

void
strips_row(Strips *s, uint8_t *line)
{
	/* Neighbours often have the same lines, and then the same weights. */
	Groups last = { 0, 0 };
	sum_weights(s);
	for (int i = 0; i < s->count; i++)
	LOOP(
		writes(i, last, whole(s->strip), whole(s->lanes), whole(line))
		keeps(i >= 0 && i <= s->count && (last.count == 0 || GROUPS_THERE(s, last)) && STRIPS_FIT(s))
		lessens(s->count - i)
	)
	{
		uint8_t *const to = line + 4 * STRIP * i;
		const Groups g = groups_of(s, i);
		const int16_t *const values = s->values + GROUP_NUMBERS(s->alpha) * g.place;
		const int lane = only_line(s, g);
		if (lane >= 0) {
			copy_strip(s, values, lane, to);
			continue;
		}
		if (last.count != g.count || memcmp(s->begin + 4 * g.place, s->begin + 4 * last.place, 8 * g.count))
			spread_weights(s, g);
		last = g;
		sum_strip(s, values, g.count, to);
	}
	s->done++;
	s->window = next_window(&s->down, s->done, s->row_pairs, s->window.start);
}

/* ---- Comparisons ---- */

INLINE int
same_sixteen(const uint8_t *p, const uint8_t *q)
{
	const vec a = wasm_v128_xor(wasm_v128_load(p + 48), wasm_v128_load(q + 48)), b = wasm_v128_xor(wasm_v128_load(p + 32), wasm_v128_load(q + 32));
	const vec c = wasm_v128_xor(wasm_v128_load(p + 16), wasm_v128_load(q + 16)), d = wasm_v128_xor(wasm_v128_load(p), wasm_v128_load(q));
	return !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)));
}

/* Are n pixels the same? Rows often differ where the last ones did, so this looks there first. */
INLINE int
compare_pixels(const uint8_t *a, const uint8_t *b, int n, int *where)
{
	if (n < 16)
		return !memcmp(a, b, 4 * n);
	const int first = between(0, *where, n - 16);
	if (!same_sixteen(a + 4 * first, b + 4 * first))
		return 0;
	for (int x = 0; x < n; x += 16)
	LOOP(writes(x) keeps(x >= 0 && x < n + 16) lessens(n + 16 - x))
	{
		const int at = x < n - 16 ? x : n - 16;
		if (!same_sixteen(a + 4 * at, b + 4 * at)) {
			*where = at;
			return 0;
		}
	}
	return 1;
}

/* For two places in different buffers */
STEP int
same_pixels(const uint8_t *a, const uint8_t *b, int n, int *where)
PROMISE(
	needs(n >= 1 && n <= 4 * MOST_SOURCE && object(a, 4 * n) && object(b, 4 * n) && object(where, sizeof(*where)))
	writes(*where)
)
{
	return compare_pixels(a, b, n, where);
}

/* The same if the second ones are `step` bytes behind the first ones */
STEP int
same_behind(const uint8_t *p, size_t step, int n, int *where)
PROMISE(
	needs(n >= 1 && n <= 4 * MOST_SOURCE && step <= MOST_ROW_STRIDE && object(p, step + 4 * n) && object(where, sizeof(*where)))
	writes(*where)
)
{
	return compare_pixels(p, p + step, n, where);
}

/* Note for each chunk which of n rows differ from the one above, which is `above` for the first one. The last row has the
 * highest bit, and the others follow, also those of earlier calls. */
STEP void
compare_rows(const uint8_t *above, const uint8_t *rows, size_t stride, int n, int w, uint64_t *differ)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && object(above, 4 * w) && n >= 1 && n <= MOST_LINES && SOURCE_ROWS(rows, stride, n, w) && object(differ, 8 * STRIPS_CHUNKS(w)))
	writes(whole(differ))
)
{
	const uint8_t *const last = rows + row_offset(n - 1, n, stride), *const other = rows + row_offset(n > 1 ? n - 2 : 0, n, stride);
	for (int i = 0; i < STRIPS_CHUNKS(w); i++)
	COUNTS(i, STRIPS_CHUNKS(w), whole(differ))
	{
		const int x = CHUNK * i, left = w - x;
		uint32_t mask = 0;
		/* If all of the last rows were new, these are too, most of the time. Look at the last one only. */
		if (left >= CHUNK && differ[i] >> 52 == 0xfff && n > 2 && !same_sixteen(other + 4 * x, last + 4 * x))
			mask = ~0u << (32 - n);
		else if (left >= CHUNK) {
			vec a = wasm_v128_load(above + 4 * x + 48), b = wasm_v128_load(above + 4 * x + 32), c = wasm_v128_load(above + 4 * x + 16), d = wasm_v128_load(above + 4 * x);
			for (int k = 0; k < n; k++)
			COUNTS(k, n, mask, a, b, c, d)
			{
				const uint8_t *const p = rows + row_offset(k, n, stride) + 4 * x;
				const vec a1 = wasm_v128_load(p + 48), b1 = wasm_v128_load(p + 32), c1 = wasm_v128_load(p + 16), d1 = wasm_v128_load(p);
				const vec ab = wasm_v128_or(wasm_v128_xor(a, a1), wasm_v128_xor(b, b1)), cd = wasm_v128_or(wasm_v128_xor(c, c1), wasm_v128_xor(d, d1));
				mask = mask >> 1 | (uint32_t) wasm_v128_any_true(wasm_v128_or(ab, cd)) << 31;
				a = a1, b = b1, c = c1, d = d1;
			}
		}
		else
			for (int k = 0; k < n; k++)
			COUNTS(k, n, mask)
				mask = mask >> 1 | (uint32_t) !!memcmp((k ? rows + row_offset(k - 1, n, stride) : above) + 4 * x, rows + row_offset(k, n, stride) + 4 * x, 4 * left) << 31;
		differ[i] = differ[i] >> n | (uint64_t) mask << 32;
	}
}

/* ---- Pixels ---- */

/* Is this bit there? */
#define HAS(mask, i) ((i) >= 0 && (i) < 32 && ((uint32_t) (mask) >> (i) & 1))

/* Which of the last n rows differ from the one above, for the pixels of a strip */
static uint32_t
new_rows(const Strips *s, int i, int n)
PROMISE(
	needs(STRIPS_SELF(s) && STRIPS_COLUMNS(s) && s->block.w == 1 && object(s->differ, 8 * STRIPS_CHUNKS(s->w)) && i >= 0 && i < s->count && n >= 1 && n <= MOST_LINES)
	writes()
	gives(returned >> n == 0)
)
{
	const Span span = span_of(s, i);
	const int from = span.first / CHUNK, end = (between(1, span.first + 2 * span.pairs, s->w) + CHUNK - 1) / CHUNK;
	uint64_t differ = 0;
	for (int k = from; k < end; k++)
	COUNTS(k, end, differ)
		differ |= s->differ[k];
	const uint32_t mask = differ >> (64 - n);
	return s->lines ? mask : mask | 1;
}

/* Groups in so many rows */
#define GROUPS(mask) ((__builtin_popcount(mask) + 3) / 4)

/* Take the next four of the rows in a mask, or the last one of them again. Returns the others. `begin` gets their lines. */
static uint32_t
next_four(uint32_t mask, int line, int *row, int16_t *begin)
PROMISE(
	needs(mask && mask >> MOST_LINES == 0 && line >= 0 && line <= MOST_SOURCE && object(row, 4 * sizeof(*row)) && object(begin, 4 * sizeof(*begin)))
	writes(whole(row), whole(begin))
	gives(HAS(mask, row[0]) && HAS(mask, row[1]) && HAS(mask, row[2]) && HAS(mask, row[3]))
	gives(returned < mask && (returned & ~mask) == 0 && GROUPS(returned) == GROUPS(mask) - 1)
)
{
	int last = 0;
	for (int k = 0; k < 4; k++) {
		begin[k] = NEVER;
		if (mask) {
			last = __builtin_ctz(mask);
			begin[k] = line + last;
			mask &= mask - 1;
		}
		row[k] = last;
	}
	return mask;
}

/* What the functions for groups of pixels need and change */
#define PIXEL_STRIPS(s) (STRIPS_SELF(s) && (s)->block.w == 1 && STRIPS_COLUMNS(s) && STRIPS_GROUPS(s))
#define GROUP_CHANGES(s) whole((s)->strip), whole((s)->values), whole((s)->begin)
/* and those which make groups of all strips from rows of pixels */
#define TAKING_ROWS(s) (PIXEL_STRIPS(s) && object((s)->packed, STRIPS_PACKED((s)->w)) && (!(s)->alpha || object((s)->wide, STRIPS_WIDE((s)->w))))

/* What making a group for strip i changes */
#define STRIP_CHANGES(s, i) (s)->strip[i].groups, whole((s)->values), whole((s)->begin)

/* Make a strip of a group from rows of colors times alpha, which are at these places and begin with sample `first`.
 * Proof: choose */
static void
add_wide_strip(Strips *s, int i, int first, const uint32_t *rows, const int16_t *begin)
PROMISE(
	needs(PIXEL_STRIPS(s) && s->alpha && object(s->wide, STRIPS_WIDE(s->w)) && i >= 0 && i < s->count && first >= 0 && first <= MOST_SOURCE)
	needs(object(rows, 4 * sizeof(*rows)) && rows[0] <= 24 * PADDED(s->w) && rows[1] <= 24 * PADDED(s->w) && rows[2] <= 24 * PADDED(s->w) && rows[3] <= 24 * PADDED(s->w))
	needs(object(begin, 4 * sizeof(*begin)) && choose(any_strip, i) && HAS_ROOM(s, i, 1))
	writes(STRIP_CHANGES(s, i))
	gives(ONE_MORE(s, i))
)
{
	const Span span = span_of(s, i);
	const int n = between(1, s->out_w - STRIP * i, STRIP);
	const uint32_t skip = 8 * between(0, span.first - first, span.first);
	const uint32_t at[4] = { rows[0] + skip, rows[1] + skip, rows[2] + skip, rows[3] + skip };
	int16_t *const out = s->values + GROUP_NUMBERS(1) * next_group(s, i, begin);
	inside(STRIP * i, EVEN(n), PADDED(s->out_w), s->column_pairs);
	wide_clear_strip(s->wide, at, 16 * span.pairs, strip_table(s, i), span.first, s->column_pairs, n, out, LANCZOS_ONE);
}

/* The same for packed rows. Proof: choose */
static void
add_packed_strip(Strips *s, int i, int first, const int16_t *begin)
PROMISE(
	needs(PIXEL_STRIPS(s) && object(s->packed, STRIPS_PACKED(s->w)) && i >= 0 && i < s->count && first >= 0 && first <= MOST_SOURCE && object(begin, 4 * sizeof(*begin)))
	needs(choose(any_strip, i) && HAS_ROOM(s, i, 1))
	writes(STRIP_CHANGES(s, i))
	gives(ONE_MORE(s, i))
)
{
	const Span span = span_of(s, i);
	const int n = between(1, s->out_w - STRIP * i, STRIP);
	const uint8_t *const packed = s->packed + 12 * between(0, span.first - first, span.first);
	int16_t *const out = s->values + GROUP_NUMBERS(s->alpha) * next_group(s, i, begin);
	inside(STRIP * i, EVEN(n), PADDED(s->out_w), s->column_pairs);
	if (!SLIM && s->alpha)
		packed_clear_strip(packed, 24 * span.pairs, strip_table(s, i), span.first, s->column_pairs, n, out);
	else
		packed_strip(packed, 24 * span.pairs, strip_table(s, i), span.first, s->column_pairs, n, out);
}

/* No strip has too many groups. Those from `from` to `i` have room for n more ones, and from there to `end` for n + 1. */
#define ROOM_FROM(s, from, i, end, n) whichever(any_strip, (s)->count, GROUPS_FIT(s, any_strip < (from) || any_strip >= (end) ? 0 : (n) + (any_strip >= (i))))

/* Do that for the strips from `from` to `end`. For the proof, `left` is how many more groups there can be. */
static void
add_packed_strips(Strips *s, int from, int end, int first, const int16_t *begin, int left)
PROMISE(
	needs(PIXEL_STRIPS(s) && object(s->packed, STRIPS_PACKED(s->w)) && from >= 0 && from < end && end <= s->count && first >= 0 && first <= MOST_SOURCE)
	needs(object(begin, 4 * sizeof(*begin)) && left >= 0 && left < MOST_LINES / 4 && ROOM_FROM(s, from, from, end, left))
	writes(GROUP_CHANGES(s))
	gives(ROOM_FROM(s, from, end, end, left))
)
{
	(void) left;
	for (int i = from; i < end; i++)
	LOOP(
		writes(i, GROUP_CHANGES(s))
		keeps(i >= from && i <= end && ROOM_FROM(s, from, i, end, left))
		lessens(end - i)
	)
		add_packed_strip(s, i, first, begin);
}

/* The same for rows of colors times alpha */
static void
add_wide_strips(Strips *s, int from, int end, int first, const uint32_t *rows, const int16_t *begin, int left)
PROMISE(
	needs(PIXEL_STRIPS(s) && s->alpha && object(s->wide, STRIPS_WIDE(s->w)) && from >= 0 && from < end && end <= s->count && first >= 0 && first <= MOST_SOURCE)
	needs(object(rows, 4 * sizeof(*rows)) && rows[0] <= 24 * PADDED(s->w) && rows[1] <= 24 * PADDED(s->w) && rows[2] <= 24 * PADDED(s->w) && rows[3] <= 24 * PADDED(s->w))
	needs(object(begin, 4 * sizeof(*begin)) && left >= 0 && left < MOST_LINES / 4 && ROOM_FROM(s, from, from, end, left))
	writes(GROUP_CHANGES(s))
	gives(ROOM_FROM(s, from, end, end, left))
)
{
	(void) left;
	for (int i = from; i < end; i++)
	LOOP(
		writes(i, GROUP_CHANGES(s))
		keeps(i >= from && i <= end && ROOM_FROM(s, from, i, end, left))
		lessens(end - i)
	)
		add_wide_strip(s, i, first, rows, begin);
}

/* Multiply w pixels of four rows by alpha. The last rows can be the same. `to` gets their places. */
static void
widen_rows(const Strips *s, const uint8_t *rows, const uint32_t *at, int w, uint32_t *to)
PROMISE(
	needs(STRIPS_SELF(s) && object(s->wide, STRIPS_WIDE(s->w)) && w >= 1 && w <= s->w && PLACES(at) && object(rows, LAST_PLACE(at) + 4 * w) && object(to, 4 * sizeof(*to)))
	writes(whole(s->wide), whole(to))
	gives(to[0] <= 24 * PADDED(s->w) && to[1] <= 24 * PADDED(s->w) && to[2] <= 24 * PADDED(s->w) && to[3] <= 24 * PADDED(s->w))
)
{
	const uint32_t size = 8 * PADDED(s->w);
	for (uint32_t k = 0; k < 4; k++) {
		to[k] = size * k;
		if (k && at[k] == at[k - 1])
			to[k] = to[k - 1];
		else
			widen(rows + at[k], s->wide + size / 2 * k, w, 1);
	}
}

/* Make groups of the new rows for strips from `from` to `end`, all of which have the same ones. */
static void
add_groups(Strips *s, const uint8_t *rows, size_t stride, int n, uint32_t mask, int from, int end)
PROMISE(
	needs(TAKING_ROWS(s) && n >= 1 && n <= MOST_LINES && SOURCE_ROWS(rows, stride, n, s->w) && mask >> n == 0)
	needs(s->lines >= 0 && s->lines <= MOST_SOURCE && s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256)
	needs(from >= 0 && from < end && end <= s->count && ROOM_FROM(s, from, end, end, GROUPS(mask)))
	writes(s->wait, s->longer, GROUP_CHANGES(s), whole(s->packed); s->alpha: whole(s->wide))
	gives(s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256 && STRIPS_FIT(s))
)
{
	const Span span = span_of(s, from), last = span_of(s, end - 1);
	const int first = span.first, pairs = between(1, (last.first - first) / 2 + last.pairs, (s->blocks + 1) / 2 - first / 2);
	int row[4];
	int16_t begin[4];
	uint32_t to[4];
	int left = GROUPS(mask); /* These are so many groups. */
	while (mask)
	LOOP(
		writes(mask, left, s->wait, s->longer, whole(row), whole(begin), whole(to), GROUP_CHANGES(s), whole(s->packed); s->alpha: whole(s->wide))
		keeps(mask >> n == 0 && s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256)
		keeps(left == GROUPS(mask) && left <= MOST_LINES / 4 && ROOM_FROM(s, from, end, end, left))
		lessens(mask)
	)
	{
		mask = next_four(mask, s->lines, row, begin);
		left--;
		const uint32_t at[4] = { row_offset(row[0], n, stride) + 4 * first, row_offset(row[1], n, stride) + 4 * first,
			row_offset(row[2], n, stride) + 4 * first, row_offset(row[3], n, stride) + 4 * first };
		int packed = 1;
		if (!s->alpha)
			pack_opaque(rows, at, pairs, s->w - first, s->packed);
		else if (SLIM || s->wait) {
			s->wait -= !SLIM;
			packed = 0;
		}
		else {
			packed = pack_if_opaque(rows, at, pairs, s->w - first, s->packed);
			s->longer = packed ? 0 : between(8, 2 * s->longer, 256);
			s->wait = s->longer;
		}
		if (packed)
			add_packed_strips(s, from, end, first, begin, left);
		else {
			widen_rows(s, rows, at, between(1, 2 * pairs, s->w - first), to);
			add_wide_strips(s, from, end, first, to, begin, left);
		}
	}
}

/* Can both have the same rows? Taking one that isn't new for a strip is fine if it doesn't need another group. */
static int
join_strips(uint32_t a, uint32_t b)
{
	const uint32_t both = a | b;
	return a == b || (__builtin_popcount(a) >= 3 && __builtin_popcount(b) >= 3 && GROUPS(both) == GROUPS(a) && GROUPS(both) == GROUPS(b));
}

/* Turn up to 16 rows of pixels into groups. */
static void
take_rows(Strips *s, const uint8_t *rows, size_t stride, int n)
PROMISE(
	needs(TAKING_ROWS(s) && object(s->last, 4 * s->w) && object(s->differ, 8 * STRIPS_CHUNKS(s->w)) && n >= 1 && n <= MOST_LINES && SOURCE_ROWS(rows, stride, n, s->w))
	needs(STRIPS_FIT(s) && s->lines >= 0 && s->lines <= MOST_SOURCE - n && s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256)
	writes(s->lines, s->wait, s->longer, GROUP_CHANGES(s), whole(s->packed), whole(s->last), whole(s->differ); s->alpha: whole(s->wide))
	gives(STRIPS_FIT(s) && s->lines == before(s->lines) + n && s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256)
)
{
	uint32_t mask = 0;
	int from = 0;
	/* Nothing is above the first row, and that is new anyway. */
	if (!s->lines)
		memcpy(s->last, rows, 4 * s->w);
	compare_rows(s->last, rows, stride, n, s->w, s->differ);
	for (int i = 0; i < s->count; i++)
	LOOP(
		writes(i, mask, from, s->wait, s->longer, GROUP_CHANGES(s), whole(s->packed); s->alpha: whole(s->wide))
		keeps(i >= 0 && i <= s->count && from >= 0 && (i == 0 ? from == 0 : from < i) && mask >> n == 0)
		keeps(ROOM_FROM(s, from, i, i, MOST_LINES / 4))
		keeps(s->wait >= 0 && s->wait <= 256 && s->longer >= 0 && s->longer <= 256)
		lessens(s->count - i)
	)
	{
		const uint32_t next = new_rows(s, i, n);
		if (i && !join_strips(mask, next)) {
			add_groups(s, rows, stride, n, mask, from, i);
			from = i;
			mask = 0;
		}
		make_room(s, i, MOST_LINES / 4);
		mask |= next;
	}
	add_groups(s, rows, stride, n, mask, from, s->count);
	memcpy(s->last, rows + row_offset(n - 1, n, stride), 4 * s->w);
	s->lines += n;
}

/* Rows become groups by fours. The last ones that arrive can have to wait for others. */
static int
add_pixels(Strips *s, const uint8_t *rows, size_t stride, int count)
PROMISE(
	needs(STRIPS(s) && STRIPS_STATE(s) && s->block.w == 1 && count >= 1 && count <= s->h - s->fed && SOURCE_ROWS(rows, stride, count, s->w))
	writes(STRIPS_CHANGES(s))
	gives(STRIPS_STATE(s) && returned >= 1 && returned <= count && s->fed == before(s->fed) + returned && s->done == before(s->done))
)
{
	const uint32_t size = 4 * s->w;
	if (!s->waiting && count >= 4) {
		const int n = between(4, count & ~3, MOST_LINES);
		(void) rows_offset(0, n, count, stride);
		take_rows(s, rows, stride, n);
		s->fed += n;
		return n;
	}
	const int n = between(1, count, 4 - s->waiting);
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(s->held))
		memcpy(s->held + size * (s->waiting + i), rows + row_offset(i, count, stride), size);
	s->waiting += n;
	s->fed += n;
	if (s->waiting == 4 || s->fed == s->h) {
		(void) product(s->waiting - 1, size);
		(void) product(2, size);
		(void) product(1, size);
		adds_up(1, 2, 3, size); /* only for the proof */
		take_rows(s, s->held, size, s->waiting);
		s->waiting = 0;
	}
	return n;
}

/* ---- Lines of blocks ---- */

/* What the functions for groups of blocks need */
#define BLOCK_STRIPS(s) (STRIPS_SELF(s) && (s)->block.w >= 2 && STRIPS_COLUMNS(s) && STRIPS_GROUPS(s) && object((s)->wide, 5 * BLOCK_ROW(s)) && \
	(s)->pending >= 1 && (s)->pending <= 4)

/* Which of the pending lines differ from the one above in the blocks of a strip? */
static uint32_t
new_lines(Strips *s, int i)
PROMISE(
	needs(BLOCK_STRIPS(s) && i >= 0 && i < s->count)
	writes(s->strip[i].where)
	gives(returned >> s->pending == 0)
)
{
	const uint32_t size = BLOCK_ROW(s);
	const Span span = span_of(s, i);
	uint32_t mask = 0;
	for (int k = 0; k < s->pending; k++)
	LOOP(writes(k, mask, s->strip[i].where) keeps(k >= 0 && k <= s->pending && mask >> k == 0) lessens(s->pending - k))
	{
		const uint8_t *const line = (const uint8_t *) s->wide + size * k + 8 * span.first;
		mask |= (uint32_t) ((!k && !s->number[0]) || !same_behind(line, size, 4 * span.pairs, &s->strip[i].where)) << k;
	}
	return mask;
}

/* Turn these lines into a group for a strip. Proof: choose; inline make_room */
static void
add_lines(Strips *s, int i, uint32_t mask)
PROMISE(
	needs(BLOCK_STRIPS(s) && i >= 0 && i < s->count && mask && mask >> 4 == 0)
	needs(choose(any_strip, i) && HAS_ROOM(s, i, 0))
	writes(s->strip[i].head, STRIP_CHANGES(s, i))
	gives(s->strip[i].groups >= 0 && s->strip[i].groups <= s->room)
)
{
	const uint32_t size = BLOCK_ROW(s);
	const Span span = span_of(s, i);
	const int n = between(1, s->out_w - STRIP * i, STRIP), start = 8 * span.first;
	int row[4];
	int16_t begin[4];
	next_four(mask, 0, row, begin);
	const uint32_t at[4] = { size * (1 + row[0]) + start, size * (1 + row[1]) + start, size * (1 + row[2]) + start, size * (1 + row[3]) + start };
	for (int k = 0; k < 4; k++)
		if (begin[k] != NEVER)
			begin[k] = s->number[row[k]];
	make_room(s, i, 1);
	int16_t *const out = s->values + GROUP_NUMBERS(s->alpha) * next_group(s, i, begin);
	inside(STRIP * i, EVEN(n), PADDED(s->out_w), s->column_pairs);
	if (s->alpha)
		wide_clear_strip(s->wide, at, 16 * span.pairs, strip_table(s, i), span.first, s->column_pairs, n, out, s->block.one);
	else
		wide_strip(s->wide, at, 16 * span.pairs, strip_table(s, i), span.first, s->column_pairs, n, out);
}

/* Turn the pending lines into a group for each strip that has a new one. */
static void
take_lines(Strips *s)
PROMISE(
	needs(BLOCK_STRIPS(s) && STRIPS_FIT(s))
	writes(s->pending, GROUP_CHANGES(s), whole(s->wide))
	gives(s->pending == 0 && STRIPS_FIT(s))
)
{
	const uint32_t size = BLOCK_ROW(s);
	for (int i = 0; i < s->count; i++)
	LOOP(writes(i, GROUP_CHANGES(s)) keeps(i >= 0 && i <= s->count && STRIPS_FIT(s)) lessens(s->count - i))
	{
		const uint32_t mask = new_lines(s, i);
		if (mask)
			add_lines(s, i, mask);
	}
	/* The next line can be compared with the last one. */
	memcpy(s->wide, (const char *) s->wide + size * s->pending, size);
	s->pending = 0;
}

/* The source rows of a line */
static Window
rows_of(const Strips *s, int line)
PROMISE(
	needs(STRIPS_SELF(s) && s->block.w >= 2 && line >= 0 && line < s->down.from)
	writes()
	gives(returned.start >= 0 && returned.end > returned.start && returned.end - returned.start <= s->block.h && returned.start <= MOST_SOURCE)
)
{
	const int h = s->block.h, start = block_start(s->h, h, s->down.from, line);
	return (Window) { start, start + between(1, block_start(s->h, h, s->down.from, line + 1) - start, h) };
}

/* Sums with alpha begin here. */
static void
start_sums(int16_t *sums, uint32_t n)
PROMISE(needs(n >= 8 && n % 8 == 0 && n <= 4 * MOST_SOURCE && object(sums, 2 * n)) writes(whole(sums)))
{
	for (uint32_t x = 0; x < n; x += 8)
	LOOP(writes(x, whole(sums)) keeps(x <= n && x % 8 == 0) lessens(n - x))
		wasm_v128_store(sums + x, wasm_i16x8_splat(-32768));
}

/* What changes with source rows for blocks */
#define BLOCK_CHANGES(s) (s)->pending, bytes((s)->number, sizeof((s)->number)), (s)->seen, (s)->added, GROUP_CHANGES(s), whole((s)->wide)
#define BLOCK_STATE(s) ((s)->pending >= 0 && (s)->pending <= 3 && (s)->seen >= 0 && (s)->seen <= (s)->down.from && (s)->added >= 0 && (s)->added < (s)->block.h && STRIPS_FIT(s))

/* Add source rows to the next line, all of which there are, or those that it lacks. Returns how many. */
static int
add_blocks_of(Strips *s, const uint8_t *rows, size_t stride, int count)
PROMISE(
	needs(STRIPS_SELF(s) && s->block.w >= 2 && STRIPS_COLUMNS(s) && STRIPS_GROUPS(s) && object(s->wide, 5 * BLOCK_ROW(s)))
	needs(BLOCK_STATE(s) && s->seen < s->down.from && count >= 1 && SOURCE_ROWS(rows, stride, count, s->w))
	writes(BLOCK_CHANGES(s))
	gives(BLOCK_STATE(s) && returned >= 1 && returned <= count)
)
{
	const uint32_t size = BLOCK_ROW(s);
	const Window all = rows_of(s, s->seen);
	const int height = all.end - all.start, left = between(1, height - s->added, height), n = count < left ? count : left;
	int16_t *const sums = s->wide + size / 2 * (1 + s->pending);
	if (!s->added && s->alpha)
		start_sums(sums, size / 2);
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(s->wide))
	{
		/* Without a stride, all rows are the same. */
		const int both = i + 1 < n && stride && !s->alpha;
		add_to_blocks(s, rows + row_offset(i, count, stride), both ? stride : 0, sums, !s->alpha && !s->added && !i);
		i += both;
	}
	s->added += n;
	if (s->added < height)
		return n;
	s->added = 0;
	if (height < s->block.h)
		fill_blocks(s, sums, height);
	s->number[s->pending++] = s->seen++;
	if (s->pending == 4)
		take_lines(s);
	return n;
}

/* Does the next line repeat the one above? Both have to be complete then. `equal` is how many of its rows and those above
 * were the same as the one above them, up to its last one. */
static int
repeats(const Strips *s, int equal)
PROMISE(needs(STRIPS_SELF(s) && s->block.w >= 2 && s->seen >= 0 && s->seen < s->down.from) writes())
{
	const int h = s->block.h;
	if (s->added || !s->seen || equal < 2 * h - 1)
		return 0;
	const Window a = rows_of(s, s->seen - 1), b = rows_of(s, s->seen);
	return a.end - a.start == h && b.end - b.start == h;
}

/* For each of n rows, how many up to it are the same as the one above them */
static void
count_equal(Strips *s, const uint8_t *rows, size_t stride, int n, int *equal)
PROMISE(
	needs(STRIPS_SELF(s) && object(s->last, 4 * s->w) && n >= 1 && n <= MOST_LINES && SOURCE_ROWS(rows, stride, n, s->w) && object(equal, MOST_LINES * sizeof(*equal)))
	writes(s->equal, s->where, whole(equal))
)
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n, s->equal, s->where, whole(equal))
	{
		const uint8_t *const row = rows + row_offset(i, n, stride);
		const int same = i ? !stride || same_behind(rows + row_offset(i - 1, n, stride), stride, s->w, &s->where) : s->fed && same_pixels(s->last, row, s->w, &s->where);
		equal[i] = s->equal = same ? between(0, s->equal, MOST_SOURCE) + 1 : 0;
	}
}

static int
add_rows_of_blocks(Strips *s, const uint8_t *rows, size_t stride, int count)
PROMISE(
	needs(STRIPS(s) && STRIPS_STATE(s) && s->block.w >= 2 && count >= 1 && count <= s->h - s->fed && SOURCE_ROWS(rows, stride, count, s->w))
	writes(STRIPS_CHANGES(s))
	gives(STRIPS_STATE(s) && returned >= 1 && returned <= count && s->fed == before(s->fed) + returned && s->done == before(s->done))
)
{
	const int n = between(1, count, MOST_LINES), h = s->block.h;
	int equal[MOST_LINES];
	(void) rows_offset(0, n, count, stride);
	count_equal(s, rows, stride, n, equal);
	for (int i = 0; i < n && s->seen < s->down.from;)
	LOOP(
		writes(i, BLOCK_CHANGES(s))
		keeps(i >= 0 && i <= n && BLOCK_STATE(s))
		lessens(n - i)
	)
	{
		if (h <= n - i && repeats(s, equal[i + h - 1])) {
			s->seen++;
			i += h;
		}
		else {
			(void) rows_offset(i, n - i, n, stride);
			i += add_blocks_of(s, rows + row_offset(i, n, stride), stride, n - i);
		}
	}
	/* It's there already if all of these rows are the same as the one before them. */
	if (equal[n - 1] < n)
		memcpy(s->last, rows + row_offset(n - 1, n, stride), 4 * s->w);
	s->fed += n;
	if (s->pending && s->fed == s->h)
		take_lines(s);
	/* Those that repeat a pending line can wait with it. */
	s->lines = s->pending ? s->number[0] : s->seen;
	return n;
}

int
strips_add(Strips *s, const uint8_t *rows, size_t stride, int count)
{
	return s->block.w > 1 ? add_rows_of_blocks(s, rows, stride, count) : add_pixels(s, rows, stride, count);
}

/* ---- Memory ---- */

void
strips_restart(Strips *s)
{
	s->fed = s->lines = s->done = s->waiting = s->wait = s->longer = s->pending = s->seen = s->added = s->equal = s->where = 0;
	s->number[0] = 0;
	s->window = next_window(&s->down, 0, s->row_pairs, 0);
	memset(s->strip, 0, sizeof(*s->strip) * s->count);
	if (s->block.w == 1)
		memset(s->differ, 0xff, sizeof(*s->differ) * STRIPS_CHUNKS(s->w));
}

/* Room for the groups of all strips
 * Proof: products */
static uint32_t
places(uint32_t count, uint32_t room)
PROMISE(
	needs(count >= 1 && count <= MOST_SAMPLES / STRIP && room >= 1 && room <= MOST_GROUPS)
	writes()
	gives(returned == PRODUCT(count, room) && returned >= 1 && returned <= 1 << 22)
)
{
	return count * room;
}

/* These three return 0 if memory runs out. */
static int
allocate_tables(Strips *s, int pad_x, int pad_y, int lobes)
PROMISE(
	needs(object(s, sizeof(Strips)) && s->w >= 1 && s->w <= MOST_SOURCE && s->h >= 1 && s->h <= MOST_SOURCE)
	needs(s->out_w >= 1 && s->out_w <= MOST_SAMPLES && s->out_h >= 1 && s->out_h <= MOST_SAMPLES && NOT_TOO_SMALL(s->h, s->out_h))
	needs(pad_x >= 0 && pad_x <= 7 && pad_y >= 0 && pad_y <= 7 && (lobes == 2 || lobes == 3))
	writes(s->block, s->blocks, s->down, s->column_pairs, s->row_pairs, s->count, s->room, pointer(s->columns), pointer(s->rows), heap)
	gives(returned ? STRIPS_SIZES(s) && STRIPS_COLUMNS(s) && PAIR_TABLE(s->rows, s->out_h, s->row_pairs) : OWNED(s->columns) && OWNED(s->rows))
	gives(returned || heap_can_fail)
	gives(!returned || (heap_grew(STRIPS_TABLE_BYTES(s)) && heap_peak(STRIPS_TABLE_BYTES(s))))
	gives(!returned || s->row_pairs <= PLAN_LANCZOS_EACH(s->h / s->out_h))
)
{
	Pair *columns, *rows;
	const int w = s->w, h = s->h, out_w = s->out_w, out_h = s->out_h;
	const PixelBlock block = s->block = resize_block(w, h, out_w, out_h);
	/* The centers of the new pixels depend on the true extent. */
	const Lanczos across = even_pairs(with_lobes(blocks_axis(w, out_w, pad_x, block.w, block.one), lobes));
	s->blocks = across.from;
	s->down = with_lobes(blocks_axis(h, out_h, pad_y, block.h, LANCZOS_ONE), lobes);
	s->column_pairs = lanczos_table(&across, &columns);
	s->columns = columns;
	s->row_pairs = lanczos_table(&s->down, &rows);
	s->rows = rows;
	s->count = (out_w + STRIP - 1) / STRIP;
	s->room = STRIPS_ROOM(s->row_pairs);
	return columns && rows;
}

/* What the plan for groups counts with. Proof: products */
static inline void
many_groups(uint32_t strips, uint32_t room)
PROMISE(
	needs(strips <= 1 << 10 && room <= 1 << 13)
	writes()
	gives(PRODUCT(STRIP * strips, 2 * room) == 2 * STRIP * PRODUCT(strips, room))
)
{
	(void) strips, (void) room;
}

static int
allocate_groups(Strips *s)
PROMISE(
	needs(STRIPS_SELF(s) && s->row_pairs <= PLAN_LANCZOS_EACH(s->h / s->out_h))
	writes(pointer(s->strip), pointer(s->values), pointer(s->begin), pointer(s->partial), pointer(s->lanes), heap)
	gives(returned ? STRIPS_GROUPS(s) && object(s->partial, 2 * (2 * s->row_pairs + 1)) && object(s->lanes, 16 * s->room)
		: OWNED(s->strip) && OWNED(s->values) && OWNED(s->begin) && OWNED(s->partial) && OWNED(s->lanes))
	gives(returned || heap_can_fail)
	gives(!returned || (heap_grew(STRIPS_GROUP_BYTES(s)) && heap_peak(STRIPS_GROUP_BYTES(s))))
)
{
	const uint32_t groups = places(s->count, s->room);
	const int h = s->h, out_w = s->out_w, out_h = s->out_h;
	grows(STRIP * s->count, 2 * s->room, out_w + STRIP - 1, 3 * (h / out_h) + 16);
	many_groups(s->count, s->room);
	s->strip = malloc(planned(sizeof(*s->strip) * s->count, PLAN_STRIP(out_w)));
	s->values = malloc(planned(sizeof(*s->values) * GROUP_NUMBERS(s->alpha) * groups, PLAN_VALUES(out_w, h, out_h)));
	s->begin = malloc(planned(sizeof(*s->begin) * 4 * groups, PLAN_BEGIN(out_w, h, out_h)));
	s->partial = malloc(planned(sizeof(*s->partial) * (2 * s->row_pairs + 1), PLAN_PARTIAL(h, out_h)));
	s->lanes = malloc(planned(sizeof(*s->lanes) * 8 * s->room, PLAN_LANES(h, out_h)));
	return s->strip && s->values && s->begin && s->partial && s->lanes;
}

/* For source rows, or lines of blocks */
static int
allocate_source(Strips *s)
PROMISE(
	needs(STRIPS_SELF(s) && s->held == NULL && s->differ == NULL && s->packed == NULL && s->wide == NULL)
	writes(pointer(s->last), pointer(s->held), pointer(s->differ), pointer(s->packed), pointer(s->wide), heap)
	gives(returned ? STRIPS_SOURCE(s) : OWNED(s->last) && OWNED(s->held) && OWNED(s->differ) && OWNED(s->packed) && OWNED(s->wide))
	gives(returned || heap_can_fail)
	gives(!returned || (heap_grew(STRIPS_SOURCE_BYTES(s)) && heap_peak(STRIPS_SOURCE_BYTES(s))))
)
{
	const int w = s->w;
	if (!(s->last = malloc(planned(4 * w, PLAN_LAST(w)))))
		return 0;
	if (s->block.w > 1)
		return !!(s->wide = malloc(planned(5 * BLOCK_ROW(s), PLAN_WIDE(w))));
	s->held = malloc(planned(4 * 4 * w, PLAN_HELD(w)));
	s->differ = malloc(planned(sizeof(*s->differ) * STRIPS_CHUNKS(w), PLAN_DIFFER(w)));
	s->packed = malloc(planned(STRIPS_PACKED(w), PLAN_PACKED(w)));
	return s->held && s->differ && s->packed && (!s->alpha || (s->wide = malloc(planned(STRIPS_WIDE(w), PLAN_WIDE(w)))));
}

Strips *
strips_new(int w, int h, int out_w, int out_h, int alpha, int pad_x, int pad_y, int lobes)
{
	Strips *const s = calloc(1, planned_constant(sizeof(*s), PLAN_FILTER));
	if (!s)
		return NULL;
	*s = (Strips) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .alpha = !!alpha };
	if (allocate_tables(s, pad_x, pad_y, lobes) && allocate_groups(s) && allocate_source(s))
		return s;
	strips_free(s);
	return NULL;
}

void
strips_free(Strips *s)
{
	if (!s)
		return;
	free(s->columns);
	free(s->rows);
	free(s->strip);
	free(s->values);
	free(s->begin);
	free(s->partial);
	free(s->lanes);
	free(s->last);
	free(s->held);
	free(s->differ);
	free(s->packed);
	free(s->wide);
	free(s);
}

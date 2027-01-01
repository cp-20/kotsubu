#include "gif-planes.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
#include "geometry.h"
#include "gif-reader.h"
#include "marks.h"
#include "planned.h"
#include "simd.h"

/* All sums are exact, except for two steps that round. Between both
 * directions, a sum has 15 bits. The last step makes a byte of it.
 *
 * A color that fills everything has to give the same values to all pixels,
 * but the weights of rows don't have the same sum everywhere. Such a color is
 * a multiple of 1/16 for the brightness, or of 1/4, and exactly between two
 * bytes if it isn't at least so far from there. The first step adds 1/32 or
 * 1/64, which is much more than what rounding changes, so this always goes up. */

enum {
	COLUMNS_MOST = 1 << 14, ROWS_MOST = 254,
	LIGHT_SHIFT = 5, TINT_SHIFT = 11, /* between both directions */
	/* The weights of rows for the colors of two new ones have this sum, but
	 * each of them is rounded. This changes a color by at most
	 * MOST_ROWS / 2 * 112 / TINT_SUM < 1/8, because rows have at most 112
	 * more or less than gray. If a source row counts for only one new row,
	 * it has up to half of the sum, which fits into 16 bits. */
	TINT_SUM = 64000,
	START = 16,                /* the least value of brightness and colors */
};

/* The sums of weights of a line. None of these limits is ever reached. But
 * nothing is proven about the content of the tables. */
static Below
below_line(const Planes *p, int line)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines)
	needs(PLANES_ROWS(p))
	writes()
	gives(returned.pairs >= 1 && returned.pairs <= p->row_pairs && returned.light[0] >= 1 && returned.light[0] <= 1 << 15)
	gives(returned.light[1] >= 1 && returned.light[1] <= 1 << 15 && returned.tint >= 1 && returned.tint <= 1 << 16)
)
{
	const Below *const b = &p->below[line];
	return (Below) { between(1, b->pairs, p->row_pairs), b->odd,
		{ between(1, b->light[0], 1 << 15), between(1, b->light[1], 1 << 15) }, between(1, b->tint, 1 << 16) };
}

/* ---- Sums of rows ---- */

uint32_t planes_palette[256] __attribute__((aligned(16)));

/* The words of four indices */
INLINE vec
four_words(uint32_t indices)
{
#define WORD(byte) ((const char *) planes_palette + (((byte) ? indices >> (8 * (byte) - 2) : indices << 2) & 0x3fc))
	vec v = wasm_v128_load32_zero(WORD(0));
	v = wasm_v128_load32_lane(WORD(1), v, 1);
	v = wasm_v128_load32_lane(WORD(2), v, 2);
	return wasm_v128_load32_lane(WORD(3), v, 3);
#undef WORD
}

/* Four indices from any address */
typedef struct {
	uint32_t all;
} __attribute__((packed, may_alias)) Four;

/* The words of four pixels, which are words or indices */
INLINE vec
load_four(const uint8_t *p, const int indexed)
{
	return indexed ? four_words(any_at((const Four *) p).all) : wasm_v128_load(p);
}

typedef struct {
	vec v[2];
} Eight;

/* What rounds a sum with this shift, and adds a bit more */
INLINE vec
round_up(int more, int shift)
{
	return wasm_i32x4_splat((1 << (shift - 1)) + more);
}

/* The canvas, as indices or words */
typedef struct {
	const uint8_t *p;
	int indexed;
} Canvas;
#define PIXEL_BYTES(indexed) ((indexed) ? 1 : 4)
/* 16 bytes, or 32 behind words, follow the last row. */
#define CANVAS(c, w, h) (object(c, sizeof(Canvas)) && PRODUCT(h, w) >= (w) && PRODUCT(h, w) <= 1 << 26 && \
	((c)->indexed ? object((c)->p, PRODUCT(h, w) + 16) : object((c)->p, 4 * PRODUCT(h, w) + 32)))

/* Where the source rows of a line begin, two for each pair */
static void
find_rows(const Planes *p, int line, int count, uint32_t start[MOST_ROWS])
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines && count >= 1 && count <= p->row_pairs)
	needs(PLANES_ROWS(p))
	needs(object(start, sizeof(*start) * MOST_ROWS) && PRODUCT(p->h, p->w) >= p->w)
	writes(whole(start))
	gives(any_entry >= 2 * count || start[any_entry] <= PRODUCT(p->h, p->w) - p->w)
	gives(start[0] <= PRODUCT(p->h, p->w) - p->w)
)
{
	const RowPair *const pairs = p->rows + line_start(line, p->lines, p->row_pairs);
	for (int i = 0; i < 2 * count; i++)
	LOOP(
		writes(i, whole(start))
		keeps(i >= 0 && i <= 2 * count && (any_entry >= i || start[any_entry] <= PRODUCT(p->h, p->w) - p->w))
		keeps(!i || start[0] <= PRODUCT(p->h, p->w) - p->w)
		lessens(2 * count - i)
	)
		start[i] = line_start(between(0, pairs[i >> 1].row[i & 1], p->h - 1), p->h, p->w);
}

/* The sums of four columns: the brightness of two new rows, and V and U of two columns each */
typedef struct {
	vec light[2], tint[2];
} RowSums;

/* Which source rows of a pair count for the first and the second new row: a bit for each of them.
 * SOME_ROWS says that only the pair itself knows. */
enum { SOME_ROWS = 0, UPPER_A = 1, UPPER_B = 2, LOWER_A = 4, LOWER_B = 8 };

/* Add four pixels of two rows. */
INLINE void
add_pair(RowSums *to, const RowPair *k, vec p, vec q, const int counts)
{
	const vec tints = SPLAT32(0x03ff03ff), weight = k->tint;
	const vec a = wasm_v128_and(p, tints), b = wasm_v128_and(q, tints);
	to->tint[0] = wasm_i32x4_add(to->tint[0], wasm_i32x4_dot_i16x8(zip_low16(a, b), weight));
	to->tint[1] = wasm_i32x4_add(to->tint[1], wasm_i32x4_dot_i16x8(zip_high16(a, b), weight));
	IN_ORDER(to->tint[0]);
	IN_ORDER(to->tint[1]);
	p = wasm_u16x8_shr(p, 10);
	q = wasm_u16x8_shr(q, 10);
#define PART(row, i, v) wasm_i32x4_dot_i16x8(v, k->light[row][i])
#define ADD_LIGHT(row, a, b) do { \
	if (counts == SOME_ROWS ? k->any[row] : (counts & ((a) | (b))) == ((a) | (b))) \
		to->light[row] = wasm_i32x4_add(to->light[row], wasm_i32x4_add(PART(row, 0, p), PART(row, 1, q))); \
	else if (counts & (a)) \
		to->light[row] = wasm_i32x4_add(to->light[row], PART(row, 0, p)); \
	else if (counts & (b)) \
		to->light[row] = wasm_i32x4_add(to->light[row], PART(row, 1, q)); \
	IN_ORDER(to->light[row]); \
} while (0)
	ADD_LIGHT(0, UPPER_A, UPPER_B);
	ADD_LIGHT(1, LOWER_A, LOWER_B);
#undef ADD_LIGHT
#undef PART
}

/* Add four pixels of four rows with the same weight: a and b for the first new row, c and d for the second one. */
INLINE void
add_even(RowSums *to, const RowPair k[2], vec a, vec b, vec c, vec d)
{
	const vec tints = SPLAT32(0x03ff03ff), zero = SPLAT32(0), weight = k->tint;
	const vec all = wasm_i16x8_add(wasm_i16x8_add(wasm_v128_and(a, tints), wasm_v128_and(b, tints)),
		wasm_i16x8_add(wasm_v128_and(c, tints), wasm_v128_and(d, tints)));
	const vec upper = wasm_i16x8_add(wasm_u16x8_shr(a, 10), wasm_u16x8_shr(b, 10));
	const vec lower = wasm_i16x8_add(wasm_u16x8_shr(c, 10), wasm_u16x8_shr(d, 10));
	to->light[0] = wasm_i32x4_add(to->light[0], wasm_i32x4_dot_i16x8(upper, k[0].light[0][0]));
	to->light[1] = wasm_i32x4_add(to->light[1], wasm_i32x4_dot_i16x8(lower, k[1].light[1][0]));
	to->tint[0] = wasm_i32x4_add(to->tint[0], wasm_i32x4_dot_i16x8(zip_low16(all, zero), weight));
	to->tint[1] = wasm_i32x4_add(to->tint[1], wasm_i32x4_dot_i16x8(zip_high16(all, zero), weight));
}

RowPair planes_pairs[PLANES_FEW];

/* What is known about the source rows of a line, so that none is multiplied by zero. If a picture
 * becomes about half as high, a line often has four or five: at most the first three count for the
 * upper new row, and the last three for the lower one. EVEN_ROWS: two for each new row, all with the
 * same weight. This is so for exactly half the height. */
typedef enum { ANY_ROWS, TWO_PAIRS, THREE_PAIRS, EVEN_ROWS, FOUR_ROWS, FIVE_ROWS } Shape;
#define SHAPE_PAIRS(shape) ((shape) == ANY_ROWS ? 0 : (shape) == THREE_PAIRS || (shape) == FIVE_ROWS ? 3 : 2)

/* The proof goes through these kinds of lines one after the other. */
#ifndef FOR_SHAPE
#define FOR_SHAPE shape
#endif
/* Add the pixels of all rows below a line to these sums, for four columns from x on. The
 * rows begin at these places, two for each pair. */
/* Proof: any-loads; cases FOR_SHAPE:6 */
INLINE RowSums
add_rows(const Canvas *canvas, int w, int h, int x, const uint32_t start[MOST_ROWS], const RowPair *pairs, int count, int odd, RowSums sums,
	const int indexed, const Shape shape)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && x >= 0 && x < w)
	needs(CANVAS(canvas, w, h) && !indexed == !canvas->indexed && object(start, sizeof(*start) * MOST_ROWS))
	needs(count >= 1 && count <= MOST_ROWS / 2 && shape == FOR_SHAPE && (shape == ANY_ROWS || SHAPE_PAIRS(shape) == count))
	needs(any_entry >= 2 * count || start[any_entry] <= PRODUCT(h, w) - w)
	needs(object(pairs, sizeof(RowPair) * count))
	writes()
)
{
	const uint8_t *const source = canvas->p + PIXEL_BYTES(indexed) * x;
	const int few = SHAPE_PAIRS(FOR_SHAPE), all = few ? few : count;
	const int last = FOR_SHAPE == FIVE_ROWS || (FOR_SHAPE <= THREE_PAIRS && odd) ? all - 1 : all;
	(void) w, (void) h;        /* only for the promise */
#define ROW(i) any_of(&start[i], load_four(source + PIXEL_BYTES(indexed) * start[i], indexed))
#define PAIR(i, counts) add_pair(&sums, &pairs[i], ROW(2 * (i)), (i) == last ? wasm_i32x4_const_splat(0) : ROW(2 * (i) + 1), counts)
	if (FOR_SHAPE == EVEN_ROWS) {
		add_even(&sums, pairs, ROW(0), ROW(1), ROW(2), ROW(3));
		return sums;
	}
	if (FOR_SHAPE == FOUR_ROWS) {
		PAIR(0, UPPER_A | UPPER_B | LOWER_B);
		PAIR(1, UPPER_A | LOWER_A | LOWER_B);
		return sums;
	}
	if (FOR_SHAPE == FIVE_ROWS) {
		PAIR(0, UPPER_A | UPPER_B);
		PAIR(1, UPPER_A | LOWER_A | LOWER_B);
		PAIR(2, LOWER_A);
		return sums;
	}
	if (few) {
		PAIR(0, SOME_ROWS);
		PAIR(1, SOME_ROWS);
		if (few > 2)
			PAIR(2, SOME_ROWS);
		return sums;
	}
	for (int i = 0; i < count; i++)
	COUNTS(i, count, sums)
		PAIR(i, SOME_ROWS);
#undef PAIR
#undef ROW
	return sums;
}

/* Large parts of a screen often have one color. Then the rows below a line have the same sums, whatever their weights are. */
enum { SAME_COLUMNS = 16 };

/* Do all of these rows have one index for the next columns? */
INLINE int
one_index(const uint8_t *canvas, int w, int h, int x, const uint32_t start[MOST_ROWS], int rows)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && x >= 0 && x <= w - SAME_COLUMNS)
	needs(PRODUCT(h, w) >= w && PRODUCT(h, w) <= 1 << 26 && object(canvas, PRODUCT(h, w) + 16))
	needs(rows >= 1 && rows <= MOST_ROWS && object(start, sizeof(*start) * MOST_ROWS))
	needs(any_entry >= rows || start[any_entry] <= PRODUCT(h, w) - w)
	needs(start[0] <= PRODUCT(h, w) - w)
	writes()
)
{
	const vec first = wasm_v128_load8_splat(canvas + start[0] + x);
	vec differs = SPLAT32(0);
	(void) w, (void) h;        /* only for the promise */
	for (int i = 0; i < rows; i++)
	COUNTS(i, rows, differs)
		differs = wasm_v128_or(differs, wasm_v128_xor(any_of(&start[i], wasm_v128_load(canvas + start[i] + x)), first));
	return !wasm_v128_any_true(differs);
}

/* The sums of rows with this color, like those of add_rows() */
INLINE RowSums
add_same(uint32_t word, Below below, RowSums sums)
{
	const vec light = wasm_i32x4_splat((word >> 26) << 6 | (word >> 10 & 63));
	const vec tint = wasm_i32x4_mul(wasm_v128_and(wasm_i64x2_splat((uint64_t) (word >> 16) << 32 | (word & 0xffff)), SPLAT32(1023)), wasm_i32x4_splat(below.tint));
	return (RowSums) {
		{ wasm_i32x4_add(sums.light[0], wasm_i32x4_mul(light, wasm_i32x4_splat(below.light[0]))),
			wasm_i32x4_add(sums.light[1], wasm_i32x4_mul(light, wasm_i32x4_splat(below.light[1]))) },
		{ wasm_i32x4_add(sums.tint[0], tint), wasm_i32x4_add(sums.tint[1], tint) },
	};
}

/* Write the sums of four columns. The next kind of sums begins so far behind them. */
INLINE void
put_sums(int16_t *out, int distance, RowSums sums)
PROMISE(
	needs(distance >= 4 && distance <= MOST_SAMPLES + PLANES_BLOCK && object(out, sizeof(*out) * (3 * distance + 4)))
	writes(bytes(out, sizeof(*out) * (3 * distance + 4)))
)
{
	const vec lights = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(sums.light[0], LIGHT_SHIFT), wasm_i32x4_shr(sums.light[1], LIGHT_SHIFT));
	/* V and U take turns. */
	const vec tints = pick8(wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(sums.tint[0], TINT_SHIFT), wasm_i32x4_shr(sums.tint[1], TINT_SHIFT)),
		2, 3, 6, 7, 10, 11, 14, 15, 0, 1, 4, 5, 8, 9, 12, 13);
	wasm_v128_store64_lane(out, lights, 0);
	wasm_v128_store64_lane(out + distance, lights, 1);
	wasm_v128_store64_lane(out + 2 * distance, tints, 0);
	wasm_v128_store64_lane(out + 3 * distance, tints, 1);
}

/* Weighted sums of pixels of all rows below a line. This goes through the rows
 * for the same four columns, so the sums stay in registers. The pairs of lines with
 * a certain shape are in planes_pairs. */
INLINE void
sum_lines(const Planes *planes, int line, const Canvas *canvas, Window columns, const int indexed, const Shape shape)
PROMISE(
	needs(PLANES_OF(planes) && line >= 0 && line < planes->lines)
	needs(PLANES_ROWS(planes))
	needs(PLANES_SUMS(planes))
	needs(CANVAS(canvas, planes->w, planes->h) && !indexed == !canvas->indexed)
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= planes->w)
	needs(SHAPE_PAIRS(shape) <= planes->row_pairs)
	writes(whole(planes->sums))
)
{
	const Below below = below_line(planes, line);
	const int few = SHAPE_PAIRS(shape), count = few ? few : below.pairs, distance = planes->w + PLANES_BLOCK, w = planes->w, h = planes->h;
	const RowPair *const pairs = few ? planes_pairs : planes->rows + line_start(line, planes->lines, planes->row_pairs);
	uint32_t start[MOST_ROWS];
	find_rows(planes, line, count, start);
	const vec tint = round_up(4 * below.tint / 64, TINT_SHIFT);
	const RowSums zero = {
		{ round_up(16 * below.light[0] / 32, LIGHT_SHIFT), round_up(16 * below.light[1] / 32, LIGHT_SHIFT) }, { tint, tint },
	};
	for (int x = columns.start; x < columns.end; x += 4)
	LOOP(
		writes(x, whole(planes->sums))
		keeps(x >= columns.start && x <= columns.end + 3)
		lessens(columns.end + 3 - x)
	)
	{
		if (indexed && (x - columns.start) % SAME_COLUMNS == 0 && x + SAME_COLUMNS <= columns.end && one_index(canvas->p, w, h, x, start, 2 * count)) {
			const RowSums sums = add_same(planes_palette[canvas->p[start[0] + x]], below, zero);
			for (int i = 0; i < SAME_COLUMNS; i += 4)
			LOOP(
				writes(i, whole(planes->sums))
				keeps(i >= 0 && i <= SAME_COLUMNS && i % 4 == 0)
				lessens(SAME_COLUMNS - i)
			)
				put_sums(planes->sums + x + i, distance, sums);
			x += SAME_COLUMNS - 4;
			continue;
		}
		put_sums(planes->sums + x, distance, add_rows(canvas, w, h, x, start, pairs, count, below.odd, zero, indexed, shape));
	}
}

#define SUMS(name, indexed, shape) \
STEP void \
name(const Planes *p, int line, const Canvas *canvas, Window columns) \
{ \
	sum_lines(p, line, canvas, columns, indexed, shape); \
}
SUMS(sum_two_words, 0, TWO_PAIRS)
SUMS(sum_three_words, 0, THREE_PAIRS)
SUMS(sum_even_word_rows, 0, EVEN_ROWS)
SUMS(sum_four_word_rows, 0, FOUR_ROWS)
SUMS(sum_five_word_rows, 0, FIVE_ROWS)
SUMS(sum_words, 0, ANY_ROWS)
SUMS(sum_two_indices, 1, TWO_PAIRS)
SUMS(sum_three_indices, 1, THREE_PAIRS)
SUMS(sum_even_index_rows, 1, EVEN_ROWS)
SUMS(sum_four_index_rows, 1, FOUR_ROWS)
SUMS(sum_five_index_rows, 1, FIVE_ROWS)
SUMS(sum_indices, 1, ANY_ROWS)

/* The shape of a line with so many pairs, which are in planes_pairs if there are few. The second row of the last one doesn't
 * count if this is odd. */
static Shape
shape_of(int pairs, int odd)
PROMISE(
	needs(pairs >= 1)
	writes()
	gives(SHAPE_PAIRS(returned) == 0 || SHAPE_PAIRS(returned) == pairs)
)
{
	/* The weight of a source row for a new one, and for the colors */
#define LIGHT(row, new) wasm_i16x8_extract_lane(planes_pairs[(row) / 2].light[new][(row) % 2], 0)
#define TINT(row) wasm_i16x8_extract_lane(planes_pairs[(row) / 2].tint, (row) % 2)
	if (pairs == 2 && !odd && !LIGHT(0, 1) && !LIGHT(3, 0)) {
		const int apart = !LIGHT(1, 1) && !LIGHT(2, 0), even = LIGHT(0, 0) == LIGHT(1, 0) && LIGHT(2, 1) == LIGHT(3, 1);
		return apart && even && TINT(0) == TINT(1) && TINT(0) == TINT(2) && TINT(0) == TINT(3) ? EVEN_ROWS : FOUR_ROWS;
	}
	if (pairs == 3 && odd && !LIGHT(0, 1) && !LIGHT(1, 1) && !LIGHT(3, 0) && !LIGHT(4, 0))
		return FIVE_ROWS;
	return pairs == 2 ? TWO_PAIRS : pairs == 3 ? THREE_PAIRS : ANY_ROWS;
#undef LIGHT
#undef TINT
}

/* ---- Sums of columns ---- */

/* The sums of the terms of a unit, which are those from `at` on in a table
 * with `all` of them: two for each of its pixels */
/* Proof: any-loads */
INLINE vec
unit_sums(const int16_t *sums, int w, const Term *units, uint32_t all, uint32_t at, const int terms)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, sizeof(*sums) * (w + PLANES_BLOCK)) && terms >= 1 && terms <= MOST_TERMS)
	needs(all <= 1 << 25 && terms <= all && at <= all - terms && object(units, sizeof(Term) * all))
	needs(UNITS_PLACED(units, all, w))
	writes()
)
{
	const Term *const t = units + at;
	vec v = wasm_i32x4_const_splat(0);
	(void) w, (void) all;      /* only for the promise */
	for (int i = 0; i < terms; i++)
	COUNTS(i, terms, v)
	{
		const vec samples = pick(any_of(t + i, wasm_v128_load(sums + t[i].at)), wasm_v128_load(t[i].pick));
		const vec one = wasm_i32x4_dot_i16x8(samples, wasm_v128_load(t[i].weight));
		v = i ? wasm_i32x4_add(v, one) : one;
	}
	return v;
}

INLINE vec
add_pairs(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The same for the eight pixels of a block. by_four: each unit has a part of four pixels, see Planes. */
INLINE Eight
block_sums(const int16_t *sums, int w, const Term *units, uint32_t all, uint32_t at, const int terms, const int by_four)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, sizeof(*sums) * (w + PLANES_BLOCK)) && terms >= 1 && terms <= MOST_TERMS)
	needs(all <= 1 << 25 && 4 * terms <= all && at <= all - 4 * terms && object(units, sizeof(Term) * all))
	needs(UNITS_PLACED(units, all, w))
	writes()
)
{
#define UNIT(i) unit_sums(sums, w, units, all, at + (i) * terms, terms)
	if (by_four)
		return (Eight) { { wasm_i32x4_add(UNIT(0), UNIT(1)), wasm_i32x4_add(UNIT(2), UNIT(3)) } };
	return (Eight) { { add_pairs(UNIT(0), UNIT(1)), add_pairs(UNIT(2), UNIT(3)) } };
#undef UNIT
}

/* The same if each new pixel has two whole samples */
INLINE Eight
half_sums(const int16_t *sums, int w, int block)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, sizeof(*sums) * (w + PLANES_BLOCK)))
	needs(block >= 0 && block < MOST_BLOCKS && 2 * PLANES_BLOCK * (block + 1) <= w)
	writes()
)
{
	const vec weight = SPLAT16(COLUMNS_MOST / 2);
	const int16_t *const from = sums + 2 * PLANES_BLOCK * block;
	(void) w;                  /* only for the promise */
	return (Eight) { { wasm_i32x4_dot_i16x8(wasm_v128_load(from), weight), wasm_i32x4_dot_i16x8(wasm_v128_load(from + 8), weight) } };
}

/* The nearest whole numbers are in the lowest bytes, because no smaller bits
 * are left in a float of this size. */
INLINE vec
scaled(vec sums, vec scale)
{
	const vec x = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sums), scale), SPLATF((3 << 22) + START));
	return wasm_v128_and(x, SPLAT32(255));
}

/* The distances of bytes */
INLINE vec
distances(vec a, vec b)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a));
}

/* How much larger the sums of two neighbors are than those of the other bytes */
INLINE vec
pairs_away(vec now, vec old)
{
	return wasm_i16x8_sub(wasm_u16x8_extadd_pairwise_u8x16(now), wasm_u16x8_extadd_pairwise_u8x16(old));
}

/* Are the values of a block so close to the old ones that nobody sees a difference? */
INLINE int
looks_same(const Slack *s, vec light, vec old, vec colors, vec before)
{
	const vec over = wasm_u8x16_sub_sat(distances(light, old), wasm_v128_load8_splat(&s->each));
	const vec outside = wasm_v128_load(s->outside), now = wasm_v128_andnot(colors, outside), then = wasm_v128_andnot(before, outside);
	const vec tint = wasm_u8x16_sub_sat(distances(now, then), wasm_v128_load8_splat(&s->color));
	if (wasm_v128_any_true(wasm_v128_or(over, tint)))
		return 0;
	/* Two pixels of a row, and then with those of the other one */
	const vec pairs = pairs_away(light, old), squares = wasm_i16x8_add(pairs, wasm_i64x2_shuffle(pairs, pairs, 1, 0));
	const vec wide = wasm_i16x8_gt(wasm_i16x8_abs(squares), wasm_i16x8_splat(s->step / 2));
	const vec zero = SPLAT32(0), four = wasm_i32x4_extadd_pairwise_i16x8(pairs), tints = wasm_i32x4_extadd_pairwise_i16x8(pairs_away(now, then));
	const vec two = wasm_i32x4_add(wasm_i32x4_shuffle(four, tints, 0, 1, 4, 5), wasm_i32x4_shuffle(four, zero, 2, 3, 4, 4));
	const vec sums = wasm_i32x4_add(two, wasm_i32x4_shuffle(two, zero, 1, 4, 4, 4));
	/* Four pixels of a row, and two above each other: they would be a line, see has_line() in shrink.c */
	const vec columns = wasm_i16x8_sub(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(light), wasm_u16x8_extend_high_u8x16(light)), wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(old), wasm_u16x8_extend_high_u8x16(old)));
	const vec lines = wasm_v128_or(wasm_i32x4_gt(wasm_i32x4_abs(four), wasm_i32x4_splat(s->sums[0])), wasm_i16x8_gt(wasm_i16x8_abs(columns), wasm_i16x8_splat(s->sums[0])));
	return !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(wide, lines), wasm_i32x4_lt(wasm_v128_load(s->sums), wasm_i32x4_abs(sums))));
}

/* Store the values of a block: two rows of brightness, and four values of U
 * and of V. `at` is where its line begins in a quarter of the brightness.
 * Both rows go into the same square of the mask. Save their common
 * marks in the first byte. For the neighboring squares, use only the
 * changes of color rounded to the nearest 8. Video colors are from
 * 16 to 240, so adding 4 keeps each of them in its byte. A block that looks the same keeps its old
 * values, and has no marks. */
INLINE unsigned
put_values(const Planes *p, uint32_t at, int block, vec both, vec uv)
PROMISE(
	needs(PLANES_OF(p) && p->stride / 2 <= p->quarter && at <= p->quarter - p->stride / 2 && block >= 0 && block < p->blocks)
	needs(PLANES_OUT(p))
	writes(whole(p->y))
)
{
	const int stride = p->stride;
	const uint32_t quarter = p->quarter;
	uint8_t *const y = p->y + 4 * at + PLANES_BLOCK * block;
	uint8_t *const u = p->y + 4 * quarter + at + PLANES_BLOCK / 2 * block, *const v = u + quarter;
	const vec old = wasm_v128_load64_lane(y + stride, wasm_v128_load64_zero(y), 1);
	const vec then = wasm_v128_load32_lane(v, wasm_v128_load32_zero(u), 1);
	const Slack *const s = block == p->out_w / PLANES_BLOCK ? &p->partial : &p->slack;
	if (looks_same(s, both, old, uv, then))
		return 0;
	const vec light = wasm_v128_xor(both, old);
	const vec bias = wasm_i8x16_splat(4);
	const vec color = wasm_v128_xor(wasm_i8x16_add(uv, bias), wasm_i8x16_add(then, bias));
	const vec rows = wasm_v128_or(light, wasm_i64x2_shuffle(light, light, 1, 0));
	const vec both_rows = wasm_i64x2_shuffle(rows, wasm_i64x2_splat(0), 0, 2);
	const vec tint = wasm_v128_or(color, wasm_i32x4_shuffle(color, color, 1, 0, 1, 0));
	const vec columns = pick8(tint, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3);
	const vec changes = wasm_v128_and(wasm_v128_or(both_rows, columns), wasm_i64x2_const(-1, 0xf8f8f8f8f8f8f8f8ULL));
	wasm_v128_store64_lane(y, both, 0);
	wasm_v128_store64_lane(y + stride, both, 1);
	wasm_v128_store32_lane(u, uv, 0);
	wasm_v128_store32_lane(v, uv, 1);
	return wasm_i8x16_bitmask(wasm_i8x16_ne(changes, wasm_i8x16_splat(0)));
}

/* The marks of a line: a byte for each block, first those of the pixels
 * themselves, and two more for each word from there on those of their neighbors */
INLINE uint8_t *
line_marks(const Planes *p, int line)
{
	return (uint8_t *) (p->marks + lines_start(2 * line, 2, 2 * p->lines, MARK_WORDS(p->out_w)));
}

/* The promise of a function which writes these blocks of a line */
#define WRITES_BLOCKS(p, line, from, to) \
	needs(PLANES_OF(p) && (line) >= 0 && (line) < (p)->lines && (from) >= 0 && (from) < (to) && (to) <= (p)->blocks) \
	needs(PLANES_OUT(p)) \
	writes(whole((p)->y), whole((p)->marks))

/* How new pixels share the terms of columns, see Planes. HALVED needs none, but only complete blocks. */
typedef enum { BY_TWO, BY_FOUR, HALVED } Columns;

INLINE void
reduce_columns(const Planes *p, int line, int from, int to, const int terms, const Columns kind)
PROMISE(
	WRITES_BLOCKS(p, line, from, to)
	needs(PLANES_ROWS(p) && terms == p->terms && (kind != HALVED || (p->w == 2 * p->out_w && to <= p->out_w / PLANES_BLOCK)))
	needs(PLANES_UNITS(p))
	needs(PLANES_SUMS(p))
)
{
	const Below below = below_line(p, line);
	const int w = p->w, distance = w + PLANES_BLOCK, units = BLOCK_UNITS * p->blocks, words = MARK_WORDS(p->out_w);
	const int16_t *const a = p->sums, *const b = a + distance, *const u = b + distance, *const v = u + distance;
	const Term *const table = p->units;
	const uint32_t all = product(units, terms), at = line_start(line, p->lines, p->stride / 2);
	const vec light0 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below.light[0]));
	const vec light1 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below.light[1]));
	/* Two columns share a color. */
	const vec tint = wasm_f32x4_splat((1 << TINT_SHIFT) / (4 * 2 * p->across * below.tint));
	uint8_t *const marks = line_marks(p, line);
	for (int block = from; block < to; block++)
	COUNTS(block, to, whole(p->y), whole(p->marks))
	{
		const uint32_t t = lines_start(BLOCK_UNITS * block, BLOCK_UNITS, units, terms);
#define SUMS_OF(row) (kind == HALVED ? half_sums(row, w, block) : block_sums(row, w, table, all, t, terms, kind == BY_FOUR))
		const Eight upper = SUMS_OF(a), lower = SUMS_OF(b);
		const vec y0 = scaled(upper.v[0], light0), y1 = scaled(upper.v[1], light0);
		const vec z0 = scaled(lower.v[0], light1), z1 = scaled(lower.v[1], light1);
		const Eight us = SUMS_OF(u), vs = SUMS_OF(v);
#undef SUMS_OF
		const vec colors = wasm_i16x8_narrow_i32x4(scaled(add_pairs(us.v[0], us.v[1]), tint), scaled(add_pairs(vs.v[0], vs.v[1]), tint));
		const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(y0, y1), wasm_i16x8_narrow_i32x4(z0, z1));
		const unsigned changed = put_values(p, at, block, both, wasm_u8x16_narrow_i16x8(colors, colors));
		marks[block] = changed;
		marks[2 * words + block] = changed >> 8;
	}
}

STEP void
reduce_near_columns(const Planes *p, int line, int from, int to)
{
	reduce_columns(p, line, from, to, 1, BY_TWO);
}

STEP void
reduce_fours(const Planes *p, int line, int from, int to)
{
	reduce_columns(p, line, from, to, 1, BY_FOUR);
}

STEP void
reduce_halves(const Planes *p, int line, int from, int to)
{
	reduce_columns(p, line, from, to, 1, HALVED);
}

STEP void
reduce_far_columns(const Planes *p, int line, int from, int to)
{
	reduce_columns(p, line, from, to, p->terms, BY_TWO);
}

/* ---- Without a reduction ---- */

/* The brightness of four pixels */
INLINE vec
light_of(vec words)
{
	return wasm_i32x4_dot_i16x8(wasm_u16x8_shr(words, 10), PAIR16(1, 64));
}

/* Are these two rows of eight indices all the same? */
INLINE int
one_color(const uint8_t *a, const uint8_t *b)
{
	const vec v = wasm_v128_load64_lane(b, wasm_v128_load64_zero(a), 1);
	return wasm_i8x16_all_true(wasm_i8x16_eq(v, wasm_v128_load8_splat(a)));
}

/* Two rows of a block, from these pixels */
INLINE unsigned
copy_block(const Planes *p, uint32_t at, int block, const uint8_t *a, const uint8_t *b, const int indexed)
{
	const vec tints = SPLAT32(0x03ff03ff), round = SPLAT16(16 * START + 8);
	vec first[2], second[2];
	/* Many pictures without a reduction have large areas with a single color. */
	if (indexed && one_color(a, b))
		first[0] = first[1] = second[0] = second[1] = wasm_v128_load32_splat(&planes_palette[*a]);
	else {
		const int half = PIXEL_BYTES(indexed) * PLANES_BLOCK / 2;
		first[0] = load_four(a, indexed);
		first[1] = load_four(a + half, indexed);
		second[0] = load_four(b, indexed);
		second[1] = load_four(b + half, indexed);
	}
	const vec t0 = wasm_i16x8_add(wasm_v128_and(first[0], tints), wasm_v128_and(second[0], tints));
	const vec t1 = wasm_i16x8_add(wasm_v128_and(first[1], tints), wasm_v128_and(second[1], tints));
	const vec low = wasm_i16x8_narrow_i32x4(light_of(first[0]), light_of(first[1]));
	const vec high = wasm_i16x8_narrow_i32x4(light_of(second[0]), light_of(second[1]));
	const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_shr(wasm_i16x8_add(low, round), 4), wasm_i16x8_shr(wasm_i16x8_add(high, round), 4));
	/* V and U take turns. */
	const vec sums = wasm_i16x8_add(wasm_i32x4_shuffle(t0, t1, 0, 2, 4, 6), wasm_i32x4_shuffle(t0, t1, 1, 3, 5, 7));
	return put_values(p, at, block, both,
		pick8(wasm_i16x8_shr(wasm_i16x8_add(sums, round), 4), 2, 6, 10, 14, 0, 4, 8, 12, -1, -1, -1, -1, -1, -1, -1, -1));
}

/* These last pixels of a row. The last one is repeated up to the end of the
 * block. */
static void
last_pixels(uint32_t out[PLANES_BLOCK], const uint8_t *from, int size, int count)
PROMISE(
	needs((size == 1 || size == 4) && count >= 1 && count < PLANES_BLOCK)
	needs(object(out, 4 * PLANES_BLOCK) && object(from, size * count))
	writes(whole(out))
)
{
	for (int i = 0; i < PLANES_BLOCK; i++)
	COUNTS(i, PLANES_BLOCK, whole(out))
	{
		const int at = i < count ? i : count - 1;
		if (size == 1)
			((uint8_t *) out)[i] = from[at];
		else
			out[i] = ((const uint32_t *) from)[at];
	}
}

/* Proof: any-loads */
INLINE void
copy_pixels(const Planes *p, const Canvas *canvas, int line, int from, int to, const int indexed)
PROMISE(
	WRITES_BLOCKS(p, line, from, to)
	needs(p->copies && CANVAS(canvas, p->w, p->h) && !indexed == !canvas->indexed)
)
{
	/* The row behind an odd height is the last one again. */
	const int w = p->w, h = p->h, y = 2 * line, size = PIXEL_BYTES(indexed), words = MARK_WORDS(p->out_w);
	const uint8_t *const a = canvas->p + size * line_start(y, h, w);
	const uint8_t *const b = canvas->p + size * line_start(y + 1 < h ? y + 1 : y, h, w);
	const uint32_t at = line_start(line, p->lines, p->stride / 2);
	uint8_t *const marks = line_marks(p, line);
	const int complete = w / PLANES_BLOCK, end = to < complete ? to : complete;
	for (int block = from; block < end; block++)
	COUNTS(block, end, whole(p->y), whole(p->marks))
	{
		const int x = size * PLANES_BLOCK * block;
		const unsigned changed = copy_block(p, at, block, a + x, b + x, indexed);
		marks[block] = changed;
		marks[2 * words + block] = changed >> 8;
	}
	if (to > complete) {
		uint32_t first[PLANES_BLOCK], second[PLANES_BLOCK];
		const int x = size * PLANES_BLOCK * complete;
		last_pixels(first, a + x, size, w % PLANES_BLOCK);
		last_pixels(second, b + x, size, w % PLANES_BLOCK);
		const unsigned changed = copy_block(p, at, complete, (const uint8_t *) first, (const uint8_t *) second, indexed);
		marks[complete] = changed;
		marks[2 * words + complete] = changed >> 8;
	}
}

STEP void
copy_indices(const Planes *p, const Canvas *canvas, int line, int from, int to)
{
	copy_pixels(p, canvas, line, from, to, 1);
}

STEP void
copy_words(const Planes *p, const Canvas *canvas, int line, int from, int to)
{
	copy_pixels(p, canvas, line, from, to, 0);
}

/* ---- Tables ---- */

#define AXIS_OF(a) (object(a, sizeof(Areas)) && AREAS(*(a)) && (a)->src <= MOST_SAMPLES)

/* The next sample of a new pixel, and the sum of the weights before it. The weights of columns are exact, so each of its samples has one. */
typedef struct {
	int next, end, sum;
} Column;
#define SAMPLES_LEFT(c) ((c).next < (c).end)
#define COLUMN(c, a) ((c)->next >= 0 && (c)->next <= (c)->end && (c)->end <= (a)->src && (c)->sum >= 0 && (c)->sum <= (a)->most)

/* Move samples of new pixel i to so many lanes of a term from `lane` on, if they are among its eight. */
static void
take_samples(const Areas *a, int i, Column *c, Term *t, int lane, int most)
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i < a->dst && object(c, sizeof(*c)) && COLUMN(c, a))
	needs(object(t, sizeof(*t)) && t->at >= 0 && t->at <= MOST_SAMPLES + FOURS_APART && lane >= 0 && most >= 1 && lane <= 8 - most)
	writes(c->next, c->sum, bytes(t->pick, sizeof(t->pick)), bytes(t->weight, sizeof(t->weight)))
	gives(COLUMN(c, a) && c->next >= before(c->next))
	gives(before(c->next) >= c->end || before(c->next) >= t->at + 8 || c->next > before(c->next))
)
{
	uint8_t *const pick = t->pick + 2 * lane;
	int16_t *const weight = t->weight + lane;
	for (int n = 0; c->next < c->end && c->next < t->at + 8 && n < most; c->next++)
	LOOP(
		writes(n, c->next, c->sum, bytes(t->pick, sizeof(t->pick)), bytes(t->weight, sizeof(t->weight)))
		keeps(n >= 0 && n <= most && COLUMN(c, a) && c->next >= entered(c->next) && (n == 0 || c->next > entered(c->next)))
		lessens(c->end - c->next)
	)
	{
		const int k = areas_weight(a, i, c->next, c->sum);
		c->sum += k;
		pick[2 * n] = 2 * (c->next - t->at);
		pick[2 * n + 1] = 2 * (c->next - t->at) + 1;
		weight[n++] = k;
	}
}

static Column
column_of(const Areas *a, int i)
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i < a->dst)
	writes()
	gives(COLUMN(&returned, a) && returned.next < returned.end)
)
{
	const Window samples = areas_window(a, i);
	return (Column) { samples.start, samples.end, 0 };
}

/* The terms of new pixels i and i + 1, and their number. Behind the last new
 * pixel, this is that one again. */
static int
unit_terms(const Areas *a, int i, Term *out, int most)
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i <= MOST_SAMPLES)
	needs(out == NULL || (most >= 1 && most <= MOST_TERMS && object(out, sizeof(Term) * most)))
	writes(IF_ANY(out))
	gives(returned >= 0 && returned <= 2 * MOST_SAMPLES)
)
{
	const int last = a->dst - 1, first = i < last ? i : last, second = i + 1 < last ? i + 1 : last;
	Column c = column_of(a, first), d = column_of(a, second);
	int n = 0;
	for (;; n++)
	LOOP(
		writes(n, c, d; IF_ANY(out))
		keeps(COLUMN(&c, a) && COLUMN(&d, a) && n >= 0 && n <= c.next + d.next)
		lessens(2 * MOST_SAMPLES - c.next - d.next)
	)
	{
		const int one = SAMPLES_LEFT(c), other = SAMPLES_LEFT(d);
		if (!one && !other)
			break;
		Term t = { .at = !one ? d.next : !other || c.next < d.next ? c.next : d.next };
		memset(t.pick, 0x80, sizeof(t.pick));
		take_samples(a, first, &c, &t, 0, 4);
		take_samples(a, second, &d, &t, 4, 4);
		if (out && n < most)
			out[n] = t;
	}
	return n;
}

/* Two terms for new pixels i to i + 3, with up to two samples of each pixel in each of them. Returns the place behind the
 * last sample, or 0 if there isn't room for all of them. There is for reductions to at least 4/9. */
static int
four_terms(const Areas *a, int i, Term out[2])
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i <= MOST_SAMPLES && object(out, 2 * sizeof(Term)))
	writes(bytes(out, 2 * sizeof(Term)))
	gives(returned >= 0 && returned <= a->src)
)
{
	int behind = 0;
	memset(out, 0, 2 * sizeof(*out));
	memset(out[0].pick, 0x80, sizeof(out[0].pick));
	memset(out[1].pick, 0x80, sizeof(out[1].pick));
	for (int k = 0; k < 4; k++)
	LOOP(
		writes(k, behind, bytes(out, 2 * sizeof(Term)))
		keeps(k >= 0 && k <= 4 && behind >= 0 && behind <= a->src && (k == 0 || (out[0].at >= 0 && out[0].at <= MOST_SAMPLES && out[1].at == out[0].at + FOURS_APART)))
		lessens(4 - k)
	)
	{
		const int pixel = between(0, i + k, a->dst - 1);
		Column c = column_of(a, pixel);
		if (k == 0) {
			out[0].at = c.next;
			out[1].at = c.next + FOURS_APART;
		}
		take_samples(a, pixel, &c, &out[0], 2 * k, 2);
		if (SAMPLES_LEFT(c) && c.next < out[1].at)
			return 0;
		take_samples(a, pixel, &c, &out[1], 2 * k, 2);
		behind = c.next;
		if (SAMPLES_LEFT(c))
			return 0;
	}
	return behind;
}

/* The most terms of a unit */
static int
most_terms(const Areas *a, int units)
PROMISE(
	needs(AXIS_OF(a) && units >= 1 && units <= BLOCK_UNITS * MOST_BLOCKS)
	writes()
	gives(returned >= 1 && returned <= MOST_TERMS)
)
{
	int most = 1;
	for (int i = 0; i < units; i++)
	LOOP(writes(i, most) keeps(i >= 0 && i <= units && most >= 1 && most <= 2 * MOST_SAMPLES) lessens(units - i))
		most = larger(most, unit_terms(a, 2 * i, NULL, 0));
	return between(1, most, MOST_TERMS);
}

static void
limit_units(Term *units, uint32_t all, int w)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && all <= 1 << 25 && object(units, sizeof(Term) * all))
	writes(whole(units))
	gives(UNITS_PLACED(units, all, w))
)
{
	WIDE_LOOP
	for (uint32_t i = 0; i < all; i++)
	LOOP(writes(i, whole(units)) keeps(i <= all && UNITS_PLACED(units, i, w)) lessens(all - i))
		/* All of them are below w. This is what makes sure of it. */
		units[i].at = between(0, units[i].at, w);
}

static void
make_units(const Areas *a, int blocks, int terms, Term *units, Window *spans)
PROMISE(
	needs(AXIS_OF(a) && blocks >= 1 && blocks <= MOST_BLOCKS && terms >= 1 && terms <= MOST_TERMS)
	needs(ALL_TERMS(blocks, terms) <= 1 << 25 && object(units, sizeof(Term) * ALL_TERMS(blocks, terms)))
	needs(object(spans, sizeof(Window) * blocks))
	writes(whole(units), whole(spans))
	gives(UNITS_PLACED(units, ALL_TERMS(blocks, terms), a->src))
)
{
	const int count = BLOCK_UNITS * blocks;
	const uint32_t all = product(count, terms);
	memset(units, 0, sizeof(*units) * all);
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(units), whole(spans))
	{
		Term *const at = units + line_start(i, count, terms);
		const int n = between(1, unit_terms(a, 2 * i, at, terms), terms);
		Window *const span = &spans[i / BLOCK_UNITS];
		if (i % BLOCK_UNITS == 0)
			*span = (Window) { at[0].at, 0 };
		/* The proofs don't know that these are samples. */
		span->end = larger(span->end, between(0, at[n - 1].at, a->src - 1) + 8);
	}
	limit_units(units, all, a->src);
}

/* The same with a pair of terms for each four pixels, if a unit has a single one. Returns 0 if that isn't possible. */
static int
make_fours(const Areas *a, int blocks, Term *units, Window *spans)
PROMISE(
	needs(AXIS_OF(a) && blocks >= 1 && blocks <= MOST_BLOCKS)
	needs(ALL_TERMS(blocks, 1) <= 1 << 25 && object(units, sizeof(Term) * ALL_TERMS(blocks, 1)))
	needs(object(spans, sizeof(Window) * blocks))
	writes(whole(units), whole(spans))
	gives(!returned || UNITS_PLACED(units, ALL_TERMS(blocks, 1), a->src))
)
{
	const int count = BLOCK_UNITS * blocks;
	const uint32_t all = product(count, 1);
	for (int i = 0; i < 2 * blocks; i++)
	COUNTS(i, 2 * blocks, whole(units), whole(spans))
	{
		Term pair[2];
		const int behind = four_terms(a, 4 * i, pair);
		if (!behind)
			return 0;
		Term *const at = units + lines_start(2 * i, 2, count, 1);
		at[0] = pair[0];
		at[1] = pair[1];
		if (i % 2 == 0)
			spans[i / 2].start = pair[0].at;
		spans[i / 2].end = behind;
	}
	limit_units(units, all, a->src);
	return 1;
}

/* The source rows of two new ones, and their weights. These are less than 256
 * because of ROWS_MOST. */
typedef struct {
	int row;
	uint8_t weight[2];
} RowWeight;
typedef struct {
	RowWeight list[MOST_ROWS];
	int count;
	int tint;                  /* the sum of the weights of a new row for the colors */
} RowWeights;
#define ROW_WEIGHTS(r) (object(r, sizeof(RowWeights)) && (r)->count >= 0 && (r)->count <= MOST_ROWS && (r)->tint >= 1 && (r)->tint <= TINT_SUM / 2)

/* Add the source rows of new row y, which is the first or the second one.
 * Those of the row before come first. */
static void
add_new_row(const Areas *a, int y, int second, RowWeights *out)
PROMISE(
	needs(AXIS_OF(a) && y >= 0 && y < a->dst && (second == 0 || second == 1) && ROW_WEIGHTS(out))
	writes(out->count, bytes(out->list, sizeof(out->list)))
	gives(out->count >= 0 && out->count <= MOST_ROWS)
)
{
	const Window window = areas_window(a, y);
	int sum = 0;
	for (int row = window.start; row < window.end; row++)
	LOOP(
		writes(row, sum, out->count, bytes(out->list, sizeof(out->list)))
		keeps(row >= window.start && row <= window.end && sum >= 0 && sum <= a->most && out->count >= 0 && out->count <= MOST_ROWS)
		lessens(window.end - row)
	)
	{
		const int k = areas_weight(a, y, row, sum);
		if (!k)
			continue;
		sum += k;
		if (out->count && out->list[out->count - 1].row == row)
			out->list[out->count - 1].weight[second] = k;
		else if (out->count < MOST_ROWS) {
			out->list[out->count] = (RowWeight) { .row = row };
			out->list[out->count++].weight[second] = k;
		}
	}
}

/* The source rows of a line. Behind the last new row, this is that one
 * again. */
static void
weigh_line(const Areas *a, int line, RowWeights *r)
PROMISE(
	needs(AXIS_OF(a) && line >= 0 && line <= (a->dst - 1) / 2 && object(r, sizeof(*r)))
	writes(*r)
	gives(r->count >= 0 && r->count <= MOST_ROWS && r->tint >= 1 && r->tint <= TINT_SUM / 2)
)
{
	const int y = 2 * line;
	r->count = 0;
	r->tint = TINT_SUM / 2;
	add_new_row(a, y, 0, r);
	if (y + 1 < a->dst)
		add_new_row(a, y + 1, 1, r);
	else {
		/* The source rows count twice. */
		r->tint /= 2;
		WIDE_LOOP
		for (int i = 0; i < r->count; i++)
		COUNTS(i, r->count, bytes(r->list, sizeof(r->list)))
			r->list[i].weight[1] = r->list[i].weight[0];
	}
}

/* The weight of a source row for the colors. It is never limited. */
static int
tint_weight(RowWeight r, const int light[2], int sum)
PROMISE(
	needs(object(light, 2 * sizeof(int)) && light[0] >= 0 && light[0] <= 1 << 16 && light[1] >= 0 && light[1] <= 1 << 16)
	needs(sum >= 1 && sum <= TINT_SUM / 2)
	writes()
	gives(returned >= 0 && returned <= INT16_MAX)
)
{
	const int a = larger(1, light[0]), b = larger(1, light[1]);
	return between(0, (r.weight[0] * sum + a / 2) / a + (r.weight[1] * sum + b / 2) / b, INT16_MAX);
}

/* Pair the rows for sum_lines(). There is room for so many pairs. */
static void
pair_rows(const RowWeights *r, Below *below, RowPair *out, int room)
PROMISE(
	needs(ROW_WEIGHTS(r) && object(below, sizeof(*below)) && room >= 1 && room <= MOST_ROWS / 2 && object(out, sizeof(*out) * room))
	writes(*below, bytes(out, sizeof(*out) * room))
)
{
	const int count = between(0, r->count, 2 * room);
	int light[2] = { 0 }, tints = 0;
	WIDE_LOOP
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(light))
		keeps(i >= 0 && i <= count && light[0] >= 0 && light[0] <= 255 * i && light[1] >= 0 && light[1] <= 255 * i)
		lessens(count - i)
	)
	{
		light[0] += r->list[i].weight[0];
		light[1] += r->list[i].weight[1];
	}
	for (int i = 0; i < count; i += 2)
	LOOP(
		writes(i, tints, bytes(out, sizeof(*out) * room))
		keeps(i >= 0 && i % 2 == 0 && i <= count + 1 && tints >= 0 && tints <= i << 15)
		lessens(count + 1 - i)
	)
	{
		const RowWeight a = r->list[i], b = i + 1 < count ? r->list[i + 1] : (RowWeight) { .row = a.row };
#define LIGHT(one, k) wasm_i32x4_splat((one).weight[k] | (one).weight[k] * 64 << 16)
		const int tint[2] = { tint_weight(a, light, r->tint), tint_weight(b, light, r->tint) };
		tints += tint[0] + tint[1];
		out[i / 2] = (RowPair) {
			.light = { { LIGHT(a, 0), LIGHT(b, 0) }, { LIGHT(a, 1), LIGHT(b, 1) } },
			.tint = wasm_i32x4_splat(tint[0] | (uint32_t) tint[1] << 16),
			.row = { a.row, b.row },
			.any = { a.weight[0] | b.weight[0], a.weight[1] | b.weight[1] },
		};
	}
	*below = (Below) { (count + 1) / 2, count % 2, { light[0], light[1] }, tints };
}

/* The most pairs of a line */
static int
most_row_pairs(const Areas *a)
PROMISE(needs(AXIS_OF(a)) writes() gives(returned >= 1 && returned <= MOST_ROWS / 2))
{
	const int lines = (a->dst + 1) / 2;
	int most = 1;
	RowWeights r;
	for (int i = 0; i < lines; i++)
	LOOP(writes(i, most, r) keeps(i >= 0 && i <= lines && most >= 1 && most <= MOST_ROWS / 2) lessens(lines - i))
	{
		weigh_line(a, i, &r);
		most = larger(most, (r.count + 1) / 2);
	}
	return most;
}

static void
make_rows(const Areas *a, int row_pairs, Below *below, RowPair *rows)
PROMISE(
	needs(AXIS_OF(a) && row_pairs >= 1 && row_pairs <= MOST_ROWS / 2 && PRODUCT((a->dst + 1) / 2, row_pairs) <= 1 << 23)
	needs(object(below, sizeof(Below) * ((a->dst + 1) / 2)) && object(rows, sizeof(RowPair) * PRODUCT((a->dst + 1) / 2, row_pairs)))
	writes(whole(below), whole(rows))
)
{
	const int lines = (a->dst + 1) / 2;
	RowWeights r;
	memset(rows, 0, sizeof(*rows) * product(lines, row_pairs));
	for (int i = 0; i < lines; i++)
	COUNTS(i, lines, r, whole(below), whole(rows))
	{
		weigh_line(a, i, &r);
		pair_rows(&r, &below[i], rows + line_start(i, lines, row_pairs), row_pairs);
	}
}

Planes *
planes_new(int w, int h, int out_w, int out_h)
{
	if (larger(w, h) > MOST_SAMPLES || !resizable(w, h, out_w, out_h, 1, 0, 0))
		return NULL;
	const int blocks = (out_w + PLANES_BLOCK - 1) / PLANES_BLOCK, lines = (out_h + 1) / 2, stride = 16 * MARK_WORDS(out_w);
	const uint32_t quarter = product(lines, stride / 2);
	Planes *const p = calloc(1, planned_first(sizeof(*p)));
	if (!p)
		return NULL;
	*p = (Planes) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .copies = w == out_w && h == out_h,
		.blocks = blocks, .lines = lines, .stride = stride, .quarter = quarter };
	p->y = calloc(quarter, planned_first(6));
	p->marks = calloc(product(2 * lines, MARK_WORDS(out_w)) + MARKS_BEHIND, planned_first(sizeof(*p->marks)));
	if (!p->y || !p->marks) {
		planes_free(p);
		return NULL;
	}
	if (p->copies)
		return p;
	const Areas x = areas_axis(w, out_w, COLUMNS_MOST), y = areas_axis(h, out_h, ROWS_MOST);
	p->across = areas_sum(&x);
	p->row_pairs = most_row_pairs(&y);
	p->terms = most_terms(&x, BLOCK_UNITS * blocks);
	p->below = calloc(lines, planned_first(sizeof(*p->below)));
	p->rows = aligned_alloc(16, planned_first(sizeof(*p->rows) * product(lines, p->row_pairs)));
	p->units = aligned_alloc(16, planned_first(sizeof(*p->units) * product(BLOCK_UNITS * blocks, p->terms)));
	p->spans = calloc(blocks, planned_first(sizeof(*p->spans)));
	p->sums = calloc(w + PLANES_BLOCK, planned_first(4 * sizeof(*p->sums)));
	if (!p->below || !p->rows || !p->units || !p->spans || !p->sums) {
		planes_free(p);
		return NULL;
	}
	make_rows(&y, p->row_pairs, p->below, p->rows);
	p->by_four = p->terms == 1 && make_fours(&x, blocks, p->units, p->spans);
	if (!p->by_four)
		make_units(&x, blocks, p->terms, p->units, p->spans);
	return p;
}

void
planes_slack(Planes *p, int step)
{
	p->slack = slack_of(step, 4);
	p->partial = slack_of(step, (p->out_w % PLANES_BLOCK + 1) / 2);
}

void
planes_show(Planes *p, const uint32_t *shown, const uint32_t *wanted)
{
	const int w = p->out_w, h = p->out_h, half = p->stride / 2;
	for (int y = 0; y < h; y += 2)
	LOOP(writes(y, whole(p->y)) keeps(y >= 0 && y <= h + 1 && y % 2 == 0) lessens(h + 1 - y))
	{
		const uint32_t row = line_start(y, h, w), below = y + 1 < h ? row + w : row, at_line = line_start(y / 2, p->lines, half);
		uint8_t *const light = p->y + 4 * at_line, *const u = p->y + 4 * p->quarter + at_line;
		if (y + 1 < h)
			inside(y, 2, h, w);
		for (int x = 0; x < w; x += 2)
		LOOP(writes(x, whole(p->y)) keeps(x >= 0 && x <= w + 1 && x % 2 == 0) lessens(w + 1 - x))
		{
			const int right = x + 1 < w ? x + 1 : x;
			const uint32_t at[4] = { row + x, row + right, below + x, below + right };
			unsigned differs = 0, sums[2] = { 0 };
			for (int i = 0; i < 4; i++)
			COUNTS(i, 4, differs)
				differs |= shown[at[i]] ^ wanted[at[i]];
			if (!differs)
				continue;
			uint8_t *const next = below > row ? light + p->stride : light, *const place[4] = { light + x, light + right, next + x, next + right };
			for (int i = 0; i < 4; i++)
			COUNTS(i, 4, whole(sums), whole(p->y))
			{
				const uint32_t word = video_color(shown[at[i]]);
				if (shown[at[i]] != wanted[at[i]])
					*place[i] = 16 + (((word >> 26) << 6 | (word >> 10 & 63)) + 8) / 16;
				sums[0] += word >> 16 & 1023;
				sums[1] += word & 1023;
			}
			u[x / 2] = 16 + (sums[0] + 8) / 16;
			u[p->quarter + x / 2] = 16 + (sums[1] + 8) / 16;
		}
	}
}

void
planes_free(Planes *p)
{
	if (!p)
		return;
	free(p->y);
	free(p->marks);
	free(p->below);
	free(p->rows);
	free(p->units);
	free(p->spans);
	free(p->sums);
	free(p);
}

/* ---- Updates ---- */

/* A bit for each byte of the marks of a line */
enum { MARK_BITS = MOST_BLOCKS / 64 };

static void
find_marks(const uint8_t eights[MOST_BLOCKS], int end, uint64_t bits[MARK_BITS])
PROMISE(
	needs(object(eights, MOST_BLOCKS) && end >= 0 && end <= MOST_BLOCKS && object(bits, 8 * MARK_BITS))
	writes(whole(bits))
)
{
	const vec zero = wasm_i32x4_const_splat(0);
#define NONE(k) (uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(eights + 64 * i + 16 * (k)), zero)) << 16 * (k)
	for (int i = 0; 64 * i < end; i++)
	LOOP(writes(i, whole(bits)) keeps(i >= 0 && i <= MARK_BITS) lessens(MARK_BITS - i))
		bits[i] = ~(NONE(0) | NONE(1) | NONE(2) | NONE(3));
#undef NONE
}

/* The first bit from `from` on that is one, or zero if all of them are flipped */
static int
next_bit(const uint64_t bits[MARK_BITS], uint64_t flipped, int from, int end)
PROMISE(
	needs(object(bits, 8 * MARK_BITS) && from >= 0 && from <= end && end <= MOST_BLOCKS)
	writes()
	gives(returned >= from && returned <= end)
)
{
	uint64_t before = (1ull << from % 64) - 1;
	for (int i = from / 64; 64 * i < end; i++)
	LOOP(writes(i, before) keeps(i >= 0 && i <= MARK_BITS) lessens(MARK_BITS - i))
	{
		const uint64_t left = (bits[i] ^ flipped) & ~before;
		if (left)
			return between(from, 64 * i + __builtin_ctzll(left), end);
		before = 0;
	}
	return end;
}

/* Blocks from start to end */
enum { MOST_RUNS = MOST_BLOCKS / 2 + 1 };

/* Find the blocks above changed pixels. Returns the number of runs. */
static int
find_blocks(const Planes *p, const uint8_t eights[MOST_BLOCKS], int start, int end, Window out[MOST_RUNS])
PROMISE(
	needs(PLANES_OF(p) && object(eights, MOST_BLOCKS) && start >= 0 && start <= end && end <= (p->w + 7) / 8)
	needs(object(out, sizeof(*out) * MOST_RUNS))
	writes(whole(out))
	gives(returned >= 0 && returned <= MOST_RUNS)
)
{
	/* i * scale / 2^32 has the same whole part as i * out_w / w, because i * w is less than
	 * 2^32. Divisions take long, and there are many runs. */
	const uint64_t scale = ((uint64_t) p->out_w << 32) / p->w + 1;
	uint64_t bits[MARK_BITS];
	int count = 0, done = 0;
	find_marks(eights, end, bits);
	for (int i = start; count < MOST_RUNS && (i = next_bit(bits, 0, i, end)) < end;)
	LOOP(
		writes(i, count, done, whole(out))
		keeps(i >= 0 && i <= end && count >= 0 && count <= MOST_RUNS && done >= 0 && done <= p->blocks)
		lessens(end - i)
	)
	{
		const int behind = next_bit(bits, ~0ull, i + 1, end), last = between(0, behind * scale >> 32, p->blocks);
		const int from = larger(between(0, i * scale >> 32, p->blocks), done);
		const int to = between(0, last + (last * p->w < behind * p->out_w), p->blocks);
		i = behind;
		if (from >= to)
			continue;
		done = to;
		if (count && out[count - 1].end == from)
			out[count - 1].end = to;
		else
			out[count++] = (Window) { from, to };
	}
	return count;
}

/* A run from that list. The proofs don't know what is in it. */
static inline Window
row_run(const Window *runs, int i, int blocks)
PROMISE(
	needs(i >= 0 && i < MOST_RUNS && object(runs, sizeof(*runs) * MOST_RUNS) && blocks >= 1 && blocks <= MOST_BLOCKS)
	writes()
	gives(returned.start >= 0 && returned.start < returned.end && returned.end <= blocks)
)
{
	const int end = between(1, runs[i].end, blocks);
	return (Window) { between(0, runs[i].start, end - 1), end };
}

/* The samples below a run */
static inline Window
run_span(const Planes *p, Window run)
PROMISE(
	needs(PLANES_OF(p) && run.start >= 0 && run.start < run.end && run.end <= p->blocks)
	needs(PLANES_SPANS(p))
	writes()
	gives(returned.start >= 0 && returned.start <= returned.end && returned.end <= p->w)
)
{
	const int end = between(0, p->spans[run.end - 1].end, p->w);
	return (Window) { between(0, p->spans[run.start].start, end), end };
}

/* Prepare the weights of a line for sum_columns(). Returns its shape. */
static Shape
take_pairs(const Planes *p, int line)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines && PLANES_ROWS(p))
	writes(whole(planes_pairs))
	gives(SHAPE_PAIRS(returned) <= p->row_pairs)
)
{
	const Below below = below_line(p, line);
	if (below.pairs <= PLANES_FEW)
		memcpy(planes_pairs, p->rows + line_start(line, p->lines, p->row_pairs), sizeof(RowPair) * below.pairs);
	return shape_of(below.pairs, below.odd);
}

static void
sum_columns(const Planes *p, int line, Shape shape, const Canvas *canvas, Window columns)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines)
	needs(PLANES_ROWS(p))
	needs(PLANES_SUMS(p))
	needs(CANVAS(canvas, p->w, p->h) && SHAPE_PAIRS(shape) <= p->row_pairs)
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= p->w)
	writes(whole(p->sums))
)
{
#define ROWS_ARE(name, indices, words) \
	case name: \
		if (canvas->indexed) \
			indices(p, line, canvas, columns); \
		else \
			words(p, line, canvas, columns); \
		break
	switch (shape) {
	ROWS_ARE(EVEN_ROWS, sum_even_index_rows, sum_even_word_rows);
	ROWS_ARE(FOUR_ROWS, sum_four_index_rows, sum_four_word_rows);
	ROWS_ARE(FIVE_ROWS, sum_five_index_rows, sum_five_word_rows);
	ROWS_ARE(TWO_PAIRS, sum_two_indices, sum_two_words);
	ROWS_ARE(THREE_PAIRS, sum_three_indices, sum_three_words);
	ROWS_ARE(ANY_ROWS, sum_indices, sum_words);
	}
#undef ROWS_ARE
}

/* Compute these blocks from the sums of a line. */
static void
reduce_run(const Planes *p, int line, Window run)
PROMISE(
	WRITES_BLOCKS(p, line, run.start, run.end)
	needs(PLANES_ROWS(p))
	needs(PLANES_UNITS(p))
	needs(PLANES_SUMS(p))
)
{
	if (p->terms > 1)
		reduce_far_columns(p, line, run.start, run.end);
	else if (!p->by_four)
		reduce_near_columns(p, line, run.start, run.end);
	else {
		const int halves = p->w == 2 * p->out_w ? between(run.start, p->out_w / PLANES_BLOCK, run.end) : run.start;
		if (run.start < halves)
			reduce_halves(p, line, run.start, halves);
		if (halves < run.end)
			reduce_fours(p, line, halves, run.end);
	}
}

/* Compute the blocks of these runs. */
static void
reduce_runs(const Planes *p, int line, const Canvas *canvas, const Window *runs, int count)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines && !p->copies && count >= 0 && count <= MOST_RUNS)
	needs(PLANES_OUT(p))
	needs(PLANES_ROWS(p))
	needs(PLANES_UNITS(p))
	needs(PLANES_SPANS(p) && PLANES_SUMS(p))
	needs(CANVAS(canvas, p->w, p->h))
	needs(object(runs, sizeof(*runs) * MOST_RUNS))
	writes(whole(p->sums), whole(p->y), whole(p->marks), whole(planes_pairs))
)
{
	const Shape shape = take_pairs(p, line);
	/* Reading a sum takes long right after it was written. */
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->sums))
	{
		const Window columns = run_span(p, row_run(runs, i, p->blocks));
		sum_columns(p, line, shape, canvas, columns);
	}
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->y), whole(p->marks))
		reduce_run(p, line, row_run(runs, i, p->blocks));
}

static void
copy_runs(const Planes *p, int line, const Canvas *canvas, const Window *runs, int count)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines && p->copies && count >= 0 && count <= MOST_RUNS)
	needs(PLANES_OUT(p))
	needs(CANVAS(canvas, p->w, p->h))
	needs(object(runs, sizeof(*runs) * MOST_RUNS))
	writes(whole(p->y), whole(p->marks))
)
{
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->y), whole(p->marks))
	{
		const Window run = row_run(runs, i, p->blocks);
		if (canvas->indexed)
			copy_indices(p, canvas, line, run.start, run.end);
		else
			copy_words(p, canvas, line, run.start, run.end);
	}
}

/* Compute all blocks of a line above changed pixels. */
static void
update_line(const Planes *p, int line, const Canvas *canvas, Rect changed, const uint16_t *marks)
PROMISE(
	needs(PLANES_OF(p) && line >= 0 && line < p->lines)
	needs(PLANES_OUT(p))
	PLANES_TABLES(p)
	needs(CANVAS(canvas, p->w, p->h))
	needs(IN_CANVAS(changed, p->w, p->h) && PRODUCT(p->h, MARK_WORDS(p->w)) <= 1 << 23 && object(marks, 2 * PRODUCT(p->h, MARK_WORDS(p->w))))
	writes(whole(p->y), whole(p->marks), whole(planes_pairs); IF_ANY(p->sums))
)
{
	const int words = MARK_WORDS(p->w), y = 2 * line;
	const Words inside = words_of(changed.x, changed.x + changed.w);
	const Window rows = samples_above(y, y + 2 < p->out_h ? y + 2 : p->out_h, p->out_h, p->h);
	const int top = larger(rows.start, changed.y), bottom = between(0, rows.end, changed.y + changed.h), count = bottom - top;
	if (count <= 0)
		return;
	/* A byte of marks stands for eight pixels. */
	uint16_t eights[MARK_WORDS(MOST_SAMPLES)];
	Window runs[MOST_RUNS];
	const uint32_t from = lines_start(top, count, p->h, words);
	adds_up(count - 1, 1, count, words);
	(void) product(1, words);
	join_marks(marks + from, words, count, inside, eights);
	const int end = between(0, 2 * inside.end, (p->w + 7) / 8);
	const int number = find_blocks(p, (const uint8_t *) eights, between(0, 2 * inside.start, end), end, runs);
	if (p->copies)
		copy_runs(p, line, canvas, runs, number);
	else
		reduce_runs(p, line, canvas, runs, number);
}

/* The columns of the picture in the last eight words of a row: the bits of those that are there */
static vec
last_columns(int out_w)
PROMISE(needs(out_w >= 1 && out_w <= MOST_SAMPLES) writes())
{
	uint16_t bits[8];
	for (int i = 0; i < 8; i++)
	COUNTS(i, 8, whole(bits))
	{
		const int left = (out_w - 1) % 128 + 1 - 16 * i;
		bits[i] = left <= 0 ? 0 : left >= 16 ? 0xffff : (1 << left) - 1;
	}
	return wasm_v128_load(bits);
}

/* Replace the words of a row that are in the mask. The others belong to the next row. */
INLINE void
put_words(uint16_t *at, vec words, vec mask)
{
	wasm_v128_store(at, wasm_v128_bitselect(words, wasm_v128_load(at), mask));
}

/* The bits of these eight words and of both neighbors of each one */
INLINE vec
with_neighbors(vec before, vec here, vec next)
{
	const vec left = wasm_i16x8_shuffle(before, here, 7, 8, 9, 10, 11, 12, 13, 14), right = wasm_i16x8_shuffle(here, next, 1, 2, 3, 4, 5, 6, 7, 8);
	const vec ends = wasm_v128_or(wasm_u16x8_shr(left, 15), wasm_i16x8_shl(right, 15));
	return wasm_v128_or(wasm_v128_or(here, ends), wasm_v128_or(wasm_u16x8_shr(here, 1), wasm_i16x8_shl(here, 1)));
}

/* A changed rounded color reaches one more pixel on every side of its 2 x 2
 * group. Expand only those marks. `above` carries the colors of the
 * preceding pair of rows, before the marks become one per pixel. */
static void
spread_colors(const Planes *p, int first, int end)
PROMISE(
	needs(PLANES_OF(p) && first >= 0 && first < end && end <= p->lines)
	needs(PLANES_OUT(p))
	writes(whole(p->marks))
)
{
	const int all = 2 * p->lines, words = MARK_WORDS(p->out_w);
	/* No sample outside the picture can reach into it. */
	const vec columns = last_columns(p->out_w), last = wasm_i16x8_ne(columns, SPLAT16(0)), complete = SPLAT16(-1);
	uint16_t above[MARK_WORDS(MOST_SAMPLES) + 8] = { 0 };
	if (first)
		memset(p->marks + line_start(2 * first - 1, all, words), 0, 2 * words);
	for (int line = first; line < end; line++)
	COUNTS(line, end, whole(p->marks), whole(above))
	{
		uint16_t *const upper = p->marks + lines_start(2 * line, 2, all, words), *const lower = upper + words;
		uint16_t *const before = line ? p->marks + line_start(2 * line - 1, all, words) : NULL;
		vec left = SPLAT16(0), here = wasm_v128_and(wasm_v128_load(lower), words > 8 ? complete : columns);
		for (int i = 0; i < words; i += 8)
		LOOP(
			writes(i, left, here, whole(p->marks), whole(above))
			keeps(i >= 0 && i <= words + 7 && i % 8 == 0)
			lessens(words + 7 - i)
		)
		{
			const int more = words - i - 8;
			const vec next = more <= 0 ? SPLAT16(0) : wasm_v128_and(wasm_v128_load(lower + i + 8), more > 8 ? complete : columns);
			const vec mask = more > 0 ? complete : last, across = with_neighbors(left, here, next);
			const vec both = wasm_v128_or(wasm_v128_load(upper + i), across);
			put_words(lower + i, both, mask);
			put_words(upper + i, wasm_v128_or(both, wasm_v128_load(above + i)), mask);
			if (before)
				put_words(before + i, wasm_v128_or(wasm_v128_load(before + i), across), mask);
			wasm_v128_store(above + i, across);
			left = here;
			here = next;
		}
	}
	if (end < p->lines)
		memcpy(p->marks + line_start(2 * end, all, words), above, 2 * words);
}

Rect
planes_update(const Planes *p, const uint8_t *canvas, const uint32_t *colors, Rect changed, const uint16_t *marks)
{
	if (rect_empty(changed))
		return (Rect) { 0 };
	if (colors)
		memcpy(planes_palette, colors, sizeof(planes_palette));
	const Canvas source = { canvas, colors != NULL };
	const Window rows = samples_above(changed.y, changed.y + changed.h, p->h, p->out_h);
	const int first = rows.start / 2, end = (rows.end + 1) / 2, all = 2 * p->lines, words = MARK_WORDS(p->out_w);
	for (int line = first; line < end; line++)
	COUNTS(line, end, whole(p->y), whole(p->marks), whole(planes_pairs); IF_ANY(p->sums))
	{
		memset(p->marks + lines_start(2 * line, 2, all, words), 0, 4 * words);
		update_line(p, line, &source, changed, marks);
	}
	spread_colors(p, first, end);
	/* The row and the columns behind an odd size don't count. */
	const int top = larger(0, 2 * first - 1), bottom = between(0, 2 * end + 1, p->out_h), rest = p->out_w % 16;
	for (int y = top; rest && y < bottom; y++)
	COUNTS(y, bottom, whole(p->marks))
		p->marks[line_start(y, all, words) + words - 1] &= (1 << rest) - 1;
	inside(bottom, all - bottom, all, words);
	return marked_rect(p->marks, words, (Rect) { 0, top, p->out_w, bottom - top });
}

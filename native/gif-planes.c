#include "gif-planes.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
#include "geometry.h"
#include "marks.h"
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
	needs(PLANES(p) && line >= 0 && line < p->lines)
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

/* The word for byte i of eight indices */
#define WORD(indices, i) ((const char *) planes_palette + (((i) ? (indices) >> (8 * (i) - 2) : (indices) << 2) & 0x3fc))

INLINE vec
four_words(uint64_t indices, const int i)
{
	vec v = wasm_v128_load32_zero(WORD(indices, i));
	v = wasm_v128_load32_lane(WORD(indices, i + 1), v, 1);
	v = wasm_v128_load32_lane(WORD(indices, i + 2), v, 2);
	return wasm_v128_load32_lane(WORD(indices, i + 3), v, 3);
}

typedef struct {
	vec v[2];
} Eight;

/* The words of eight pixels, which are words or indices */
INLINE Eight
load_words(const uint8_t *p, const int indexed)
{
	if (indexed) {
		uint64_t n;
		memcpy(&n, p, 8);
		return (Eight) { { four_words(n, 0), four_words(n, 4) } };
	}
	return (Eight) { { wasm_v128_load(p), wasm_v128_load(p + 16) } };
}

/* What rounds a sum with this shift, and adds a bit more */
INLINE vec
round_up(int more, int shift)
{
	return wasm_i32x4_splat((1 << (shift - 1)) + more);
}

/* Add the brightness of eight pixels of two rows. */
INLINE void
add_light(vec sum[2], const vec p[2], const vec q[2], const RowPair *k, int row)
{
	if (!k->any[row])
		return;
	const vec one = k->light[row][0], other = k->light[row][1];
	sum[0] = wasm_i32x4_add(sum[0], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[0], one), wasm_i32x4_dot_i16x8(q[0], other)));
	sum[1] = wasm_i32x4_add(sum[1], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[1], one), wasm_i32x4_dot_i16x8(q[1], other)));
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
	needs(PLANES(p) && line >= 0 && line < p->lines && count >= 1 && count <= p->row_pairs)
	needs(PLANES_ROWS(p))
	needs(object(start, sizeof(*start) * MOST_ROWS) && PRODUCT(p->h, p->w) >= p->w)
	writes(whole(start))
	gives(any_entry >= 2 * count || start[any_entry] <= PRODUCT(p->h, p->w) - p->w)
)
{
	const RowPair *const pairs = p->rows + line_start(line, p->lines, p->row_pairs);
	for (int i = 0; i < 2 * count; i++)
	LOOP(
		writes(i, whole(start))
		keeps(i >= 0 && i <= 2 * count && (any_entry >= i || start[any_entry] <= PRODUCT(p->h, p->w) - p->w))
		lessens(2 * count - i)
	)
		start[i] = line_start(between(0, pairs[i >> 1].row[i & 1], p->h - 1), p->h, p->w);
}

/* Weighted sums of pixels of all rows below a line. This goes through the rows
 * for the same eight columns, so the sums stay in registers. */
/* Proof: any-loads */
INLINE void
sum_lines(const Planes *planes, int line, const Canvas *canvas, Window columns, const int indexed)
PROMISE(
	needs(PLANES(planes) && line >= 0 && line < planes->lines)
	needs(PLANES_ROWS(planes))
	needs(PLANES_SUMS(planes))
	needs(CANVAS(canvas, planes->w, planes->h) && !indexed == !canvas->indexed)
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= planes->w)
	writes(whole(planes->sums))
)
{
	const Below below = below_line(planes, line);
	const int count = below.pairs, last = below.odd ? count - 1 : count, distance = planes->w + PLANES_BLOCK;
	const RowPair *const pairs = planes->rows + line_start(line, planes->lines, planes->row_pairs);
	uint32_t start[MOST_ROWS];
	find_rows(planes, line, count, start);
	const vec tints = SPLAT32(0x03ff03ff), tint = round_up(4 * below.tint / 64, TINT_SHIFT);
	const vec first = round_up(16 * below.light[0] / 32, LIGHT_SHIFT), second = round_up(16 * below.light[1] / 32, LIGHT_SHIFT);
	for (int x = columns.start; x < columns.end; x += 8)
	LOOP(
		writes(x, whole(planes->sums))
		keeps(x >= columns.start && x <= columns.end + 7)
		lessens(columns.end + 7 - x)
	)
	{
		const uint8_t *const source = canvas->p + PIXEL_BYTES(indexed) * x;
		vec a[2] = { first, first }, b[2] = { second, second }, c0 = tint, c1 = c0, c2 = c0, c3 = c0;
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(a), whole(b), c0, c1, c2, c3)
		{
			const RowPair *const k = &pairs[i];
			const uint32_t *const from = &start[2 * i];
			Eight p = any_of(from, load_words(source + PIXEL_BYTES(indexed) * *from, indexed)), q;
			if (i == last)
				q.v[0] = q.v[1] = wasm_i32x4_const_splat(0);
			else
				q = any_of(from + 1, load_words(source + PIXEL_BYTES(indexed) * from[1], indexed));
			const vec p0 = wasm_v128_and(p.v[0], tints), p1 = wasm_v128_and(p.v[1], tints);
			const vec q0 = wasm_v128_and(q.v[0], tints), q1 = wasm_v128_and(q.v[1], tints);
			c0 = wasm_i32x4_add(c0, wasm_i32x4_dot_i16x8(zip_low16(p0, q0), k->tint));
			c1 = wasm_i32x4_add(c1, wasm_i32x4_dot_i16x8(zip_high16(p0, q0), k->tint));
			c2 = wasm_i32x4_add(c2, wasm_i32x4_dot_i16x8(zip_low16(p1, q1), k->tint));
			c3 = wasm_i32x4_add(c3, wasm_i32x4_dot_i16x8(zip_high16(p1, q1), k->tint));
			p = (Eight) { { wasm_u16x8_shr(p.v[0], 10), wasm_u16x8_shr(p.v[1], 10) } };
			q = (Eight) { { wasm_u16x8_shr(q.v[0], 10), wasm_u16x8_shr(q.v[1], 10) } };
			add_light(a, p.v, q.v, k, 0);
			add_light(b, p.v, q.v, k, 1);
		}
		int16_t *const out = planes->sums + x;
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a[0], LIGHT_SHIFT), wasm_i32x4_shr(a[1], LIGHT_SHIFT)));
		wasm_v128_store(out + distance, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(b[0], LIGHT_SHIFT), wasm_i32x4_shr(b[1], LIGHT_SHIFT)));
		/* V and U take turns. */
		const vec t0 = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c0, TINT_SHIFT), wasm_i32x4_shr(c1, TINT_SHIFT));
		const vec t1 = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c2, TINT_SHIFT), wasm_i32x4_shr(c3, TINT_SHIFT));
		const vec e0 = pick8(t0, 2, 3, 6, 7, 10, 11, 14, 15, 0, 1, 4, 5, 8, 9, 12, 13);
		const vec e1 = pick8(t1, 2, 3, 6, 7, 10, 11, 14, 15, 0, 1, 4, 5, 8, 9, 12, 13);
		wasm_v128_store(out + 2 * distance, low_halves(e0, e1));
		wasm_v128_store(out + 3 * distance, high_halves(e0, e1));
	}
}

STEP void
sum_indices(const Planes *p, int line, const Canvas *canvas, Window columns)
{
	sum_lines(p, line, canvas, columns, 1);
}

STEP void
sum_words(const Planes *p, int line, const Canvas *canvas, Window columns)
{
	sum_lines(p, line, canvas, columns, 0);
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
		const vec samples = wasm_i8x16_swizzle(any_of(t + i, wasm_v128_load(sums + t[i].at)), wasm_v128_load(t[i].pick));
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

/* The same for the eight pixels of a block */
INLINE Eight
block_sums(const int16_t *sums, int w, const Term *units, uint32_t all, uint32_t at, const int terms)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(sums, sizeof(*sums) * (w + PLANES_BLOCK)) && terms >= 1 && terms <= MOST_TERMS)
	needs(all <= 1 << 25 && 4 * terms <= all && at <= all - 4 * terms && object(units, sizeof(Term) * all))
	needs(UNITS_PLACED(units, all, w))
	writes()
)
{
#define UNIT(i) unit_sums(sums, w, units, all, at + (i) * terms, terms)
	return (Eight) { { add_pairs(UNIT(0), UNIT(1)), add_pairs(UNIT(2), UNIT(3)) } };
#undef UNIT
}

/* The nearest whole numbers are in the lowest bytes, because no smaller bits
 * are left in a float of this size. */
INLINE vec
scaled(vec sums, vec scale)
{
	const vec x = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sums), scale), SPLATF((3 << 22) + START));
	return wasm_v128_and(x, SPLAT32(255));
}

/* Store the values of a block: two rows of brightness, and four values of U
 * and of V. `at` is where its line begins in a quarter of the brightness.
 * Returns the marks of both rows, with a byte for each. */
INLINE unsigned
put_values(const Planes *p, uint32_t at, int block, vec both, vec uv)
PROMISE(
	needs(PLANES(p) && p->stride / 2 <= p->quarter && at <= p->quarter - p->stride / 2 && block >= 0 && block < p->blocks)
	needs(PLANES_OUT(p))
	writes(whole(p->y))
)
{
	const int stride = p->stride;
	const uint32_t quarter = p->quarter;
	uint8_t *const y = p->y + 4 * at + PLANES_BLOCK * block;
	uint8_t *const u = p->y + 4 * quarter + at + PLANES_BLOCK / 2 * block, *const v = u + quarter;
	const vec old = wasm_v128_load64_lane(y + stride, wasm_v128_load64_zero(y), 1);
	const vec same = wasm_i8x16_eq(uv, wasm_v128_load32_lane(v, wasm_v128_load32_zero(u), 1));
	const vec tint = wasm_v128_and(pick8(same, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3), pick8(same, 4, 4, 5, 5, 6, 6, 7, 7, 4, 4, 5, 5, 6, 6, 7, 7));
	wasm_v128_store64_lane(y, both, 0);
	wasm_v128_store64_lane(y + stride, both, 1);
	wasm_v128_store32_lane(u, uv, 0);
	wasm_v128_store32_lane(v, uv, 1);
	return ~wasm_i8x16_bitmask(wasm_v128_and(tint, wasm_i8x16_eq(both, old)));
}

/* The marks of a line: a byte for each block, first those of the upper row,
 * and two more for each word from there on those of the lower one */
INLINE uint8_t *
line_marks(const Planes *p, int line)
{
	return (uint8_t *) (p->marks + lines_start(2 * line, 2, 2 * p->lines, MARK_WORDS(p->out_w)));
}

/* The promise of a function which writes these blocks of a line */
#define WRITES_BLOCKS(p, line, from, to) \
	needs(PLANES(p) && (line) >= 0 && (line) < (p)->lines && (from) >= 0 && (from) < (to) && (to) <= (p)->blocks) \
	needs(PLANES_OUT(p)) \
	writes(whole((p)->y), whole((p)->marks))

INLINE void
reduce_columns(const Planes *p, int line, int from, int to, const int terms)
PROMISE(
	WRITES_BLOCKS(p, line, from, to)
	needs(PLANES_ROWS(p) && terms == p->terms)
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
		const Eight upper = block_sums(a, w, table, all, t, terms), lower = block_sums(b, w, table, all, t, terms);
		const vec y0 = scaled(upper.v[0], light0), y1 = scaled(upper.v[1], light0);
		const vec z0 = scaled(lower.v[0], light1), z1 = scaled(lower.v[1], light1);
		const Eight us = block_sums(u, w, table, all, t, terms), vs = block_sums(v, w, table, all, t, terms);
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
	reduce_columns(p, line, from, to, 1);
}

STEP void
reduce_far_columns(const Planes *p, int line, int from, int to)
{
	reduce_columns(p, line, from, to, p->terms);
}

/* ---- Without a reduction ---- */

/* The brightness of four pixels */
INLINE vec
light_of(vec words)
{
	return wasm_i32x4_dot_i16x8(wasm_u16x8_shr(words, 10), PAIR16(1, 64));
}

/* Two rows of a block, from these pixels */
INLINE unsigned
copy_block(const Planes *p, uint32_t at, int block, const uint8_t *a, const uint8_t *b, const int indexed)
{
	const vec tints = SPLAT32(0x03ff03ff), round = SPLAT16(16 * START + 8);
	const Eight first = load_words(a, indexed), second = load_words(b, indexed);
	const vec t0 = wasm_i16x8_add(wasm_v128_and(first.v[0], tints), wasm_v128_and(second.v[0], tints));
	const vec t1 = wasm_i16x8_add(wasm_v128_and(first.v[1], tints), wasm_v128_and(second.v[1], tints));
	const vec low = wasm_i16x8_narrow_i32x4(light_of(first.v[0]), light_of(first.v[1]));
	const vec high = wasm_i16x8_narrow_i32x4(light_of(second.v[0]), light_of(second.v[1]));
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

#define AXIS_OF(a) (object(a, sizeof(Areas)) && AREAS(*(a)))

/* The next sample of a new pixel, and the sum of the weights before it */
typedef struct {
	int next, end, sum;
} Column;
#define COLUMN(c, a) ((c)->next >= 0 && (c)->next <= (c)->end && (c)->end <= (a)->src && (c)->sum >= 0 && (c)->sum <= (a)->most)

/* Move up to four samples of new pixel i to one half of a term. */
static void
take_samples(const Areas *a, int i, Column *c, Term *t, int half)
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i < a->dst && object(c, sizeof(*c)) && COLUMN(c, a))
	needs(object(t, sizeof(*t)) && t->at >= 0 && t->at <= MOST_SAMPLES && (half == 0 || half == 1))
	writes(c->next, c->sum, bytes(t->pick, sizeof(t->pick)), bytes(t->weight, sizeof(t->weight)))
	gives(COLUMN(c, a) && c->next >= before(c->next))
	gives(before(c->next) >= c->end || before(c->next) >= t->at + 8 || c->next > before(c->next))
)
{
	uint8_t *const pick = t->pick + 8 * half;
	int16_t *const weight = t->weight + 4 * half;
	for (int n = 0; c->next < c->end && c->next < t->at + 8 && n < 4; c->next++)
	LOOP(
		writes(n, c->next, c->sum, bytes(t->pick, sizeof(t->pick)), bytes(t->weight, sizeof(t->weight)))
		keeps(n >= 0 && n <= 4 && COLUMN(c, a) && c->next >= entered(c->next) && (n == 0 || c->next > entered(c->next)))
		lessens(c->end - c->next)
	)
	{
		const int k = areas_weight(a, i, c->next, c->sum);
		if (!k)
			continue;
		c->sum += k;
		pick[2 * n] = 2 * (c->next - t->at);
		pick[2 * n + 1] = 2 * (c->next - t->at) + 1;
		weight[n++] = k;
	}
}

/* Skip samples which don't count. Returns whether another one does. */
static int
find_sample(const Areas *a, int i, Column *c)
PROMISE(
	needs(AXIS_OF(a) && i >= 0 && i < a->dst && object(c, sizeof(*c)) && COLUMN(c, a))
	writes(c->next)
	gives(COLUMN(c, a) && c->next >= before(c->next) && !returned == (c->next == c->end))
)
{
	while (c->next < c->end && !areas_weight(a, i, c->next, 0))
	LOOP(writes(c->next) keeps(COLUMN(c, a) && c->next >= entered(c->next)) lessens(c->end - c->next))
		c->next++;
	return c->next < c->end;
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
		const int one = find_sample(a, first, &c), other = find_sample(a, second, &d);
		if (!one && !other)
			break;
		Term t = { .at = !one ? d.next : !other || c.next < d.next ? c.next : d.next };
		memset(t.pick, 0x80, sizeof(t.pick));
		take_samples(a, first, &c, &t, 0);
		take_samples(a, second, &d, &t, 1);
		if (out && n < most)
			out[n] = t;
	}
	return n;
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
planes_new(int w, int h, int out_w, int out_h, int grid)
{
	if (!resizable(w, h, out_w, out_h, 1, 0, 0))
		return NULL;
	const int blocks = (out_w + PLANES_BLOCK - 1) / PLANES_BLOCK, lines = (out_h + 1) / 2, stride = 16 * MARK_WORDS(out_w);
	const uint32_t quarter = product(lines, stride / 2);
	Planes *const p = calloc(1, sizeof(*p));
	if (!p)
		return NULL;
	*p = (Planes) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .copies = w == out_w && h == out_h,
		.blocks = blocks, .lines = lines, .stride = stride, .quarter = quarter };
	p->y = calloc(quarter, 6);
	p->marks = calloc(product(2 * lines, MARK_WORDS(out_w)) + 1, sizeof(*p->marks));
	if (!p->y || !p->marks) {
		planes_free(p);
		return NULL;
	}
	if (p->copies)
		return p;
	grid |= !areas_fit(h, out_h);
	const Areas x = areas_axis(w, out_w, grid, COLUMNS_MOST), y = areas_axis(h, out_h, grid, ROWS_MOST);
	p->across = areas_sum(&x);
	p->row_pairs = most_row_pairs(&y);
	p->terms = most_terms(&x, BLOCK_UNITS * blocks);
	p->below = calloc(lines, sizeof(*p->below));
	p->rows = aligned_alloc(16, sizeof(*p->rows) * product(lines, p->row_pairs));
	p->units = aligned_alloc(16, sizeof(*p->units) * product(BLOCK_UNITS * blocks, p->terms));
	p->spans = calloc(blocks, sizeof(*p->spans));
	p->sums = calloc(w + PLANES_BLOCK, 4 * sizeof(*p->sums));
	if (!p->below || !p->rows || !p->units || !p->spans || !p->sums) {
		planes_free(p);
		return NULL;
	}
	make_rows(&y, p->row_pairs, p->below, p->rows);
	make_units(&x, blocks, p->terms, p->units, p->spans);
	return p;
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

Vp8Planes
planes_view(const Planes *p)
{
	const uint8_t *const u = p->y + 4 * p->quarter;
	return (Vp8Planes) { p->y, u, u + p->quarter, p->stride };
}

const uint16_t *
planes_marks(const Planes *p)
{
	return p->marks;
}

/* ---- Updates ---- */

/* The next bytes that are not zero, from `start` on */
static Window
next_marks(const uint8_t *marks, int start, int end)
PROMISE(
	needs(start >= 0 && start <= end && end <= MOST_BLOCKS && object(marks, MOST_BLOCKS))
	writes()
	gives(returned.start >= start && returned.start <= returned.end && returned.end <= end)
)
{
	for (; start + 8 <= end; start += 8)
	LOOP(writes(start) keeps(start >= 0 && start >= entered(start) && start <= end) lessens(end - start))
	{
		uint64_t eight;
		memcpy(&eight, marks + start, 8);
		if (eight)
			break;
	}
	while (start < end && !marks[start])
	COUNTS(start, end)
		start++;
	int behind = start;
	while (behind < end && marks[behind])
	COUNTS(behind, end)
		behind++;
	return (Window) { start, behind };
}

/* Blocks from start to end */
enum { MOST_RUNS = MOST_BLOCKS / 2 + 1 };

/* Find the blocks above changed pixels. Returns the number of runs. */
static int
find_blocks(const Planes *p, const uint8_t *eights, int start, int end, Window out[MOST_RUNS])
PROMISE(
	needs(PLANES(p) && object(eights, MOST_BLOCKS) && start >= 0 && start <= end && end <= (p->w + 7) / 8)
	needs(object(out, sizeof(*out) * MOST_RUNS))
	writes(whole(out))
	gives(returned >= 0 && returned <= MOST_RUNS)
)
{
	int count = 0, done = 0;
	for (Window r = { .end = start }; (r = next_marks(eights, r.end, end)).start < r.end && count < MOST_RUNS;)
	LOOP(
		writes(r, count, done, whole(out))
		keeps(r.end >= 0 && r.end <= end && count >= 0 && count <= MOST_RUNS && done >= 0 && done <= p->blocks)
		lessens(end - r.end)
	)
	{
		const Window columns = samples_above(8 * r.start, between(0, 8 * r.end, p->w), p->w, p->out_w);
		const int from = larger(columns.start / PLANES_BLOCK, done), to = (columns.end + PLANES_BLOCK - 1) / PLANES_BLOCK;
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
run_at(const Window *runs, int i, int blocks)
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
	needs(PLANES(p) && run.start >= 0 && run.start < run.end && run.end <= p->blocks)
	needs(PLANES_SPANS(p))
	writes()
	gives(returned.start >= 0 && returned.start <= returned.end && returned.end <= p->w)
)
{
	const int end = between(0, p->spans[run.end - 1].end, p->w);
	return (Window) { between(0, p->spans[run.start].start, end), end };
}

/* Compute the blocks of these runs. */
static void
reduce_runs(const Planes *p, int line, const Canvas *canvas, const Window *runs, int count)
PROMISE(
	needs(PLANES(p) && line >= 0 && line < p->lines && !p->copies && count >= 0 && count <= MOST_RUNS)
	needs(PLANES_OUT(p))
	needs(PLANES_ROWS(p))
	needs(PLANES_UNITS(p))
	needs(PLANES_SPANS(p) && PLANES_SUMS(p))
	needs(CANVAS(canvas, p->w, p->h))
	needs(object(runs, sizeof(*runs) * MOST_RUNS))
	writes(whole(p->sums), whole(p->y), whole(p->marks))
)
{
	/* Reading a sum takes long right after it was written. */
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->sums))
	{
		const Window columns = run_span(p, run_at(runs, i, p->blocks));
		if (canvas->indexed)
			sum_indices(p, line, canvas, columns);
		else
			sum_words(p, line, canvas, columns);
	}
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->y), whole(p->marks))
	{
		const Window run = run_at(runs, i, p->blocks);
		if (p->terms == 1)
			reduce_near_columns(p, line, run.start, run.end);
		else
			reduce_far_columns(p, line, run.start, run.end);
	}
}

static void
copy_runs(const Planes *p, int line, const Canvas *canvas, const Window *runs, int count)
PROMISE(
	needs(PLANES(p) && line >= 0 && line < p->lines && p->copies && count >= 0 && count <= MOST_RUNS)
	needs(PLANES_OUT(p))
	needs(CANVAS(canvas, p->w, p->h))
	needs(object(runs, sizeof(*runs) * MOST_RUNS))
	writes(whole(p->y), whole(p->marks))
)
{
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(p->y), whole(p->marks))
	{
		const Window run = run_at(runs, i, p->blocks);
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
	needs(PLANES(p) && line >= 0 && line < p->lines)
	needs(PLANES_OUT(p))
	PLANES_TABLES(p)
	needs(CANVAS(canvas, p->w, p->h))
	needs(IN_CANVAS(changed, p->w, p->h) && PRODUCT(p->h, MARK_WORDS(p->w)) <= 1 << 23 && object(marks, 2 * PRODUCT(p->h, MARK_WORDS(p->w))))
	writes(whole(p->y), whole(p->marks); IF_ANY(p->sums))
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
	COUNTS(line, end, whole(p->y), whole(p->marks); IF_ANY(p->sums))
	{
		memset(p->marks + lines_start(2 * line, 2, all, words), 0, 4 * words);
		update_line(p, line, &source, changed, marks);
	}
	/* The row and the columns behind an odd size don't count. */
	const int top = 2 * first, bottom = between(0, 2 * end, p->out_h), rest = p->out_w % 16;
	for (int y = top; rest && y < bottom; y++)
	COUNTS(y, bottom, whole(p->marks))
		p->marks[line_start(y, all, words) + words - 1] &= (1 << rest) - 1;
	inside(bottom, all - bottom, all, words);
	return marked_rect(p->marks, words, (Rect) { 0, top, p->out_w, bottom - top });
}

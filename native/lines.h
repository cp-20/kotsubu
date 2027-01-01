/* Lines in memory: the rows of a picture, or the entries of a table which
 * belong together. The functions tell the proofs about memory what they have
 * to know. The compiler sees nothing but a multiplication. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* The longest side of a picture that becomes a smaller one, and of a result or an animation. Lean says the same in acceptableLarge()
 * and acceptable(), see geometry.h. */
enum { MOST_SOURCE = 16384, MOST_SAMPLES = 8192 };
/* The most bytes from one row of pixels to the next one: some have room behind them that a vector can change. */
enum { MOST_ROW_STRIDE = 4 * MOST_SOURCE + 16 };

/* PRODUCT(lines, size) is how many entries so many lines have. Promises have
 * to use it, because multiplying two variables takes the solver much too
 * long. In most proofs it comes from an endless table with any numbers. What
 * is true for each such table is also true for the one with the products. A
 * proof with the option "products" knows the real ones. */
#ifdef PRODUCTS
#define PRODUCT(lines, size) ((uint32_t) (lines) * (uint32_t) (size))
#elif defined(CBMC)
static uint32_t products[__CPROVER_constant_infinity_uint];
#define PRODUCT(lines, size) products[(uint64_t) (uint32_t) (lines) << 32 | (uint32_t) (size)]
#endif

#define HOLDS(product, lines, size, a, b) ((lines) > 1 << (a) || (size) > 1 << (b) || (product) <= 1u << ((a) + (b)))

/* What is known about small numbers of lines */
#define FEW(product, lines, size) (((lines) != 0 || (product) == 0) && ((lines) != 1 || (product) == (size)) && \
	((lines) != 2 || (product) == 2 * (size)) && ((lines) != 4 || (product) == 4 * (size)) && ((lines) != 8 || (product) == 8 * (size)))

/* Proof: products */
static inline uint32_t
product(uint32_t lines, uint32_t size)
PROMISE(
	needs(lines <= 1 << 15 && size <= 1 << 16)
	writes()
	gives(returned == PRODUCT(lines, size) && returned <= 1u << 31)
	gives(HOLDS(returned, lines, size, 13, 10) && HOLDS(returned, lines, size, 13, 12) && HOLDS(returned, lines, size, 13, 13))
	gives(HOLDS(returned, lines, size, 13, 16) && HOLDS(returned, lines, size, 14, 16))
	gives(HOLDS(returned, lines, size, 15, 13) && HOLDS(returned, lines, size, 15, 15))
	gives(FEW(returned, lines, size) && (lines == 0 || returned >= size))
)
{
	return lines * size;
}

/* The same for so many rows of pixels. Proof: products */
static inline uint32_t
rows_product(uint32_t rows, uint32_t stride)
PROMISE(
	needs(rows <= 1 << 14 && stride <= MOST_ROW_STRIDE)
	writes()
	gives(returned == PRODUCT(rows, stride) && returned <= (1u << 30) + (1u << 18) && (rows > 8 || returned <= 1 << 20) && (rows > 16 || returned <= 1 << 21) && (stride > 1 << 16 || returned <= 1 << 30))
	gives(FEW(returned, rows, stride) && (rows == 0 || returned >= stride))
)
{
	return rows * stride;
}

/* Facts for a proof. These functions do nothing. */

/* Proof: products */
static inline void
adds_up(uint32_t a, uint32_t b, uint32_t all, uint32_t size)
PROMISE(needs(a + b == all) writes() gives(PRODUCT(a, size) + PRODUCT(b, size) == PRODUCT(all, size)))
{
	(void) a, (void) b, (void) all, (void) size;
}

/* Proof: products */
static inline void
exchanged(uint32_t a, uint32_t b)
PROMISE(needs(1) writes() gives(PRODUCT(a, b) == PRODUCT(b, a)))
{
	(void) a, (void) b;
}

/* This is what the compiler multiplies. Proof: products */
static inline void
is_product(uint32_t a, uint32_t b, size_t real)
PROMISE(needs(a <= 1 << 13 && b <= 1 << 13 && real == (size_t) a * b) writes() gives(PRODUCT(a, b) == real))
{
	(void) a, (void) b, (void) real;
}

/* The same for where a row begins. Proof: products */
static inline void
is_offset(uint32_t a, size_t stride, size_t real)
PROMISE(needs(a <= 1 << 14 && stride <= MOST_ROW_STRIDE && real == a * stride) writes() gives(PRODUCT(a, stride) == real))
{
	(void) a, (void) stride, (void) real;
}

/* No table is larger. The second line is for the weights of a side with 8192 samples, see strips.c. Proof: products */
static inline void
below_limit(uint32_t a, uint32_t b)
PROMISE(
	needs(a <= 1 << 14 && b <= 1 << 15)
	writes()
	gives(b > 1 << 14 || PRODUCT(a, b) <= 1 << 28)
	gives(a > 8192 + 15 || b > 3 * 8192 + 16 || PRODUCT(a, b) < 1 << 28)
)
{
	(void) a, (void) b;
}

/* The same for the weights of pairs of new samples, which are at most half as many. Proof: products */
static inline void
below_half(uint32_t a, uint32_t b)
PROMISE(needs(a <= 1 << 12 && b <= 1 << 15) writes() gives(PRODUCT(a, b) <= 1 << 27))
{
	(void) a, (void) b;
}

/* A product isn't larger if both numbers aren't. */
static inline void
grows(uint32_t a, uint32_t b, uint32_t most_a, uint32_t most_b)
PROMISE(
	needs(a <= most_a && most_a <= 1 << 14 && b <= most_b && most_b <= 1 << 15)
	writes()
	gives(PRODUCT(a, b) <= PRODUCT(most_a, most_b))
	gives(most_b > 1 << 14 || PRODUCT(most_a, most_b) <= 1 << 28)
	gives(most_a > 8192 + 15 || most_b > 3 * 8192 + 16 || PRODUCT(most_a, most_b) < 1 << 28)
)
{
	below_limit(most_a, most_b);
	adds_up(a, most_a - a, most_a, b);
	exchanged(most_a, b);
	adds_up(b, most_b - b, most_b, most_a);
	exchanged(most_a, most_b);
	(void) product(a, b);
	(void) product(most_a - a, b);
	(void) product(b, most_a);
	(void) product(most_b - b, most_a);
}

/* Line b is somewhere behind line a, so it begins where that one ends, or later. */
static inline void
lines_apart(uint32_t a, uint32_t b, uint32_t size)
PROMISE(
	needs(a <= 1 << 15 && b <= 1 << 15 && size <= 1 << 15)
	writes()
	gives(a >= b || PRODUCT(a, size) + size <= PRODUCT(b, size))
)
{
	(void) product(1, size);
	(void) product(b, size);
	if (a < b) {
		adds_up(a, 1, a + 1, size);
		adds_up(a + 1, b - a - 1, b, size);
		(void) product(a, size);
		(void) product(b - a - 1, size);
	}
}

/* How many whole lines i entries have. The last fact is for large numbers. The option "products" would take z3, which needs
 * hours for a division, but "cases" only defines the same name. */
/* Proof: cases PRODUCTS:1 */
static inline uint32_t
whole_lines(uint32_t i, uint32_t size)
PROMISE(
	needs(size >= 1 && size <= 1 << 15 && i <= 1 << 30)
	writes()
	gives(PRODUCT(returned, size) <= i && i - PRODUCT(returned, size) < size)
	gives(returned <= 1 << 15 || i >= PRODUCT(1 << 15, size))
)
{
	return i / size;
}

/* The line that has entry i, if each one has so many of them. It is one of those from `first` up to `end`. */
static inline uint32_t
line_of(uint32_t i, uint32_t size only_proof(, uint32_t first, uint32_t end))
PROMISE(
	needs(size >= 1 && size <= 1 << 15 && i <= 1 << 30 && first <= 1 << 15 && end <= 1 << 15)
	needs(PRODUCT(first, size) <= i && i < PRODUCT(end, size))
	writes()
	gives(returned >= first && returned < end)
	gives(PRODUCT(returned, size) <= i && i - PRODUCT(returned, size) < size)
)
{
	const uint32_t line = whole_lines(i, size);
#ifdef CBMC
	(void) product(end, size);
	if (line > 1 << 15)
		lines_apart(end, 1 << 15, size);
	else {
		lines_apart(line, first, size);
		lines_apart(end, line, size);
	}
#endif
	return line;
}

/* n lines from line i on are inside of `all` lines. This is for loops which
 * walk through lines: the next ones start where these end. Unless these are
 * the last ones, another line follows. */
static inline void
inside(uint32_t i, uint32_t n, uint32_t all, uint32_t size)
PROMISE(
	needs(n <= all && i <= all - n && all <= 1 << 15 && size <= 1 << 16 && (all <= 1 << 14 || size <= 1 << 15))
	writes()
	gives(PRODUCT(n, size) <= PRODUCT(all, size) && PRODUCT(i, size) <= PRODUCT(all, size) - PRODUCT(n, size))
	gives(FEW(PRODUCT(n, size), n, size) && (n == 0 || PRODUCT(n, size) >= size))
	gives(PRODUCT(i + n, size) == PRODUCT(i, size) + PRODUCT(n, size))
	gives(i + n == all || PRODUCT(i + n, size) <= PRODUCT(all, size) - size)
)
{
	adds_up(i, n, i + n, size);
	adds_up(i + n, all - i - n, all, size);
	(void) product(i, size);
	(void) product(n, size);
	(void) product(all - i - n, size);
}

/* The first entry of n lines from line i on, if there are `all` lines */
static inline uint32_t
lines_start(uint32_t i, uint32_t n, uint32_t all, uint32_t size)
PROMISE(
	needs(n <= all && i <= all - n && all <= 1 << 15 && size <= 1 << 16 && (all <= 1 << 14 || size <= 1 << 15))
	writes()
	gives(PRODUCT(n, size) <= PRODUCT(all, size) && returned <= PRODUCT(all, size) - PRODUCT(n, size))
	gives(FEW(PRODUCT(n, size), n, size) && (n == 0 || PRODUCT(n, size) >= size) && returned == PRODUCT(i, size))
)
{
	inside(i, n, all, size);
	return product(i, size);
}

/* The first entry of line i */
static inline uint32_t
line_start(uint32_t i, uint32_t all, uint32_t size)
PROMISE(
	needs(i < all && all <= 1 << 15 && size <= 1 << 16 && (all <= 1 << 14 || size <= 1 << 15))
	writes()
	gives(size <= PRODUCT(all, size) && returned <= PRODUCT(all, size) - size)
	gives(returned == PRODUCT(i, size))
)
{
	(void) product(1, size);
	return lines_start(i, 1, all, size);
}

/* Where row i begins, if each one is `stride` behind the one before, but the
 * last one can end sooner */
static inline uint32_t
row_offset(uint32_t i, uint32_t count, uint32_t stride)
PROMISE(
	needs(i < count && count <= 1 << 14 && stride <= MOST_ROW_STRIDE)
	writes()
	gives(returned <= PRODUCT(count - 1, stride))
	gives(i == count - 1 || (stride <= PRODUCT(count - 1, stride) && returned <= PRODUCT(count - 1, stride) - stride))
	gives(returned == PRODUCT(i, stride) && (i > 0 || returned == 0))
)
{
	const uint32_t rest = count - 1 - i;
	adds_up(i, rest, count - 1, stride);
	(void) rows_product(rest, stride);
	return rows_product(i, stride);
}

/* The same for n rows from row i on, which end where the last one of them does */
static inline uint32_t
rows_offset(uint32_t i, uint32_t n, uint32_t count, uint32_t stride)
PROMISE(
	needs(n >= 1 && n <= count && i <= count - n && count <= 1 << 14 && stride <= MOST_ROW_STRIDE)
	writes()
	gives(returned == PRODUCT(i, stride) && (i > 0 || returned == 0))
	gives(PRODUCT(n - 1, stride) <= PRODUCT(count - 1, stride) && returned <= PRODUCT(count - 1, stride) - PRODUCT(n - 1, stride))
)
{
	(void) row_offset(i + n - 1, count, stride);
	adds_up(i, n - 1, i + n - 1, stride);
	(void) rows_product(n - 1, stride);
	return rows_product(i, stride);
}

/* The bytes of a picture with four for each pixel */
/* Proof: products */
static inline uint32_t
picture_size(uint32_t w, uint32_t h)
PROMISE(
	needs(w <= 1 << 13 && h >= 1 && h <= 1 << 13)
	writes()
	gives(returned == 4 * PRODUCT(w, h) && returned == 4 * PRODUCT(h, w) && PRODUCT(w, h) <= 1 << 26)
	gives(returned == PRODUCT(h - 1, 4 * w) + 4 * w && PRODUCT(h - 1, 4 * w) <= 1 << 28)
)
{
	return 4 * w * h;
}

/* The same for longer sides, if it's known that there aren't too many pixels. Proof: products */
static inline uint32_t
known_size(uint32_t w, uint32_t h)
PROMISE(
	needs(w <= 1 << 14 && h >= 1 && h <= 1 << 14 && PRODUCT(w, h) <= 1 << 26)
	writes()
	gives(returned == 4 * PRODUCT(w, h) && returned == 4 * PRODUCT(h, w))
	gives(returned == PRODUCT(h - 1, 4 * w) + 4 * w && PRODUCT(h - 1, 4 * w) <= 1 << 28)
)
{
	return 4 * w * h;
}

/* Rows without a stride are all the same one. Proof: products */
static inline void
stays_there(uint32_t lines)
PROMISE(writes() gives(PRODUCT(lines, 0) == 0))
{
	(void) lines;
}

/* A loop that adds to a sum, which stays between 0 and `most` */
#define COUNTS_SUM(i, limit, sum, most) LOOP(writes(i, sum) keeps((i) >= entered(i) && (i) <= (limit) && (sum) >= 0 && (sum) <= (most)) lessens((limit) - (i)))

/* free() accepts it. */
#define OWNED(p) ((p) == NULL || object(p, 1))
/* In gives(): there are so many bytes more in blocks than before the call, and
 * at no moment there were more than so many of them. The second one says nothing
 * if the sum has more than 64 bits, so callers need no limit for heap_now. */
#define heap_grew(size) (heap_now == before(heap_now) + (size))
#define heap_peak(size) (before(heap_now) > UINT64_MAX - (size) || heap_most <= before(heap_most) || \
	heap_most <= before(heap_now) + (size))
/* For writes(), behind everything else and a semicolon: the object if there
 * is one */
#define IF_ANY(p) (p) != NULL: whole(p)
/* In writes(): all fields of a structure from one to another */
#define FIELDS(p, from, to) bytes(&(p)->from, offsetof(__typeof__(*(p)), to) + sizeof((p)->to) - offsetof(__typeof__(*(p)), from))

/* The proof forgets which object a pointer points into when a loop moves it.
 * But the loop can tell:
 *
 *	WALKS(p);
 *	for (; n > 0; n--, p += 4)
 *	LOOP(writes(n, p) keeps(n >= 0 && n <= entered(n) && WALKED(p, 4 * (entered(n) - n))) lessens(n))
 *	{
 *		AGAIN(p);
 *		...
 *
 * WALKED says how many bytes it is behind the place where it began. */
#ifdef CBMC
#define WALKS(p) const __typeof__(p) p##_began = p
#define WALKED(p, by) (together(p, p##_began) && moved(p, p##_began) == (by))
#else
#define WALKS(p) _Static_assert(sizeof(p), "")
#endif
#define AGAIN(p) remember(p, p##_began)

/* A loop that uses a table relies on something about each entry. Promises say
 * it about table[any_entry] only. This number never changes. But it can be any
 * number, so what is proven about this entry is true for all of them. Such a
 * condition has to read the entry only once, because the solver compares each
 * pair of reads.
 *
 * any_of(p, x) is x, which reads something that depends on the entry p of a
 * table, and changes nothing. If this isn't that entry, x gets any value in
 * the proof, without a look at what it reads: that happens for another value
 * of any_entry. */
#ifdef CBMC
static uint32_t any_entry;
#define any_of(p, x) ({ __typeof__(x) any_; \
	__CPROVER_assert(IS_ENTRY(p), "one of the values of any_entry is this entry"); \
	if (__CPROVER_POINTER_OFFSET(p) == (uint64_t) any_entry * sizeof(*(p))) \
		any_ = (x); \
	any_; })
#define IS_ENTRY(p) (__CPROVER_POINTER_OFFSET(p) % sizeof(*(p)) == 0)
/* p is an entry of a table with so many of them, and n - 1 others follow it. */
#define NEXT_ENTRIES(p, n, table, all) (within(table, p, (table) + ((all) - (n))) && IS_ENTRY(p))
#else
#define any_of(p, x) (x)
#endif

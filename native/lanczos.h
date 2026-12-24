/* Weights of the Lanczos kernel with three lobes, for reductions */
#pragma once
#include <math.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"

enum {
	MOST_SAMPLES = 8192,       /* on a side of a picture */
	MOST_PAIRS = MOST_SAMPLES / 2,
};

/* Two adjacent source samples, or rows, with their weights. The second one
 * may be behind the end, with the weight zero. */
typedef struct {
	int32_t offset;
	int16_t weight[2];
} Pair;

/* A table with the same number of pairs for each new sample. The number of
 * samples is rounded up to a multiple of four. */
#define PADDED(n) (((n) + 3) & ~3)
#define ALL_PAIRS(samples, pairs) PRODUCT(PADDED(samples), pairs)
#define TABLE_BYTES(samples, pairs) (sizeof(Pair) * ALL_PAIRS(samples, pairs))
#define PAIR_TABLE(table, samples, pairs) (ALL_PAIRS(samples, pairs) >= 1 && ALL_PAIRS(samples, pairs) <= 1 << 25 && \
	object(table, TABLE_BYTES(samples, pairs)))
/* The offsets in a table are inside of a source with this number of samples,
 * which have so many bytes. */
#define PLACED(table, all, from, size) \
	(any_entry >= (all) || (uint32_t) (table)[any_entry].offset <= ((from) - 1) * (size))

typedef struct {
	int from, to;              /* numbers of samples in the source and the result */
	int one;                   /* the sum of the weights of a new sample */
	double first, step;        /* the center of the first new sample, and from there to the next */
	double scale;              /* source samples per new one, but at least one */
	int period, shift;         /* new samples until the weights repeat, and the source samples below them */
} Lanczos;

/* What the proofs have to know about it */
#define AXIS(a) ((a).from >= 1 && (a).from <= MOST_SAMPLES && (a).to >= 1 && (a).to <= MOST_SAMPLES && \
	(a).period >= 1 && (a).shift >= 0)

/* Samples from start on. The one at the end isn't one of them. */
typedef struct {
	int start, end;
} Window;

static inline int
between(int low, int v, int high)
{
	return v < low ? low : v < high ? v : high;
}

/* A new sample takes num / den of the source. The part `before` of the first
 * one is in front of the picture. */
Lanczos lanczos_axis(int from, int to, int num, int den, double before, int one)
PROMISE(
	needs(from >= 1 && from <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES && num >= 1 && den >= 1)
	writes()
	gives(AXIS(returned) && returned.from == from && returned.to == to)
);

/* Where the middle of new sample i is in the source */
static inline double
center(const Lanczos *a, int i)
{
	return a->first + i * a->step;
}

/* As integers, inside of the source. A window has at least one sample, and
 * at most as many as the table has room for. That is true anyway, but it would
 * be hard to prove, and the safety of memory relies on it. */
static inline Window
limited_window(double start, double end, int from, int most)
PROMISE(
	needs(from >= 1 && from <= MOST_SAMPLES && most >= 1)
	writes()
	gives(returned.start >= 0 && returned.start < returned.end && returned.end <= from)
	gives(returned.end - returned.start <= most)
)
{
	const int last = end >= from ? from : end > 1 ? (int) end : 1;
	const int least = last > most ? last - most : 0;
	return (Window) { start >= last ? last - 1 : start > least ? (int) start : least, last };
}

static inline Window
lanczos_window(const Lanczos *a, int i, int pairs)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && i >= 0 && i < a->to && pairs >= 1 && pairs <= MOST_PAIRS)
	writes()
	gives(returned.start >= 0 && returned.start < returned.end && returned.end <= a->from)
	gives(returned.end - returned.start <= 2 * pairs)
)
{
	const double middle = center(a, i), radius = 3 * a->scale;
	return limited_window(ceil(middle - radius), floor(middle + radius) + 1, a->from, 2 * pairs);
}

/* The source samples which are part of new sample i, whose table has so many
 * pairs for each one. They don't begin in front of `first`, where those of the
 * sample before begin. Behind the last new sample, this ends with a source
 * sample that doesn't exist. */
static inline Window
next_window(const Lanczos *a, int i, int pairs, int first)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && i >= 0 && i <= a->to && pairs >= 1 && pairs <= MOST_PAIRS)
	needs(first >= 0 && first <= a->from)
	writes()
	gives(returned.start >= first && returned.start < returned.end && returned.end - returned.start <= 2 * pairs)
	gives(returned.end <= a->from + 1 && (i < a->to || returned.start == a->from))
)
{
	if (i == a->to)
		return (Window) { a->from, a->from + 1 };
	const Window w = lanczos_window(a, i, pairs);
	const int start = w.start > first ? w.start : first;
	return (Window) { start, w.end > start ? w.end : start + 1 };
}

/* Make a table. Returns the number of pairs for each new sample, or 0 if
 * memory runs out. */
int lanczos_table(const Lanczos *a, Pair **out)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && object(out, sizeof(*out)))
	writes(pointer(*out), heap)
	gives(returned >= 0 && returned <= MOST_PAIRS)
	gives(returned ? PAIR_TABLE(*out, a->to, returned) : *out == NULL)
	gives(returned == 0 || (heap_grew(TABLE_BYTES(a->to, returned)) && heap_peak(TABLE_BYTES(a->to, returned))))
);

/* Change all offsets in a table from samples to bytes. */
void place_pairs(Pair *table, int all, int from, int size)
PROMISE(
	needs(all >= 0 && all <= 1 << 25 && from >= 1 && from <= MOST_SAMPLES && size >= 1 && size <= 8)
	needs(object(table, sizeof(Pair) * all))
	writes(whole(table))
	gives(PLACED(table, all, from, size))
);

int common_divisor(int a, int b)
PROMISE(needs(a >= 1 && b >= 1) writes() gives(returned >= 1 && returned <= before(b)));

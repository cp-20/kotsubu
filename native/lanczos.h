/* Weights of the Lanczos kernel with three lobes, for reductions, and of a shorter one that takes less time */
#pragma once
#include <math.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"
#include "planned.h"

enum {
	MOST_PAIRS = MOST_SOURCE / 2,
	MOST_BLOCK = 11,           /* samples in a block, because the sums of 11 x 11 pixels have 16 bits */
};

/* In promises: resizable() in geometry.h. No side can grow, and the proofs show that nothing else is refused as long as
 * there is memory. */
/* Each new sample can have so many of the source. The tables of weights and their plans count with that. */
#define NOT_TOO_SMALL(from, to) ((from) <= MOST_SAMPLES * (to))
#define REDUCES(w, h, out_w, out_h) ((out_w) >= 1 && (out_w) <= (w) && (out_w) <= MOST_SAMPLES && (w) <= MOST_SOURCE && NOT_TOO_SMALL(w, out_w) && \
	(out_h) >= 1 && (out_h) <= (h) && (out_h) <= MOST_SAMPLES && (h) <= MOST_SOURCE && NOT_TOO_SMALL(h, out_h))
/* The same for an animation, whose canvas can't be so large */
#define CANVAS_REDUCES(w, h, out_w, out_h) ((out_w) >= 1 && (out_w) <= (w) && (w) <= MOST_SAMPLES && (out_h) >= 1 && (out_h) <= (h) && (h) <= MOST_SAMPLES)
#define RESIZABLE(w, h, out_w, out_h, orientation, pad_x, pad_y) (REDUCES(w, h, out_w, out_h) && (orientation) >= 1 && (orientation) <= 8 && \
	(pad_x) >= 0 && (pad_x) <= 7 && (pad_y) >= 0 && (pad_y) <= 7)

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
#define PAIR_TABLE(table, samples, pairs) (ALL_PAIRS(samples, pairs) >= 1 && ALL_PAIRS(samples, pairs) <= 1 << 26 && \
	object(table, TABLE_BYTES(samples, pairs)))
/* The offsets in a table are inside of a source with this number of samples,
 * which have so many bytes. */
#define PLACED(table, all, from, size) \
	(any_entry >= (all) || (uint32_t) (table)[any_entry].offset <= ((from) - 1) * (size))

/* Rows of a picture with nothing behind the last one */
#define SOURCE_ROWS(rows, stride, count, w) ((count) >= 0 && (count) <= MOST_SOURCE && (stride) <= MOST_ROW_STRIDE && \
	((count) == 0 || (BEFORE_LAST(stride, count) <= 1 << 29 && object(rows, BEFORE_LAST(stride, count) + 4 * (w)))))
#define BEFORE_LAST(stride, count) ((count) <= 1 ? 0 : PRODUCT((count) - 1, stride))

typedef struct {
	int from, to;              /* numbers of samples in the source and the result */
	int one;                   /* the sum of the weights of a new sample */
	int lobes;                 /* The kernel ends so many new samples away: three for Lanczos, two for the short one. */
	int even;                  /* all samples have the same number of pairs, one behind the other from an even sample on */
	double first, step;        /* the center of the first new sample, and from there to the next */
	double scale;              /* source samples per new one, but at least one */
	double lack;               /* The first and the last sample are blocks that lack this part, see block_out(). */
	int period, shift;         /* new samples until the weights repeat, and the source samples below them */
	int whole;                 /* complete source samples in a step, or half of all of them if those are fewer */
} Lanczos;

/* What the proofs have to know about it */
#define AXIS(a) ((a).from >= 1 && (a).from <= MOST_SOURCE && (a).to >= 1 && (a).to <= MOST_SAMPLES && \
	(a).period >= 1 && (a).shift >= 0 && (a).lack >= 0 && (a).lack < 1 && (a).whole >= 0 && (a).whole <= (a).from / 2 && \
	((a).lobes == 2 || (a).lobes == 3))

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
	needs(from >= 1 && from <= MOST_SOURCE && to >= 1 && to <= MOST_SAMPLES && num >= 1 && den >= 1)
	writes()
	gives(AXIS(returned) && returned.from == from && returned.to == to && returned.period <= den && returned.shift <= num && returned.whole <= num / den)
);

/* Where the middle of new sample i is in the source */
static inline double
center(const Lanczos *a, int i)
{
	return a->first + i * a->step;
}

/* ---- Blocks ---- */

/* How many blocks there are for so many samples. If they are too long, both ends lack the same,
 * so symmetric pictures stay symmetric. That is possible because an odd number of samples only
 * gets blocks with an odd side: then the numbers of blocks and samples are both odd, or both even. */
static inline int
block_count(int samples, int block)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SOURCE && block >= 1 && block <= MOST_BLOCK)
	writes()
	gives(returned >= 1 && returned <= samples && (block == 1 ? returned == samples : returned <= MOST_SOURCE / 2 && 2 * returned <= samples + 2))
	gives(returned * block >= samples && returned * block < samples + 2 * block)
)
{
	const int n = (samples + block - 1) / block;
	return n + (block & (n ^ samples) & 1);
}

/* So many samples are missing in the first block, and in the last one. */
static inline int
block_out(int samples, int block, int blocks)
{
	return (blocks * block - samples) / 2;
}

/* The first sample of block i, or the end of the last block for i = `blocks` */
static inline int
block_start(int samples, int block, int blocks, int i)
PROMISE(
	needs(samples >= 1 && samples <= MOST_SOURCE && block >= 1 && block <= MOST_BLOCK && blocks >= 1 && blocks <= samples && i >= 0 && i <= blocks)
	writes()
	gives(returned >= 0 && returned <= samples)
)
{
	return between(0, i * block - block_out(samples, block, blocks), samples);
}

/* ---- Windows ---- */

/* As integers, inside of the source. A window has at least one sample, and
 * at most as many as the table has room for. That is true anyway, but it would
 * be hard to prove, and the safety of memory relies on it. */
static inline Window
limited_window(double start, double end, int from, int most)
PROMISE(
	needs(from >= 1 && from <= MOST_SOURCE && most >= 1)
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
	/* The middle of a block that lacks a part is further inside. */
	const double start = center(a, i) - a->lobes * a->scale, end = center(a, i) + a->lobes * a->scale, inside = a->lack / 2;
	Window w = limited_window(start < inside ? 0 : ceil(start), end > a->from - 1 - inside ? a->from : floor(end) + 1, a->from, 2 * pairs);
	if (a->even) {
		const int last = (a->from + 1 & ~1) - 2 * pairs, start = w.start & ~1;
		w.start = between(w.end > 2 * pairs ? w.end - 2 * pairs : 0, start < last ? start : last, w.start);
	}
	return w;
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

/* Let all pairs begin with an even sample, and follow each other inside of the source. The
 * first samples can have the weight zero. */
static inline Lanczos
even_pairs(Lanczos a)
{
	const int times = 1 + (a.shift & 1);
	a.even = 1;
	a.period *= times;
	a.shift *= times;
	return a;
}

/* The same with another number of lobes, 2 or 3 */
static inline Lanczos
with_lobes(Lanczos a, int lobes)
{
	a.lobes = lobes;
	return a;
}

/* Make a table. Returns the number of pairs for each new sample, or 0 if
 * memory runs out. */
int lanczos_table(const Lanczos *a, Pair **out)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && object(out, sizeof(*out)))
	writes(pointer(*out), heap)
	gives(returned >= 0 && returned <= MOST_PAIRS && returned <= PLAN_LANCZOS_EACH(a->whole))
	gives(returned ? PAIR_TABLE(*out, a->to, returned) : *out == NULL && heap_can_fail)
	gives(returned == 0 || (heap_grew(TABLE_BYTES(a->to, returned)) && heap_peak(TABLE_BYTES(a->to, returned))))
	gives(2 * returned <= a->from + 1)
);

/* Change all offsets in a table from samples to bytes. */
void place_pairs(Pair *table, int all, int from, int size)
PROMISE(
	needs(all >= 0 && all <= 1 << 26 && from >= 1 && from <= MOST_SOURCE && size >= 1 && size <= 8)
	needs(object(table, sizeof(Pair) * all))
	writes(whole(table))
	gives(PLACED(table, all, from, size))
);

int common_divisor(int a, int b)
PROMISE(needs(a >= 1 && b >= 1) writes() gives(returned >= 1 && returned <= before(b)));

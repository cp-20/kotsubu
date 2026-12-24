/* The loop filter of VP8, which smooths the edges of macroblocks and of the small
 * squares in them (RFC 6386, 15). */
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include "../simd.h"

/* What it does with a macroblock */
typedef struct {
	int level;                   /* 0 to 63. Nothing changes for 0. */
	int interior;                /* the largest difference between two neighbours on one side */
	int rough;                   /* The two samples next to the edge change more if there are larger differences. */
} Smoothing;

/* 15.2 to 15.4, for key frames */
static Smoothing
smoothing_of(int level, int sharpness)
{
	int interior = level >> (sharpness > 4 ? 2 : sharpness > 0);
	if (sharpness && interior > 9 - sharpness)
		interior = 9 - sharpness;
	return (Smoothing) { level, interior ? interior : 1, level >= 40 ? 2 : level >= 15 };
}

/* The nearest number with 8 bits */
static int
nearest8(int v)
{
	return v < -128 ? -128 : v > 127 ? 127 : v;
}

/* Samples count from 128 in the filters. */
static int
signed_sample(uint8_t v)
{
	return v - 128;
}

static void
change_sample(uint8_t *p, int by)
{
	*p = nearest8(signed_sample(*p) + by) + 128;
}

/* Change both samples at an edge. The one at p[0] is the first one behind it. */
static int
smooth_two(uint8_t *p, int step, int outer)
{
	const int p1 = signed_sample(p[-2 * step]), p0 = signed_sample(p[-step]);
	const int q0 = signed_sample(p[0]), q1 = signed_sample(p[step]);
	const int a = nearest8((outer ? nearest8(p1 - q1) : 0) + 3 * (q0 - p0));
	const int by = nearest8(a + 4) >> 3;
	change_sample(p, -by);
	change_sample(p - step, nearest8(a + 3) >> 3);
	return by;
}

static int
difference(const uint8_t *p, int a, int b)
{
	return abs(p[a] - p[b]);
}

/* Is the difference at the edge small enough to be a fault of the compression? */
static int
is_flat(const uint8_t *p, int step, int limit)
{
	return 2 * difference(p, -step, 0) + difference(p, -2 * step, step) / 2 <= limit;
}

/* Smooth an edge with `count` samples, which are `along` bytes apart. The other
 * side of the edge is `step` bytes in front of them. */
static void
smooth_simple(uint8_t *p, int step, int along, int count, int limit)
{
	for (; count--; p += along)
		if (is_flat(p, step, limit))
			smooth_two(p, step, 1);
}

static void
smooth_edge(uint8_t *p, int step, int along, int count, int limit, const Smoothing *s, int inner)
{
	for (; count--; p += along) {
		if (!is_flat(p, step, limit))
			continue;
		int most = 0;
		for (int i = 1; i < 4; i++) {
			const int before = difference(p, -(i + 1) * step, -i * step), behind = difference(p, i * step, (i - 1) * step);
			most = before > most ? before : most;
			most = behind > most ? behind : most;
		}
		if (most > s->interior)
			continue;
		const int rough = difference(p, -2 * step, -step) > s->rough || difference(p, step, 0) > s->rough;
		if (inner) {
			const int by = (smooth_two(p, step, rough) + 1) >> 1;
			if (!rough) {
				change_sample(p + step, -by);
				change_sample(p - 2 * step, by);
			}
		}
		else if (rough)
			smooth_two(p, step, 1);
		else {
			const int w = nearest8(nearest8(signed_sample(p[-2 * step]) - signed_sample(p[step])) +
				3 * (signed_sample(p[0]) - signed_sample(p[-step])));
			for (int i = 0; i < 3; i++) {
				const int by = nearest8((9 * (3 - i) * w + 63) >> 7);
				change_sample(p + i * step, -by);
				change_sample(p - (i + 1) * step, by);
			}
		}
	}
}

/* Smooth the edges in a plane of a macroblock with size x size samples: the one
 * on the left, those inside from left to right, then the one above, and those
 * inside from top to bottom. */
static void
smooth_macroblock(uint8_t *p, int stride, int size, const Smoothing *s, int simple, int has_left, int has_above, int inside)
{
	const int inner = 2 * s->level + s->interior, outer = inner + 4;
	for (int turn = 0; turn < 2; turn++) {
		const int step = turn ? stride : 1, along = turn ? 1 : stride;
		for (int i = 0; i < (inside ? size : 1); i += 4) {
			if (!i && !(turn ? has_above : has_left))
				continue;
			if (simple)
				smooth_simple(p + i * step, step, along, size, i ? inner : outer);
			else
				smooth_edge(p + i * step, step, along, size, i ? inner : outer, s, i > 0);
		}
	}
}

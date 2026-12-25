/* What judge.mjs gets from C: a block of numbers with four bytes and of samples, as
 * proofs/Judge.lean reads them. The number of bytes behind this one comes first. */
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "../../lanczos.h"
#include "../../planes.h"

enum { AVERAGE, LANCZOS, TWO_POINTS };

typedef struct {
	uint8_t *data;
	size_t size, room;
} Evidence;

static inline void
put(Evidence *b, const void *data, size_t n)
{
	if (!b->data)
		b->size = 4;               /* finish_block() writes them */
	if (b->room < b->size + n) {
		b->room = 2 * (b->size + n);
		if (!(b->data = realloc(b->data, b->room)))
			abort();
	}
	memcpy(b->data + b->size, data, n);
	b->size += n;
}

static inline void
put_number(Evidence *b, int32_t n)
{
	put(b, &n, sizeof(n));
}

/* How much each of n old samples counts for a new one: the first that does, how many there are up to
 * the last one, and their weights */
static inline void
put_weights(Evidence *b, const int32_t *weights, int n)
{
	int first = 0, end = n;
	while (first < n && !weights[first])
		first++;
	while (end > first && !weights[end - 1])
		end--;
	put_number(b, first);
	put_number(b, end - first);
	put(b, weights + first, sizeof(*weights) * (end - first));
}

/* All those in a table, for `to` new samples */
static inline void
put_table(Evidence *b, const Pair *table, int pairs, int from, int to)
{
	int32_t *const row = malloc(sizeof(*row) * from);
	put_number(b, to);
	for (int i = 0; i < to; i++) {
		memset(row, 0, sizeof(*row) * from);
		for (const Pair *p = table + i * pairs; p < table + (i + 1) * pairs; p++)
			for (int k = 0; k < 2; k++)
				if (p->weight[k])
					row[p->offset + k] += p->weight[k];
		put_weights(b, row, from);
	}
	free(row);
}

/* All those in a table for two of n new samples at a time. flip: the result goes the other way. Nothing
 * may count that is behind the last source sample. */
static inline void
put_twos(Evidence *b, const Twos *t, int n, int from, int flip)
{
	const int room = from + 2 * t->pairs;
	int32_t *const row = malloc(sizeof(*row) * room);
	put_number(b, n);
	for (int i = 0; i < n; i++) {
		const int to = flip ? n - 1 - i : i;
		memset(row, 0, sizeof(*row) * room);
		for (int k = 0; k < 2 * t->pairs; k++)
			row[t->windows[to / 2].start + k] += t->weights[to / 2 * t->pairs + k / 2].weight[to & 1][k & 1];
		put_weights(b, row, room);
	}
	free(row);
}

/* How a plane gets smaller */
static inline void
put_reduction(Evidence *b, const Plane *p)
{
	put_number(b, LANCZOS);
	if (p->copy) {
		for (int k = 0; k < 2; k++) {
			const int n = k ? p->h : p->w;
			put_number(b, n);
			for (int i = 0; i < n; i++) {
				put_number(b, i);
				put_number(b, 1);
				put_number(b, 1 << 14);
			}
		}
		return;
	}
	put_twos(b, &p->across, p->w, p->from, p->mirror);
	put_twos(b, &p->down, p->h, p->y.from, p->flip);
}

/* Brightness and both colors of a picture with w × h pixels, as the writers for WebP and JPEG files take them. Here
 * the sides become multiples of these numbers. The last column and row go on there. */
static inline void
put_planes(Evidence *b, const uint8_t *planes, int w, int h, int whole_colors, int side, int color_side)
{
	const int stride = ROUND_UP(w, 16), all = stride * ROUND_UP(h, 16);
	for (int i = 0; i < 3; i++) {
		const int half = i && !whole_colors, multiple = i ? color_side : side;
		const int columns = ROUND_UP((w + half) >> half, multiple), rows = ROUND_UP((h + half) >> half, multiple);
		put_number(b, columns);
		put_number(b, rows);
		for (int y = 0; y < rows; y++)
			put(b, planes + y * (stride >> half), columns);
		planes += all >> 2 * half;
	}
}

static inline uint8_t *
finish_block(Evidence *b)
{
	const int32_t size = b->size - 4;
	memcpy(b->data, &size, 4);
	return b->data;
}

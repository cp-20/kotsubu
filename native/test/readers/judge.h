/* What judge.mjs gets from C: a block of numbers with four bytes and of samples, as
 * proofs/Judge.lean reads them. The number of bytes behind this one comes first. */
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "../../lanczos.h"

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

static inline uint8_t *
finish_block(Evidence *b)
{
	const int32_t size = b->size - 4;
	memcpy(b->data, &size, 4);
	return b->data;
}

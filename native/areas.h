/* Weights of area averages, for reductions */
#pragma once
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "planned.h"

/* All source samples which are completely below a new one have the same
 * weight. Those at both ends can have less, and only these are rounded. A mean
 * is divided by the real sum of its weights. So it's wrong by at most half a
 * unit for each end, however many samples there are. */
typedef struct {
	int src, dst;              /* numbers of samples */
	int points;                /* of a new sample, or zero for all of it */
	int whole;                 /* the weight of a complete source sample, or of a point */
	int most;                  /* no sum of the weights of a new sample is larger */
} Areas;
#define AREAS(a) ((a).dst >= 1 && (a).dst <= (a).src && (a).src <= MOST_SAMPLES && ((a).points == 0 || (a).points == 2) && \
	(a).whole >= 1 && (a).whole <= (a).most && (a).most <= 1 << 14)

/* The weights of a new sample have a sum of up to `most`. They are exact if
 * most is at least src. With grid, a reduction of more than two takes only two
 * points: the middle of each half. */
Areas areas_axis(int src, int dst, int grid, int most)
PROMISE(
	needs(dst >= 1 && dst <= src && src <= MOST_SAMPLES && most >= 4 && most <= 1 << 14)
	writes()
	gives(AREAS(returned) && returned.src == src && returned.dst == dst && returned.most == most)
);
/* The source samples which are part of new sample i */
Window areas_window(const Areas *a, int i)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a) && i >= 0 && i < a->dst)
	writes()
	gives(returned.start >= 0 && returned.start < returned.end && returned.end <= a->src)
);
/* The weight of source sample j for new sample i, whose other samples that
 * are already known have weights with this sum */
int areas_weight(const Areas *a, int i, int j, int sum)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a) && i >= 0 && i < a->dst && j >= 0 && j < a->src && sum >= 0 && sum <= a->most)
	writes()
	gives(returned >= 0 && returned <= a->most - sum)
);
/* The sum of exact weights */
int areas_sum(const Areas *a)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a))
	writes()
	gives(returned >= 1 && returned <= a->most)
);
/* Are sums of up to 254 precise enough? Then the end samples change a mean by
 * at most 1 / 190 of the difference between the darkest and the lightest
 * sample. */
int areas_fit(int src, int dst)
PROMISE(needs(dst >= 0 && dst <= 1 << 20) writes());
/* A table like that from lanczos_table() */
int areas_table(const Areas *a, Pair **out)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a) && object(out, sizeof(*out)))
	writes(pointer(*out), heap)
	gives(returned >= 0 && returned <= MOST_PAIRS && returned <= PLAN_AREA_EACH(a->src / a->dst))
	gives(returned ? PAIR_TABLE(*out, a->dst, returned) : *out == NULL && heap_can_fail)
	gives(returned == 0 || (heap_grew(TABLE_BYTES(a->dst, returned)) && heap_peak(TABLE_BYTES(a->dst, returned))))
);

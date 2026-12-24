/* Weights of area averages, for reductions */
#pragma once
#include "lanczos.h"

/* All source samples which are completely below a new one have the same
 * weight. Those at both ends can have less, and only these are rounded. A mean
 * is divided by the real sum of its weights. So it's wrong by at most half a
 * unit for each end, however many samples there are. */
typedef struct {
	int src, dst;              /* numbers of samples */
	int points;                /* of a new sample, or zero for all of it */
	int whole;                 /* the weight of a complete source sample, or of a point */
} Areas;

/* The weights of a new sample have a sum of up to `most`. They are exact if
 * most is at least src. With grid, a reduction of more than two takes only two
 * points: the middle of each half. */
Areas areas_axis(int src, int dst, int grid, int most);
/* The source samples which are part of new sample i, and their weights */
int areas_start(const Areas *a, int i);
int areas_end(const Areas *a, int i);
int areas_weight(const Areas *a, int i, int j);
/* The sum of exact weights */
int areas_sum(const Areas *a);
/* Are sums of up to 254 precise enough? Then the end samples change a mean by
 * at most 1 / 190 of the difference between the darkest and the lightest
 * sample. */
int areas_fit(int src, int dst);
/* A table like that from lanczos_table() */
int areas_table(const Areas *a, Pair **out);

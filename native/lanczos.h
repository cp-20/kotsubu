/* Weights of the Lanczos kernel with three lobes, for reductions */
#pragma once
#include <stdint.h>

/* Two adjacent source samples, or rows, with their weights. The second one
 * may be behind the end, with the weight zero. */
typedef struct {
	int32_t offset;
	int16_t weight[2];
} Pair;

typedef struct {
	int from, to;              /* numbers of samples in the source and the result */
	int one;                   /* the sum of the weights of a new sample */
	double first, step;        /* the center of the first new sample, and from there to the next */
	double scale;              /* source samples per new one, but at least one */
	int period, shift;         /* new samples until the weights repeat, and the source samples below them */
} Lanczos;

/* A new sample takes num / den of the source. The part `before` of the first
 * one is in front of the picture. */
Lanczos lanczos_axis(int from, int to, int num, int den, double before, int one);
/* The source samples which are part of new sample i */
int lanczos_start(const Lanczos *a, int i);
int lanczos_end(const Lanczos *a, int i);
/* A table with the same number of pairs for each new sample. Its length is a
 * multiple of four samples. Returns this number, or 0 if memory runs out. */
int lanczos_table(const Lanczos *a, Pair **out);

int common_divisor(int a, int b);

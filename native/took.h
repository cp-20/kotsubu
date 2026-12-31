/* How long a conversion takes, as far as somebody can tell this before it ends. Workers have no clock for that. */
#pragma once
#include "options.h"
#include <math.h>

/* What a conversion to WebP may take, in ms on an AMD EPYC 9V74. These are the 10 ms of Workers Free. All limits for more work in such a
 * file are this and what each estimate needs as a margin. A caller with more or less time than 10 ms gets so many times as much of
 * each limit, here, in format-choice.c and in ../src/engine: see TIMES_USUAL. That never makes a conversion fail. */
#define TIME_LIMIT 4.4f

typedef struct {
	float ms;                    /* without any new pixel, or 0 if nobody knows */
	float each;                  /* and for a new pixel */
	float more;                  /* the time that there is besides the usual one, see more_time() */
} Took;

/* 0 for the usual 10 ms, 1 for 20 ms, INFINITY for no limit */
static inline float
more_time(int ways)
{
	return TIME_IN(ways) == NO_LIMIT ? INFINITY : TIME_IN(ways) ? TIME_IN(ways) / 100.0f - 1 : 0;
}

/* How many times the usual limits */
#define TIMES_USUAL(more) (1 + (more))

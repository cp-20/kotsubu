/* Shared by the checks of the native code. They run in Node with the
 * sanitizers of Clang, see run.sh. */
#pragma once
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t seed = 88172645463325252;

/* A random number below n */
static inline unsigned
some(unsigned n)
{
	seed ^= seed << 13;
	seed ^= seed >> 7;
	seed ^= seed << 17;
	return (unsigned) (seed >> 11) % n;
}

static inline int
smaller(int a, int b)
{
	return a < b ? a : b;
}

/* A test can define more options for the address sanitizer before it includes this file. */
#ifndef SANITIZER_OPTIONS
#define SANITIZER_OPTIONS ""
#endif
/* Sizes in damaged headers can be huge. malloc() then has to return NULL, as usual. */
const char *__asan_default_options(void);
const char *
__asan_default_options(void)
{
	return "allocator_may_return_null=1:" SANITIZER_OPTIONS;
}

static long failures;

/* Count a failure, and print the first ones. */
static __attribute__((format(printf, 1, 2))) void
fail(const char *format, ...)
{
	if (failures++ >= 10)
		return;
	va_list args;
	va_start(args, format);
	vprintf(format, args);
	va_end(args);
	putchar('\n');
}

/* How far results are from the exact values */
typedef struct {
	double most, squares;
	long count;
} Error;

static inline double
add_error(Error *e, double difference)
{
	const double d = fabs(difference);
	if (d > e->most)
		e->most = d;
	e->squares += d * d;
	e->count++;
	return d;
}

static inline double
root_mean_square(const Error *e)
{
	return e->count ? sqrt(e->squares / e->count) : 0;
}

/* The number of rounds: usage: CHECK [ROUNDS [SEED]] */
static inline int
rounds(int argc, char **argv, int usual)
{
	if (argc > 2)
		seed += strtoull(argv[2], NULL, 10) * 0x9e3779b97f4a7c15;
	return argc > 1 ? atoi(argv[1]) : usual;
}

static inline int
finish(void)
{
	if (failures)
		printf("%ld failures\n", failures);
	return failures != 0;
}

/* What the proofs assume about the C library. CBMC knows the other functions. */
#include <stddef.h>
#include "contracts.h"

double nondet_double(void);
float nondet_float(void);
uint64_t heap_now, heap_most;

/* Their results don't matter for memory, only that they are numbers. */
double
sin(double x)
{
	(void) x;
	return nondet_double();
}

double
cos(double x)
{
	(void) x;
	return nondet_double();
}

double
hypot(double x, double y)
{
	(void) x;
	(void) y;
	return nondet_double();
}

float
cbrtf(float x)
{
	(void) x;
	return nondet_float();
}

/* The headers of this computer declare it with 64 bits for the size. */
int
memcmp(const void *a, const void *b, __SIZE_TYPE__ n)
{
	const unsigned char *p = a, *q = b;
	for (__SIZE_TYPE__ i = 0; i < n; i++)
	COUNTS(i, n)
		if (p[i] != q[i])
			return p[i] - q[i];
	return 0;
}

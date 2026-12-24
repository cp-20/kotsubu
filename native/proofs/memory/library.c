/* What the proofs assume about the C library */
#include <stddef.h>
#include "contracts.h"

double nondet_double(void);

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

int
memcmp(const void *a, const void *b, size_t n)
{
	const unsigned char *p = a, *q = b;
	for (size_t i = 0; i < n; i++)
	COUNTS(i, n)
		if (p[i] != q[i])
			return p[i] - q[i];
	return 0;
}

/* What the proofs assume about the C library. CBMC knows the other functions. */
#include <stddef.h>
#include "contracts.h"

double nondet_double(void);
float nondet_float(void);
uint64_t heap_now, heap_most;
int heap_can_fail;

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

/* Only these limits of a root matter. */
double
sqrt(double x)
{
	const double root = nondet_double();
	__CPROVER_assume(!(x >= 0) || (root >= 0 && (root <= 1e3 || x > 1e6) && (root <= 1e6 || x > 1e12)));
	return root;
}

double
hypot(double x, double y)
{
	(void) x, (void) y;
	return nondet_double();
}

double
pow(double x, double y)
{
	(void) x, (void) y;
	return nondet_double();
}

double
exp(double x)
{
	(void) x;
	return nondet_double();
}

double
exp2(double x)
{
	(void) x;
	return nondet_double();
}

float
sqrtf(float x)
{
	(void) x;
	return nondet_float();
}

float
powf(float x, float y)
{
	(void) x, (void) y;
	return nondet_float();
}

float
log2f(float x)
{
	(void) x;
	return nondet_float();
}

double
fmod(double x, double y)
{
	(void) x, (void) y;
	return nondet_double();
}

double
atan2(double y, double x)
{
	(void) y, (void) x;
	return nondet_double();
}

float
cbrtf(float x)
{
	(void) x;
	return nondet_float();
}

/* The headers of this computer declare it with 64 bits for the size. Proofs know about up to three equal bytes: the start of a JPEG file. */
int
memcmp(const void *a, const void *b, __SIZE_TYPE__ n)
{
	const unsigned char *p = a, *q = b;
	if (n > 0 && p[0] != q[0])
		return p[0] - q[0];
	if (n > 1 && p[1] != q[1])
		return p[1] - q[1];
	if (n > 2 && p[2] != q[2])
		return p[2] - q[2];
	for (__SIZE_TYPE__ i = n < 3 ? n : 3; i < n; i++)
	COUNTS(i, n)
		if (p[i] != q[i])
			return p[i] - q[i];
	return 0;
}

/* If it finds nothing, the byte isn't at any_found, which can be any place. */
extern int any_found;
void *
memchr(const void *start, int c, __SIZE_TYPE__ n)
{
	const unsigned char *p = start;
	for (__SIZE_TYPE__ i = 0; i < n; i++)
	LOOP(
		writes(i)
		keeps(i <= n && (any_found < 0 || (__SIZE_TYPE__) any_found >= i || p[any_found] != (unsigned char) c))
		lessens(n - i)
	)
		if (p[i] == (unsigned char) c)
			return (void *) (p + i);
	return NULL;
}

/* From here on: what memory.c and grow.c use of Emscripten and of the compiler. None of them reads
 * or writes memory that our code can see. */
size_t nondet_size(void);
void *nondet_pointer(void);

/* In pages of 64 KB */
size_t
__builtin_wasm_memory_size(int memory)
{
	(void) memory;
	return nondet_size();
}

size_t
__builtin_wasm_memory_grow(int memory, size_t pages)
{
	(void) memory;
	(void) pages;
	return nondet_size();
}

/* The end of the memory */
void *
sbrk(__INTPTR_TYPE__ more)
{
	(void) more;
	return nondet_pointer();
}

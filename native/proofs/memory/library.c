/* What the proofs assume about libraries, and about our functions without a
 * proof of their own */
#include <stddef.h>
#include <stdlib.h>
#include <zlib.h>
#include "codec.h"
#include "contracts.h"

int nondet_int(void);
double nondet_double(void);
unsigned long nondet_sum(void);

/* Any checksum can be the right one. */
unsigned long
crc32(unsigned long sum, const unsigned char *data, unsigned n)
{
	(void) sum;
	__CPROVER_precondition(__CPROVER_r_ok(data, n), "crc32 reads n bytes");
	return nondet_sum();
}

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

void
WebPFree(void *p)
{
	free(p);
}

/* ---- codecs.c ---- */

void
free_source(Image *image)
{
	free(image->src);
	image->src = NULL;
}

void
free_frame(Image *image)
{
	free(image->frame);
	image->frame = NULL;
}

/* A picture that it can read has a frame for all of its pixels. */
int
decode_still(Image *image)
{
	__CPROVER_precondition(__CPROVER_r_ok(image->src, image->len), "decode_still reads the file");
	const int status = nondet_int(), w = nondet_int(), h = nondet_int();
	if (!status) {
		__CPROVER_assume(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && w * h <= MOST_PIXELS);
		image->width = w;
		image->height = h;
		image->frame = malloc(sizeof(uint32_t) * (w * h));
		__CPROVER_assume(image->frame);
	}
	return status;
}

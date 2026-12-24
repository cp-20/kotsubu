/* What the proofs assume about zlib */
#include <zlib.h>

unsigned long nondet_sum(void);

/* Any checksum can be the right one. */
unsigned long
crc32(unsigned long sum, const unsigned char *data, unsigned n)
{
	(void) sum;
	__CPROVER_precondition(__CPROVER_r_ok(data, n), "crc32 reads n bytes");
	return nondet_sum();
}

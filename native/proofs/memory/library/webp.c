/* What the proofs assume about libwebp */
#include <stdlib.h>
#include <webp/types.h>

/* NULL if there is no memory left */
void *
WebPMalloc(size_t size)
{
	return malloc(size);
}

void
WebPFree(void *p)
{
	free(p);
}

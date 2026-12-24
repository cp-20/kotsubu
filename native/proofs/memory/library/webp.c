/* What the proofs assume about libwebp */
#include <stdlib.h>
#include <webp/types.h>

void
WebPFree(void *p)
{
	free(p);
}

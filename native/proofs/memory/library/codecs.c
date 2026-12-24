/* Our own functions in codecs.c, until they have promises */
#include <stdlib.h>
#include "codec.h"

int nondet_int(void);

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

/* A picture that it can read has a frame for all of its pixels. A profile can be there
 * in any case. */
int
decode_still(Image *image)
{
	__CPROVER_precondition(__CPROVER_r_ok(image->src, image->len), "decode_still reads the file");
	const int status = nondet_int(), w = nondet_int(), h = nondet_int(), profile = nondet_int();
	if (profile > 0 && profile <= MOST_PROFILE) {
		image->profile = (WebPData) { malloc(profile), profile };
		__CPROVER_assume(image->profile.bytes);
	}
	if (!status) {
		__CPROVER_assume(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && w * h <= MOST_PIXELS);
		image->width = w;
		image->height = h;
		image->frame = malloc(sizeof(uint32_t) * (w * h));
		__CPROVER_assume(image->frame);
	}
	return status;
}

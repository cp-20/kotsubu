/* The alpha of a frame that only hides whole squares of 4 x 4 pixels, as the payload of an
 * ALPH chunk */
#pragma once
#include <stdint.h>
#include "lines.h"
#include "unseen.h"
#include "vp8l.h"

/* The most bytes for w × h pixels */
#define MASK_BYTES(w, h) (160 + (((h) + 15) >> 4) * (12 * (((w) + 15) >> 4) + 32))

/* Append it. The squares of brightness in `unseen` are transparent, and everything else is opaque.
 * There is at least one of both. Returns 0 if memory runs out. */
#define MASK_OF(unseen, w, h) (VP8L_SIDES(w, h) && PRODUCT(((h) + 15) >> 4, ((w) + 15) >> 4) <= 1 << 18 && \
	object(unseen, sizeof(Unseen) * PRODUCT(((h) + 15) >> 4, ((w) + 15) >> 4)))
int mask_write(const Unseen *unseen, int w, int h, Buffer *out)
PROMISE(
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	needs(MASK_OF(unseen, w, h))
	writes(heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
);

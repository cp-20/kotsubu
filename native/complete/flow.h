/* Decode a growing, contiguous prefix. Only offsets survive a change in
 * the input allocation. A stream belongs to one request, including on
 * cancellation. JS retains the original until the size decision at EOF. */
#pragma once
#include "../codec.h"

typedef struct {
	Image image;
	void *decoder;
	size_t capacity;
	int quality;
	int rows; /* fully decoded scanlines or fully encoded animation frames */
	int ready;
	Settings config;
	Output movie;
} Flow;

/* Only gif.c sees the size of its decoder. */
#ifdef CBMC
extern const size_t gif_decoder_bytes;
#endif
#define GIF_DECODER(f) object((f)->decoder, gif_decoder_bytes)
/* Read all complete frames. The file can move and grow between two calls.
 * Returns an HTTP status, or 0. */
int push_gif(Flow *f)
PROMISE(
	needs(object(f, sizeof(Flow)) && f->image.len <= 1 << 30 && object(f->image.src, f->image.len))
	needs(f->image.filter == NULL && f->image.scratch == NULL && (f->decoder == NULL || GIF_DECODER(f)))
	writes(READS_FILE(&f->image), f->image.frames, f->image.animated, pointer(f->decoder), f->rows, f->ready, f->movie, heap PALETTE_VARIABLES)
	writes(f->decoder != NULL: whole(f->decoder))
);
void drop_gif(Flow *f)
PROMISE(
	needs(object(f, sizeof(Flow)) && GIF_DECODER(f))
	writes(pointer(f->image.frame), whole(f->decoder), heap)
	frees(f->decoder)
);

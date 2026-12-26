/* Decode a growing, contiguous prefix. Only offsets survive a change in
 * the input allocation. A stream belongs to one request, including on
 * cancellation. JS retains the original until the size decision at EOF. */
#pragma once
#include "../codec.h"

typedef struct {
	Image image;
	/* At most one of them reads the file. It goes away with the end of the picture. */
	struct PngReader *png;
	struct JpegReader *jpeg;
	void *gif;
	size_t capacity;             /* so many bytes fit into image.src */
	int rows; /* fully decoded scanlines or fully encoded animation frames */
	int ready;
	int over;                    /* Something was wrong, or the result is written. Nothing is left. */
	Settings config;
	Output movie;
} Flow;

/* Only gif.c sees the size of its decoder. */
#ifdef CBMC
extern const size_t gif_decoder_bytes;
#endif
#define GIF_DECODER(f) object((f)->gif, gif_decoder_bytes)
/* Read all complete frames. The file can move and grow between two calls.
 * Returns an HTTP status, or 0. The only frame of a still picture becomes that of the image. */
int push_gif(Flow *f)
PROMISE(
	needs(object(f, sizeof(Flow)) && !f->ready && f->image.len <= 1 << 28 && object(f->image.src, f->image.len))
	needs(f->image.frame == NULL && f->image.filter == NULL && f->image.scratch == NULL && (f->gif == NULL || GIF_DECODER(f)))
	writes(READS_FILE(&f->image), f->image.frames, f->image.animated, pointer(f->gif), f->rows, f->ready, f->movie, heap PALETTE_VARIABLES)
	writes(f->gif != NULL: whole(f->gif))
	gives(before(f->gif) != NULL ? points(f->gif, before(f->gif)) : missing(f->gif) || GIF_DECODER(f))
	gives(!returned || !f->ready)
	gives(returned || f->ready ? ANY_BLOCK(f->image.scratch) : missing(f->image.scratch))
	gives(returned || f->ready ? ANY_FILTER(f->image.filter) : missing(f->image.filter))
	gives(f->image.animated || (!returned && !f->ready) ? missing(f->image.frame) : f->ready ? FRAME(&f->image) : ANY_BLOCK(f->image.frame))
);
/* Free the decoder. The image stays as it is. */
void drop_gif(Flow *f)
PROMISE(
	needs(object(f, sizeof(Flow)) && GIF_DECODER(f))
	writes(pointer(f->gif), whole(f->gif), heap PALETTE_VARIABLES)
	frees(f->gif)
	gives(missing(f->gif))
);

/* For avif-reader.c: does a file have coefficients that no encoder may write? Then decoders can have different results, see
 * av1-decoder.c. */
#include "../av1/frame.h"
#include "../avif-file.h"
#include <stdlib.h>

int is_wild(const uint8_t *data, size_t size);

static int
is_wild_picture(const AvifFile *f, const AvifPicture *p)
{
	int wild = 0;
	for (int i = 0; !wild && i < p->across * p->down; i++) {
		const uint8_t *data;
		uint8_t *copy = NULL;
		uint32_t size;
		Decoder *d;
		if (!avif_cell(f, p, i, &data, &size, &copy) && !decoder_open(&d, data, size, 0)) {
			while (!decoder_next(d) && d->shown.end < d->frame->h)
				;
			wild = d->largest_sum >= 1 << (limit(d->sequence->bits + 6, 16, 18) - 1);
			decoder_close(d);
		}
		free(copy);
	}
	return wild;
}

int
is_wild(const uint8_t *data, size_t size)
{
	AvifFile f;
	AvifPicture colors, alpha;
	const int wild = !avif_open(&f, data, size) && !avif_colors(&f, &colors) &&
		(is_wild_picture(&f, &colors) || (!avif_alpha(&f, &colors, &alpha) && is_wild_picture(&f, &alpha)));
	avif_close(&f);
	return wild;
}

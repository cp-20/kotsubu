/* The headers which webp-pack.patch and webp-palette.patch add to files of
 * libwebp, next to the functions of the library that they use */

/* Write 16 bits at a time, as in WebAssembly. */
#undef __x86_64__
#include "src/utils/bit_writer_utils.c"
#include "src/dsp/lossless_enc.c"
#include "src/utils/palette.c"
#include "src/utils/utils.c"
#include "webp-pack.h"
#include "webp-palette.h"

/* goto-cc forgets static functions which nothing uses. */
int
use_all(VP8LBitWriter *bw, TokenWriter *local, const HuffmanTreeCode *codes, const PixOrCopy *token, uint32_t *palette)
{
	unsigned len;
	sort_palette(palette, 1);
	return put_token(bw, local, token_bits(codes, token, &len), len) + nearest_color(palette, 0, 1, 0);
}

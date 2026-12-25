/* Instead of the inverse transforms in libjpeg, which only reads JPEG data in TIFF files. Those
 * also turn white into black if a square is far too bright. They call the
 * smallest number of samples per square a scaled size, and it's 1, 2, 4 or 8. */
#include <stdio.h>
#include <jpeglib.h>
#include "jpeg-wide.h"

/* What libjpeg gives them: a part of the picture, the levels of a square, and at
 * least n rows with room for n samples from `left` on */
#define SOME_ROWS(rows, n, size) (object(rows, sizeof(*(rows)) * 8) && object((rows)[0], size) && ((n) < 2 || object((rows)[1], size)) && \
	((n) < 4 || (object((rows)[2], size) && object((rows)[3], size))) && \
	((n) < 8 || (object((rows)[4], size) && object((rows)[5], size) && object((rows)[6], size) && object((rows)[7], size))))
#define FROM_LIBRARY(part, levels, rows, left) \
	(object(part, sizeof(*(part))) && ((part)->quant_table == NULL || object((part)->quant_table, sizeof(JQUANT_TBL))) && \
	((part)->DCT_scaled_size == 1 || (part)->DCT_scaled_size == 2 || (part)->DCT_scaled_size == 4 || (part)->DCT_scaled_size == 8) && \
	object(levels, sizeof(JCOEF) * DCTSIZE2) && (left) <= 1 << 17 && SOME_ROWS(rows, (part)->DCT_scaled_size, sizeof(**(rows)) * ((left) + 8)))
#define ITS_ROWS(rows, n) \
	whole((rows)[0]); (n) > 1: whole((rows)[1]); (n) > 2: whole((rows)[2]), whole((rows)[3]); \
	(n) > 4: whole((rows)[4]), whole((rows)[5]), whole((rows)[6]), whole((rows)[7])

/* A part without any data has no steps. */
static const UINT16 *
steps_of(const jpeg_component_info *part)
{
	static const UINT16 none[DCTSIZE2];
	return part->quant_table ? part->quant_table->quantval : none;
}

/* These two aren't static, so that the prover sees them. Constant sizes give fast
 * loops. */
#define COPY(n) for (int y = 0; y < n; y++) { \
	__typeof__(*rows) const row = rows[y] + left; \
	for (int x = 0; x < n; x++) row[x] = out[n * y + x]; \
}
#define COPY_ALL(n) if (n == 8) COPY(8) else if (n == 4) COPY(4) else if (n == 2) COPY(2) else COPY(1)

void
inverse_samples(j_decompress_ptr c, jpeg_component_info *part, JCOEFPTR levels, JSAMPARRAY rows, JDIMENSION left)
PROMISE(
	needs(FROM_LIBRARY(part, levels, rows, left))
	writes(ITS_ROWS(rows, part->DCT_scaled_size))
)
{
	uint16_t out[DCTSIZE2];
	const int n = part->DCT_scaled_size;
	(void) c;
	wide_samples(levels, steps_of(part), DCTSIZE, n, MAXJSAMPLE, out);
	COPY_ALL(n)
}

void
inverse_samples_12(j_decompress_ptr c, jpeg_component_info *part, JCOEFPTR levels, J12SAMPARRAY rows, JDIMENSION left)
PROMISE(
	needs(FROM_LIBRARY(part, levels, rows, left))
	writes(ITS_ROWS(rows, part->DCT_scaled_size))
)
{
	uint16_t out[DCTSIZE2];
	const int n = part->DCT_scaled_size;
	(void) c;
	wide_samples(levels, steps_of(part), DCTSIZE, n, MAXJ12SAMPLE, out);
	COPY_ALL(n)
}

/* Every function has to be here. Otherwise the linker takes them all from the
 * library, and finds two with the same name. */
#define TRANSFORM(size) \
	void jpeg_idct_##size(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, JSAMPARRAY, JDIMENSION) __attribute__((alias("inverse_samples"))); \
	void jpeg12_idct_##size(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, J12SAMPARRAY, JDIMENSION) __attribute__((alias("inverse_samples_12")))
TRANSFORM(islow); TRANSFORM(ifast); TRANSFORM(float);
TRANSFORM(1x1); TRANSFORM(2x2); TRANSFORM(3x3); TRANSFORM(4x4); TRANSFORM(5x5); TRANSFORM(6x6); TRANSFORM(7x7);
TRANSFORM(9x9); TRANSFORM(10x10); TRANSFORM(11x11); TRANSFORM(12x12); TRANSFORM(13x13); TRANSFORM(14x14); TRANSFORM(15x15); TRANSFORM(16x16);

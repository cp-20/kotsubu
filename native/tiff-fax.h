/* The compressions of fax machines in TIFF files: ITU-T T.4 (groups 3) and T.6 (group 4) */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

enum FaxKind {
	FAX_BYTES, FAX_WORDS,          /* one dimension without separators, each row starts at a new byte or 16-bit word */
	FAX_GROUP3, FAX_GROUP3_2D, FAX_GROUP4,
};

enum {
	FAX_BITS = 13,                 /* the longest code of a run */
	FAX_STEP_BITS = 7,             /* and of a step in two dimensions */
};

typedef struct {
	const uint8_t *in;
	size_t size, bit;              /* of the input, and the next bit */
	enum FaxKind kind;
	int w;
	int separated;                 /* There is a separator (EOL) in front of each row. */
	int row, ended;
	/* The places where the color changes in the last row and in the next one, which both
	 * begin with white, and how many there are in the next one. The width follows them. */
	int *above, *here;
	int changes;
	/* The runs of white and black for the next bits: their length * 16 + the bits of the
	 * code, or 0 if there is no such code */
	uint16_t runs[2][1 << FAX_BITS];
	/* What the next bits say in two dimensions: the step * 16 + the bits of its code, or 0 */
	uint8_t steps[1 << FAX_STEP_BITS];
} TiffFax;

TiffFax *tiff_fax_new(enum FaxKind kind, int w);
void tiff_fax_free(TiffFax *z);
void tiff_fax_start(TiffFax *z, const uint8_t *in, size_t size);

/* Decode a row to (w + 7) / 8 bytes, whose bits are 0 for white. Returns 0 if the data is damaged. */
int tiff_fax_row(TiffFax *z, uint8_t *out);

/* The compressions of fax machines in TIFF files: ITU-T T.4 (groups 3) and T.6 (group 4) */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "planned.h"
#include "lines.h"

enum FaxKind {
	FAX_BYTES, FAX_WORDS,          /* one dimension without separators, each row starts at a new byte or 16-bit word */
	FAX_GROUP3, FAX_GROUP3_2D, FAX_GROUP4,
};

enum {
	FAX_BITS = 13,                 /* the longest code of a run */
	FAX_STEP_BITS = 7,             /* and of a step in two dimensions */
};

typedef struct {
	/* The runs of white and black for the next bits: their length * 16 + the bits of the
	 * code, or 0 if there is no such code */
	uint16_t runs[2][1 << FAX_BITS];
	/* What the next bits say in two dimensions: the step * 16 + the bits of its code, or 0 */
	uint8_t steps[1 << FAX_STEP_BITS];
} FaxCodes;

typedef struct {
	enum FaxKind kind;
	int w;
	/* The places where the color changes in the last row and in the next one, which both
	 * begin with white. The width follows them. The two lists take turns. */
	int *places;
	FaxCodes *codes;

	size_t bit;                    /* the next one of the input */
	int separated;                 /* There is a separator (EOL) in front of each row. */
	int started, ended;
	int here;                      /* which list belongs to the next row, */
	int changes;                   /* and how many places it has */
} TiffFax;

#define FAX_WIDTH(z) ((z)->w >= 1 && (z)->w <= 1 << 20)
/* In promises, only tiff-fax.c knows the lists. All places are inside of a row. */
#ifdef KNOWS_FAX
anything(any_place);
#define FAX_PLACES(w) (2 * ((w) + 5))
#define TIFF_FAX(z) (object(z, sizeof(TiffFax)) && FAX_WIDTH(z) && object((z)->places, sizeof(int) * FAX_PLACES((z)->w)) && \
	object((z)->codes, sizeof(FaxCodes)) && FAX_STATE(z))
#define FAX_STATE(z) (((z)->here == 0 || (z)->here == 1) && \
	whichever(any_place, FAX_PLACES((z)->w), (z)->places[any_place] >= 0 && (z)->places[any_place] <= (z)->w))
#define FAX_CHANGES(z) (z)->bit, (z)->separated, (z)->started, (z)->ended, (z)->here, (z)->changes, whole((z)->places)
#define FAX_OWNED(z) (object(z, sizeof(TiffFax)) && OWNED((z)->places) && OWNED((z)->codes))
#define FAX_MEMORY(z) z, (z)->places, (z)->codes
#else
#define TIFF_FAX(z) (object(z, sizeof(TiffFax)) && FAX_WIDTH(z))
#define FAX_STATE(z) 1
#define FAX_CHANGES(z) (z)->bit, (z)->separated, (z)->started, (z)->ended, (z)->here, (z)->changes
#define FAX_OWNED(z) object(z, sizeof(TiffFax))
#define FAX_MEMORY(z) z
#endif

TiffFax *tiff_fax_new(enum FaxKind kind, int w)
PROMISE(
	needs(w >= 1 && w <= 1 << 20)
	writes(heap)
	gives(returned == NULL || (TIFF_FAX(returned) && returned->w == w))
);
void tiff_fax_free(TiffFax *z)
PROMISE(
	needs(z == NULL || FAX_OWNED(z))
	writes(heap)
	frees(z != NULL: FAX_MEMORY(z))
);
void tiff_fax_start(TiffFax *z, const uint8_t *in, size_t size)
PROMISE(
	needs(TIFF_FAX(z) && size <= 1 << 28 && object(in, size))
	writes(FAX_CHANGES(z))
	gives(FAX_STATE(z))
);

/* Decode a row to (w + 7) / 8 bytes, whose bits are 0 for white. The input is the same as at the
 * start. Returns 0 if the data is damaged. */
int tiff_fax_row(TiffFax *z, const uint8_t *in, size_t size, uint8_t *out)
PROMISE(
	needs(TIFF_FAX(z) && size <= 1 << 28 && object(in, size) && object(out, (z->w + 7) / 8))
	writes(FAX_CHANGES(z), whole(out))
	gives(FAX_STATE(z))
);

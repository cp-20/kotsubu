/* What the definition shows at any pixel of the canvas, for the proofs of ../../gif-reader.c. It is
 * Pixel.draw() in ../Spec/GifPlaces.lean, for the images of the walk in gif.h.
 * Only the functions here change these variables, see lzw.h. */
#pragma once
#include "gif.h"
#include "lzw.h"

/* The place of the pixel, which nobody ever sets */
static int any_column, any_row;
static Seen seen;

/* Nothing is on the canvas. */
static void
seen_begin(void)
{
	seen = (Seen) { 0 };
}

#define SEEN_INSIDE walk_has(&walk, (uint32_t) any_column, (uint32_t) any_row)

/* The reader has the indices of the image, and this is its file. */
static void
seen_index(const uint8_t *indices, const uint8_t *data, uint32_t size, int rgba)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	seen.color = seen.entry = 0;
	if (walk.status == WALK_DAMAGED || !SEEN_INSIDE)
		return;
	seen.from = LZW_FRONT + PRODUCT(WALK_ROW((uint32_t) any_row - walk.image.y, walk.image.h, walk.image.interlaced), walk.image.w) + ((uint32_t) any_column - walk.image.x);
	seen.entry = indices[seen.from];
	seen.color = WALK_COLOR(&walk, data, size, seen.entry, rgba);
	/* Codes only have indices with these bits. FewIndices in GifPlaces.lean says that this is never another one. */
	if (walk.image.bits < 9 && seen.entry >> walk.image.bits)
		walk.status = WALK_DAMAGED;
}

/* The image is drawn. */
static void
seen_image(void)
{
	gif_says_drawn(&seen, &walk, SEEN_INSIDE, seen.color);
}

/* The codes of the image are read. If the program in lzw.h had the numbers of this image and found
 * that its data is damaged, the file is, too. */
static void
walk_codes(void)
{
	if (walk.status != WALK_DAMAGED && said.status > LZW_COMPLETE && LZW_BEGAN(walk.image.bits, PRODUCT(walk.image.h, walk.image.w)) &&
		said.from == walk.image.data && said.data == walk.data && said.file == walk.size)
		walk.status = WALK_DAMAGED;
}

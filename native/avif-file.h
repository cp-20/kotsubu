/* What is in an AVIF file: https://aomediacodec.github.io/av1-avif/. It
 * consists of boxes (ISO/IEC 14496-12), which describe numbered items (ISO/IEC
 * 23008-12). An item is a picture, or a grid of others. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* A part of the file from `at` up to `end`, which is read from its start. A
 * number behind the end is 0, and then `ended` is set. */
typedef struct {
	const uint8_t *data;
	uint32_t at, end;
	int ended;
} Cursor;

typedef struct {
	uint32_t name;
	Cursor in;
} Box;

/* The numbers in this structure that say where something is are 0 if there is no
 * such thing. */
typedef struct {
	uint32_t id, type;
	/* The end of its entry in the box for places */
	uint32_t place;
	/* The numbers of its cells */
	uint32_t cells, cell_count;
	/* This is alpha for another item, */
	uint32_t alpha_for;
	/* and that one has colors which are already multiplied by this alpha. */
	uint32_t multiplied_by;
	/* The item with the alpha for this one: its place in the table, plus 1 */
	uint32_t alpha;
	int w, h;
	/* Does the alpha property say that it is alpha? */
	uint8_t is_alpha;
	/* Is there something that a reader has to know, and this one doesn't? */
	uint8_t unknown;
	/* Does it want certain layers only? */
	uint8_t layered;
} AvifItem;

typedef struct {
	const uint8_t *data;
	uint32_t size;
	/* All items, sorted by their numbers, and all properties */
	AvifItem *items;
	uint32_t item_count;
	Box *properties;
	uint32_t property_count;
	/* How many bytes the parts of an entry for a place have */
	uint8_t version, offset_bytes, length_bytes, base_bytes, index_bytes;
	/* Do the numbers of cells have 4 bytes instead of 2? */
	uint8_t wide_cells;
	/* The data of items that is stored between the boxes */
	Cursor stored;
	uint32_t primary;

	/* About the primary item. The part of it that is shown: */
	int x, y, w, h;
	/* How to turn and mirror that part, as in EXIF data */
	int orientation;
	/* What the colors mean, see ITU-T H.273. If it's not known, look into the
	 * AV1 data. */
	uint8_t colors_known, full_range;
	uint16_t primaries, transfer, matrix;
} AvifFile;

/* An item with all of its cells. A single picture is its only cell. */
typedef struct {
	const AvifItem *item;
	/* Its cells are the alpha of those of `item`. */
	int alphas;
	int w, h, across, down, cell_w, cell_h;
} AvifPicture;

/* Returns 0, 413, 415 for what isn't supported, or 422. Afterwards, call
 * avif_close() in any case. */
int avif_open(AvifFile *f, const uint8_t *data, uint32_t size);
void avif_close(AvifFile *f);

/* The colors, or alpha. Returns 0, 415, 422, or 404 if there is no alpha. */
int avif_colors(const AvifFile *f, AvifPicture *p);
int avif_alpha(const AvifFile *f, const AvifPicture *colors, AvifPicture *p);
/* The data of a cell. If it's in several pieces, *copy has all of them, and
 * otherwise it's NULL. Returns 0, 413, 415 or 422. */
int avif_cell(const AvifFile *f, const AvifPicture *p, uint32_t i, const uint8_t **data, uint32_t *size, uint8_t **copy);

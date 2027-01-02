/* What is in an AVIF file: https://aomediacodec.github.io/av1-avif/. With HEIC defined, it's for HEIC files instead. It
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
#ifdef HEIC
	/* The content of the box that describes its data */
	Cursor config;
	/* Where the list of its properties is, how many it has, and do their numbers have 2 bytes? */
	uint32_t list;
	uint8_t listed, wide;
#endif
	/* Its data can have several layers: which choice of them it wants, and the one that is shown, or -1 for the
	 * last one of them. The first three have these sizes if they aren't 0. */
	uint8_t point;
	int8_t layer;
	uint32_t layer_sizes[3];
} AvifItem;

/* What only matters for what is shown: the first property of each kind */
typedef struct {
	Cursor colors, profile, part, turn, mirror;
} AvifLook;

/* The frames of an animation. Boxes say how many there are in each chunk of the file, how large they are, and how
 * long they are shown. */
typedef struct {
	uint32_t id, alpha_for, multiplied_by;
	int w, h;
	Cursor chunks, runs, sizes, times;
	/* Do the places of chunks have 8 bytes? */
	int wide;
	/* The size of all frames, if it isn't 0 */
	uint32_t same_size;
	/* A second has this many units of time. */
	uint32_t second;
	/* Does it have a list of repetitions, and is it repeated? Then this is how long it is, or 0 if it never ends, and
	 * each repetition. */
	int edited, repeats;
	uint64_t duration, once;
	/* Does it have AV1 data, and does it say that it's something else than alpha? */
	int is_av1, is_other;
	/* How the pixels are turned */
	int turn, mirror;
	AvifLook look;
} AvifTrack;

/* The next frame of a track */
typedef struct {
	const uint8_t *data;
	/* How long it's shown, in units of time */
	uint32_t size, duration;
	/* What is left of the lists of the track, and what they say */
	Cursor chunks, runs, sizes, times;
	uint64_t at;
	uint32_t chunk, left, in_chunk, next_in_chunk, next_run, same_time;
} AvifFrame;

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
#ifdef HEIC
	/* Some items only turn or cut another one. This is the one with the pixels. */
	AvifItem *shown;
	/* Does something follow on the boxes that describe all items? Then all of these are here. After avif_open(), `size` can be larger than `here`: the rest comes later. */
	int described;
	uint32_t here;
#endif

	/* Of an animation, or 0. These have no items. The number of repetitions is 0 for endless ones. */
	uint32_t frames, loops;
	AvifTrack track, alpha_track;

	/* About the primary item or the track. The part of it that is shown: */
	int x, y, w, h;
	/* How to turn and mirror that part, as in EXIF data */
	int orientation;
	/* What the colors mean, see ITU-T H.273. If it's not known, look into the
	 * AV1 data. */
	uint8_t colors_known, full_range;
	uint16_t primaries, transfer, matrix;
	/* An ICC profile, or nothing. It says more than the first two of these numbers. */
	Cursor profile;
} AvifFile;

/* An item with all of its cells. A single picture is its only cell. The frames of an animation have none. */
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
#ifdef HEIC
/* Is it several pictures on top of each other? Then this is the color behind them. */
int avif_is_pile(const AvifPicture *p);
int avif_behind(const AvifFile *f, const AvifPicture *p, uint8_t color[3]);
/* One of them, from the lowest one on: *part shows only that, at this place. It stays as long as *f. Returns 0, 404 after
 * the last one, 415 or 422. */
int avif_part(const AvifFile *f, const AvifPicture *p, uint32_t i, AvifFile *part, int *x, int *y);
#endif
/* A cell, or NULL if it's missing */
const AvifItem *avif_cell(const AvifFile *f, const AvifPicture *p, uint32_t i);
/* A status, only for HEIC files: these bytes of the file come later. */
#define NOT_HERE 103
/* Its data. If it's in several pieces, *copy has all of them, and otherwise it's NULL. Returns 0, 413, 422 or NOT_HERE. Then *data and *size still say where it will be, if
 * it's in one piece. */
int avif_data(const AvifFile *f, const AvifItem *item, const uint8_t **data, uint32_t *size, uint8_t **copy);

/* For animations: *frame starts with zeros, and then it's the next one with each call. Returns 0 or 422. */
int avif_frame(const AvifFile *f, const AvifTrack *t, AvifFrame *frame);

/* What the parts of the AV1 decoder share. Places and sizes of blocks are in
 * squares of 4x4 pixels ("units"), and most sizes are logarithms of them. */
#pragma once
#include "decoder.h"
#include "headers.h"
#include "noise.h"
#include "symbols.h"

/* The largest square ("superblock") has 32x32 units, and the smaller one 16x16. */
enum { SQUARE = 32 };

static inline int
limit(int x, int low, int high)
{
	return x < low ? low : x > high ? high : x;
}

static inline int
smaller(int a, int b)
{
	return a < b ? a : b;
}

static inline int
larger(int a, int b)
{
	return a > b ? a : b;
}

/* A vector whose first bytes are 255, for up to 16 of them */
INLINE vec
first_bytes(int n)
{
	static const uint8_t bytes[32] = { [0 ... 15] = 255 };
	return wasm_v128_load(bytes + 16 - n);
}

/* Changes only these bytes in memory. */
INLINE void
put_bytes(uint8_t *p, vec bytes, vec first)
{
	wasm_v128_store(p, wasm_v128_bitselect(bytes, wasm_v128_load(p), first));
}

/* How a block is predicted from pixels next to it: with their mean, with those
 * in one direction, ... */
enum { DC, V, H, D45, D135, D113, D157, D203, D67, SMOOTH, SMOOTH_V, SMOOTH_H, PAETH, FROM_LUMA };

/* Transforms of columns and of rows. The first four are DCT and ADST for both,
 * then follow those with flipped ones, none at all, and only in one direction. */
enum {
	DCT_DCT, ADST_DCT, DCT_ADST, ADST_ADST, FLIP_DCT, DCT_FLIP, FLIP_FLIP, ADST_FLIP, FLIP_ADST,
	IDENTITY, V_DCT, H_DCT, V_ADST, H_ADST, V_FLIP, H_FLIP
};

/* What a block tells the ones below and on its right, in bits of one number. It
 * is 0 where nothing is known. */
enum {
	/* For the odds of the next prediction: 0 to 4 */
	SIDE_MODE = 0,
	SIDE_SKIPPED = 3,
	SIDE_COPIED = 4,
	SIDE_SMOOTH = 5,
	SIDE_SEGMENT = 6,
	/* How many colors its palettes have */
	SIDE_COLORS = 12, SIDE_CHROMA_COLORS = 16,
	/* 5 minus the logarithm of its width or height, and 1 more than that of
	 * its transforms */
	SIDE_SIZE = 20, SIDE_TRANSFORM = 24,
};

/* In eighths of a pixel */
typedef struct {
	int16_t x, y;
} Vector;

/* What later blocks need for the prediction of their vectors, for each unit. Blocks
 * of frames that refer to others can have two vectors. */
typedef struct {
	Vector vectors[2];
	uint8_t copied, lw, lh;
	/* See later.h. The first two are from 1 to 7. The first one is 0 if the pixels
	 * are predicted from their neighbours, and the second one if they are mixed with
	 * such a prediction. It's -1 for blocks with only one reference. */
	int8_t references[2];
	uint8_t filters[2], flags;
} Motion;

/* A transform with its place, and the logarithms of its size */
typedef struct {
	uint8_t x, y, tw, th;
} Leaf;

/* A block of pixels which are predicted in the same way */
typedef struct {
	int x, y;
	/* Logarithms of the size, and the size */
	int lw, lh, w, h;
	/* Is there something in the same tile? */
	int above, left;
	/* Small blocks share the chroma of the last one of them. */
	int chroma, chroma_above, chroma_left;
	int segment, skipped, copied, lossless;
	int mode, angle, filter;
	int chroma_mode, chroma_angle, alpha[2];
	int colors, chroma_colors;
	/* Logarithms of the size of transforms */
	int tw, th;
	/* or how many different ones it has, which are in d->leaves */
	int leaves;
	Vector vectors[2];
	/* For luma that chroma is predicted from: where the known part ends */
	int known_w, known_h;
	/* As in Motion */
	int8_t references[2];
	uint8_t filters[2], flags;
	/* How each vector is found, what changes it, and how two predictions are combined */
	uint8_t ways[2], moves, mix;
	/* Which mask they have, is it the inverse one, and the prediction from neighbours */
	uint8_t wedge, inverse, inner;
	/* Is this transformation of the reference valid, and what it is */
	uint8_t warped;
	int32_t warp[6];
} Block;

/* All odds of a tile */
typedef struct {
	struct LevelOdds levels;
	struct ModeOdds modes;
	struct LaterOdds later;
} Odds;

/* A column of tiles, while one of its tiles is decoded */
typedef struct {
	/* Where the tile starts and ends */
	int left, right, top, bottom;
	Symbols symbols;
	/* Numbers that are written as the difference from the last one */
	int step;
	int8_t levels_change[4];
	int8_t guided[3][2], wiener[3][2][3];
	union {
		Odds odds;
		struct {
			struct LevelOdds levels;
			struct ModeOdds modes;
			struct LaterOdds later;
		};
	};
	/* For data with less than 8 bytes */
	uint8_t few[8];
} Tile;

/* Filters of a part of a plane */
typedef struct {
	uint8_t type, set;
	int8_t weights[2];
	/* For columns and rows: the three outer factors of seven */
	int8_t taps[2][3];
} Restoration;

/* The vectors of a frame for those that refer to it: one for each 8x8 pixels, and which
 * of its references it leads to, or 0 if there is none */
typedef struct {
	Vector vector;
	uint8_t reference;
} Trace;

/* A vector between two other frames that crosses these pixels, and the time between
 * them, or 0 if there is none */
typedef struct {
	Vector vector;
	uint8_t time;
} Flow;

/* A finished frame that others can refer to, with everything that they need */
typedef struct {
	int users;
	/* Its size in luma, and in units as it was coded */
	int w, h, columns, rows;
	uint8_t *rows_of[3];
	int stride[3];
	Trace *traces;
	uint8_t *segments;
	Odds odds;
	Shown shown;
} Picture;

typedef struct {
	/* Where the compressed data of a tile is */
	uint32_t at, size;
} Part;

struct Decoder {
	Stream stream;
	Frame header;
	/* Parts of these two */
	const Sequence *sequence;
	const Frame *frame;
	const uint8_t *data;
	/* The tiles row by row, and the current one of each column */
	Part *parts;
	Tile *tiles;
	int tile_row;
	/* Squares have this many units, or 1 << shift. */
	int square, shift;
	/* Columns and rows of units in luma and chroma */
	int columns[2], rows[2];
	/* The first row of units in the current row of squares, and is there one before
	 * the next ones? */
	int top, next;

	/* What the row of blocks above has told, and the blocks on the left */
	uint32_t *above, left[SQUARE];
	uint8_t *above_smooth, left_smooth[SQUARE];
	uint8_t *above_levels[3], left_levels[3][SQUARE + 16];
	uint16_t (*above_colors[3])[8], left_colors[3][SQUARE][8];
	uint8_t *segments;

	/* How many units of each column are finished in the current square. The row
	 * above counts, and the first number is for the column on the left. */
	uint8_t finished[3][SQUARE + 18];
	/* For copied blocks: the transforms of luma if they have different sizes,
	 * and their kinds for each unit, which chroma has as well */
	Leaf leaves[64];
	uint8_t kinds[SQUARE][SQUARE];
	/* The vectors of the current row of squares, and of 5 units above it */
	Motion *motions;
	int motion_stride;

	/* The factors for coefficients. If there are weights, they are different for
	 * each place in a transform, see coefficients.c. */
	uint16_t all_steps[2][256];
	int steps[3][2];
	int current_step, current_segment;
	const uint8_t *weights[3];
	uint8_t *all_weights[3], same_weights[32 * 32];

	/* Which colors the pixels have, for blocks with palettes */
	uint16_t colors[3][8];
	uint8_t color_map[2][64 * 64 + 16];

	/* Coefficients of a transform, and zeros at all other times */
	int16_t values[32 * 32];
	/* A list of those that aren't 0 */
	uint32_t items[32 * 32];
	/* The largest sum of them in a transform, without their signs. Only tests need it. */
	int largest_sum;

	/* The pixels of the current row of squares, with samples of 1 or 2 bytes.
	 * There are KEPT rows of luma above it. Strides are in bytes. */
	uint8_t *pixels[3];
	int stride[3];
	/* Is it without the filters that smooth it? */
	int rough;
	/* Is the whole picture there? Otherwise, it's only these rows. */
	int whole;
	/* Predictions use pixels before all filters: the last row of the squares
	 * above, and then a place for the filtered one in the meantime */
	uint8_t *plain[3];

	/* For filters: the edges at the top and on the left of each unit of luma and
	 * of chroma. The number is 0 if there is none, and otherwise 1, 2 or 3 if the
	 * smaller transform there has 4, 8 or more pixels. The first ones are in rows,
	 * the other ones in columns with SQUARE units. */
	uint8_t *edge_rows[2], *edge_columns[2];
	/* The logarithm of the height of the last transform in each column, and of the
	 * width of the last one in each row, up to 2, or -1 at the picture's border */
	uint8_t *heights[2], widths[2][SQUARE + 16];
	int edge_stride;
	/* How strong edges are filtered: vertical and horizontal ones of luma, U,
	 * and V, for each unit, or everywhere the same if these are 0. There is one
	 * more row above the current ones, as for the next arrays. */
	uint8_t *levels[4], level[4];
	/* The differences that each of these levels allows, see lanes.h */
	uint8_t limits[64][3];
	/* Does a square of 8x8 pixels have coefficients? */
	uint8_t *busy;
	int busy_stride;
	/* The filter against ringing for each 64x64 pixels, or -1 */
	int8_t *strengths;
	/* Can the next block change the steps between coefficients? */
	int deltas_read;
	/* For the parts of the current row, and how many there are in each one */
	Restoration *restoration[3];
	int parts_in_row[3];

	/* Rows after the filter against ringing, after they became wider, and after
	 * the last filter. All of the wide ones have another stride. */
	uint8_t *cleaned[3], *widened[3], *restored[3];
	int wide_stride[3];
	int32_t (*boxes)[66][72];
	/* The same rows with film grain, for frames that have it */
	uint8_t *noisy[3];
	Noise *noise;
	int16_t *noise_row;

	/* For frames that refer to others: these, the frame itself, and the segments of the one
	 * before it, or 0 */
	Picture *references[8], *now;
	const uint8_t *old_segments;
	/* For each 8x8 pixels */
	Flow *flows;
	/* The size of a reference: 1 << 14 is the one of this frame. */
	int scales[8][2];
	/* Can the transformation of the whole frame be used? */
	uint8_t can_warp[8];
	/* The odds at the start of each tile */
	const Odds *odds;
	struct Room *room;

	/* Memory for pointers above that don't stay at its start */
	struct {
		uint8_t *pixels[3], *levels[4], *busy;
		int8_t *strengths;
		Motion *motions;
	} memory;

	Shown shown;
};

/* What a stream says about its pictures: ITU-T H.265, sections 7.3.2 to 7.3.7 */
#pragma once
#include <stdint.h>
#include "bits.h"

enum {
	UNIT_IRAP = 16, UNIT_IDR = 19, UNIT_IDR_LAST = 20, UNIT_IRAP_LAST = 23,
	UNIT_SEQUENCE = 33, UNIT_PICTURE = 34,
	SEQUENCES = 16, PICTURES = 64,
	COLUMNS = 20, ROWS = 22,
};

/* The kind of a unit, which has at least 2 bytes */
static inline int
unit_kind(const uint8_t *unit)
{
	return unit[0] >> 1 & 63;
}

/* The factors for coefficients, for intra predicted blocks of each plane. They
 * are in the order of levels: squares of 4 x 4, see level_place(). */
typedef struct {
	uint8_t by_4[3][16], by_8[3][64], by_16[3][256];
	/* One factor for each square, except for the first coefficient */
	uint8_t by_32[3][64], first_32[3];
	/* The largest of all */
	int largest;
} Factors;

/* The pictures that a slice may refer to: how many there are before and after
 * it, and their distances */
typedef struct {
	uint8_t count[2];
	int16_t distance[2][16];
} References;

typedef struct {
	/* 0: no colors, 1: 4:2:0, 2: 4:2:2, 3: 4:4:4 */
	int chroma, half_w, half_h;
	int separate_planes;
	/* Bits of each sample, of the first plane and of the others */
	int bits[2];
	/* In pixels, and how many of them are not visible: left, right, top, bottom */
	int w, h, hidden[4];
	/* The logarithms of the sizes of coding blocks and transforms */
	int min_block, block, min_transform, max_transform;
	/* How often a coding block may be divided into transforms */
	int depth;
	/* Rows and columns of the largest blocks */
	int across, down;
	int factors, sao, strong_smoothing;
	/* Blocks that are not compressed: their sizes, and the bits of each sample */
	int raw, min_raw, max_raw, raw_bits[2], raw_unfiltered;
	/* Range extensions */
	/* Features that this decoder doesn't have: three separate pictures for the colors, more than 16 bits in between, and
	 * everything for screens */
	int unknown;
	int rotates, skip_context, straight, smooth_never, adapts, aligns;
	/* Only necessary to read slices */
	int count_bits, buffered, reference_sets, long_references, long_sets, motion;
	References references[64];
	/* Colors, section E.2.1: primaries, transfer, matrix */
	int full_range, colors[3];
	Factors factor;
} Sequence;

typedef struct {
	int sequence;
	int dependent_slices, output_flag, extra_bits, hides_signs;
	int qp, skips_transform, max_skip, delta_qp, delta_qp_size, offsets[2], slice_offsets, bypass;
	int tiles, sync, columns, rows, across_tiles, across_slices;
	/* Where tiles start, and the ends of the last ones */
	uint16_t column[COLUMNS + 1], row[ROWS + 1];
	int filter_override, unfiltered, beta, tc;
	int slice_extension;
	int unknown;
	/* Range extensions */
	int cross, offset_lists, offset_size, list_offsets[2][6], sao_shift[2];
	Factors factor;
} Picture;

typedef struct {
	/* `refers`: it needs other pictures, so it can't be read. */
	int known, refers;
	/* The number of its first block, and that of the slice it belongs to */
	int address, start, dependent;
	int sao[2], qp, offsets[2], lists;
	int unfiltered, beta, tc, across;
	/* How many parts there are after the first one, how many bits each of their
	 * sizes has, and where these are */
	int parts, size_bits;
	Bits sizes;
	/* Where the data begins in the unit */
	uint32_t data;
} Slice;

/* These return 1 if the unit can be used. */
int hevc_sequence(Sequence *s, const uint8_t *unit, uint32_t size, int *id);
int hevc_picture_ids(const uint8_t *unit, uint32_t size, int *id, int *sequence);
int hevc_picture(Picture *p, const Sequence *s, const uint8_t *unit, uint32_t size);
/* `slice` is the one before. */
int hevc_slice(Slice *slice, const Sequence *s, const Picture *p, const uint8_t *unit, uint32_t size);

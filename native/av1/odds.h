/* How likely each value of each symbol is. All numbers change with every
 * symbol that is read, see symbols.h.
 *
 * odds[i] is 32768 times the probability of a value above i, so for n values
 * there are n - 1 numbers. (The specification stores 32768 minus that, and
 * calls it a CDF.) The last place of each table counts how often it was used,
 * up to 32. Tables for up to 4 values take 4 places, those for up to 8 take 8,
 * and all others 16. */
#pragma once
#include <stdint.h>

typedef uint16_t Odds2[2];
typedef uint16_t Odds4[4];
typedef uint16_t Odds8[8];
typedef uint16_t Odds16[16];

/* For coefficients. The first index is the size of the transform, from 4x4 to
 * 64x64, and the next one tells chroma from luma. */
struct LevelOdds {
	/* 0 to 3, by the sum of five neighbours */
	Odds4 base[5][2][42];
	/* What comes on top of 3, by three neighbours */
	Odds4 more[5][2][21];
	/* 1 to 3 for the last coefficient */
	Odds4 last[5][2][4];
	/* Is there no coefficient at all? */
	Odds2 none[5][13];
	/* Where the last one is: for 16, 32, 64 or 128 coefficients, and for 256, 512
	 * or 1024. Transforms in only one direction have other odds. */
	Odds8 few_ends[4][2][2];
	Odds16 many_ends[3][2][2];
	Odds2 end_more[5][2][9];
	Odds2 dc_sign[2][3];
};

/* For everything else in key frames */
struct ModeOdds {
	Odds16 key_luma[5][5];
	Odds16 luma[4];
	/* Without and with a prediction from luma */
	Odds16 chroma[2][13];
	Odds8 angle[8];
	Odds4 split8[4];
	Odds16 split[3][4];
	Odds8 split128[4];
	Odds2 depth8[3];
	Odds4 depth[3][3];
	Odds2 tree[21];
	Odds8 filter_mode;
	Odds2 filter[22];
	Odds8 segment[3];
	Odds2 segment_known[3];
	Odds2 skip[3];
	Odds2 copied;
	Odds4 delta_q, delta_level, delta_levels[4];
	/* Transforms of blocks that are predicted from their neighbours */
	Odds8 kind7[2][13], kind5[3][13];
	/* and of those that are copied */
	Odds16 kind16[2], kind12;
	Odds2 kind2[4];
	Odds8 alpha_signs;
	Odds16 alpha[6];
	Odds2 wiener, guided;
	Odds4 restoration;
	Odds2 palette[7][3], chroma_palette[2];
	Odds8 palette_size[2][7];
	/* The color of a pixel, for 2 to 8 colors: the first three tables need
	 * less space, but this way all of them have the same size. */
	Odds8 color[2][7][5];
	/* Motion vectors: for frames, and for copies inside of a frame */
	struct VectorOdds {
		Odds4 joint;
		struct {
			Odds16 class;
			Odds2 sign, whole0, bits[10];
			Odds4 part0[2], part;
			Odds2 fine0, fine;
		} axis[2];
	} vector[2];
};

/* and what only frames that refer to others have. Sizes of blocks have the numbers of
 * the specification. */
struct LaterOdds {
	/* Is a block predicted from other frames, from the usual two, and from two at all? */
	Odds2 inter[4], usual[3], two[5];
	/* Both on the same side in time, and which ones */
	Odds2 one_side[5], single[3][6], first[3][3], second[3][2], same_side[3][3];
	/* How its vectors are found */
	Odds2 new[6], global[2], nearest[6], further[3];
	Odds8 ways[8];
	Odds4 filter[16], moves[22];
	Odds2 overlap[22];
	/* How two predictions are combined */
	Odds2 evenly[6], masked[6], mask[22];
	Odds16 wedge[22];
	Odds2 inner[3];
	Odds4 inner_mode[3];
	Odds2 inner_wedge[22];
};

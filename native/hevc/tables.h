/* Tables of ITU-T H.265 */
#pragma once
#include <stdint.h>

/* The places of the states for each kind of a bin, section 9.3.4.2 */
enum {
	SAO_SAME, SAO_KIND, SPLIT, BYPASS = SPLIT + 3, WHOLE, USUAL_MODE, COLOR_MODE, DIVIDE, CODED = DIVIDE + 3,
	CODED_COLOR = CODED + 2, DELTA_QP = CODED_COLOR + 5, SKIP = DELTA_QP + 2, LAST_X = SKIP + 2, LAST_Y = LAST_X + 18,
	GROUP = LAST_Y + 18, LEVEL = GROUP + 4, ABOVE_1 = LEVEL + 44, ABOVE_2 = ABOVE_1 + 24, LIST = ABOVE_2 + 6, LIST_PLACE,
	CROSS, CROSS_SIGN = CROSS + 8, CONTEXTS = CROSS_SIGN + 2
};

/* The places of coefficients in a square of 4 x 4 for diagonals, rows and
 * columns, and those in 8 x 8 for diagonals */
extern const uint8_t hevc_scan_4[3][16], hevc_scan_8[64];
/* For transforms, see residual.h */
extern const int16_t hevc_waves_4[16], hevc_sines_4[16], hevc_waves_8[32], hevc_waves_16[128], hevc_waves_32[512];
/* For predictions of small blocks, see small.h */
extern const uint8_t hevc_small_places[35][32], hevc_small_edges[8][16];
extern const int16_t hevc_small_parts[35][16];
/* For levels, see levels.h */
extern const uint8_t hevc_level_states[16][16], hevc_level_places[3][16], hevc_level_order[3][16], hevc_level_numbers[3][16];
/* For each byte: how many of its bits are set below each bit. hevc_make_ranks() has to fill it. */
extern uint8_t hevc_ranks[256][8];
void hevc_make_ranks(void);
extern const uint8_t hevc_squares[88], hevc_square_numbers[88];
extern const uint8_t hevc_first_states[CONTEXTS];
extern const uint32_t hevc_parts[256];
extern const uint16_t hevc_next[256];
extern const uint32_t hevc_reciprocals[256];

/* The place of a level among the 16 of its square, see residual.h */
static inline int
level_place(int x, int y)
{
	return (y & 1) * 8 + (x & 1) * 4 + (x & 2) + (y >> 1);
}

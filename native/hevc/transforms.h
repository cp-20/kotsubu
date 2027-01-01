/* What doesn't depend on the type of samples */
#pragma once
#include <stdlib.h>
#include "state.h"

/* Table 8-5 and 8-6: the angles of predictions, and their inverse */
extern const int8_t hevc_angles[35];
extern const int16_t hevc_slopes[35];

/* The difference to the prediction, in rows, for all kinds of blocks. The levels are 0
 * afterwards. */
void hevc_difference(const Sequence *s, const Picture *p, const Block *b, int plane, int16_t *levels, int32_t *rest);
/* Turns levels into frequencies for all kinds of factors, in the first w columns and h
 * rows of squares. */
void hevc_scale(const Sequence *s, const Picture *p, const Block *b, int plane, int16_t *levels, int w, int h);
/* Table 8-10 */
int hevc_color_qp(const Sequence *s, int qp);
int hevc_same_tile(const Picture *p, int column, int row, int other_column, int other_row);

/* Table 8-12: the limits for filters at edges */
static inline int
hevc_beta(int qp)
{
	const int q = qp < 0 ? 0 : qp > 51 ? 51 : qp;
	return q < 16 ? 0 : q < 29 ? q - 10 : 2 * q - 38;
}

static inline int
hevc_tc(int qp)
{
	static const uint8_t tc[54] = {
		0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4,
		5, 5, 6, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 22, 24
	};
	return tc[qp < 0 ? 0 : qp > 53 ? 53 : qp];
}

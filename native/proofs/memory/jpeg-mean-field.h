/* The DC-only scan has eleven payload bits and one table bit.
 * Compare a token with the means on either side of its difference.
 * The interval is the range of the means of eight-bit samples. */
#pragma once

#define MEAN_IN_RANGE(x) ((x) >= -1024 && (x) <= 1023)
#define MEAN_SIZE(t) TOKEN_WIDTH(*(t), 11)
#define MEAN_FIELD(t, side, change) ((*(t) >> 15) == (side) && MEAN_SIZE(t) <= 11 && \
	TOKEN_LEVEL(t, 11, MEAN_SIZE(t), 0, change))
#define MEAN_CORRECT(t, side, prev, now) (!MEAN_IN_RANGE(prev) || !MEAN_IN_RANGE(now) || \
	MEAN_FIELD(t, side, (int) (now) - (int) (prev)))

anything(any_gray_mean);
#define GRAY_MEAN (any_gray_mean & 1023)
#define GRAY_LEVEL(w, first, pos) ((w)->blocks.means[(first) + (pos)])
#define GRAY_PREVIOUS(w, first, old) (GRAY_MEAN ? GRAY_LEVEL(w, first, GRAY_MEAN - 1) : (old))
#define GRAY_RECORDED(w, first, n, end, old) (GRAY_MEAN >= (n) || GRAY_MEAN >= (end) || \
	MEAN_CORRECT((w)->tokens + GRAY_MEAN, 0, GRAY_PREVIOUS(w, first, old), GRAY_LEVEL(w, first, GRAY_MEAN)))

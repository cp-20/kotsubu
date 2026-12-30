/* Validity of a Huffman table, for the JPEG reader and its TIFF caller. */
#pragma once

/* For each length after the first one, with the one before it */
#define EACH_LONGER(F, c) (F(c, 2, 1) && F(c, 3, 2) && F(c, 4, 3) && F(c, 5, 4) && F(c, 6, 5) && F(c, 7, 6) && F(c, 8, 7) && \
	F(c, 9, 8) && F(c, 10, 9) && F(c, 11, 10) && F(c, 12, 11) && F(c, 13, 12) && F(c, 14, 13) && F(c, 15, 14) && F(c, 16, 15))

/* The rules for the numbers of codes. first() in Lean is any_first, and k counts the codes. */
#define NOT_ONLY_ONES(c, n) (any_first[n] + (c)->counts[n] < 1 << (n))
#define FIRST_IS(c, n, m) (any_first[n] == 2 * (any_first[m] + (c)->counts[m]) && NOT_ONLY_ONES(c, n))
#define ALL_CODES(c) ((c)->counts[1] + (c)->counts[2] + (c)->counts[3] + (c)->counts[4] + (c)->counts[5] + (c)->counts[6] + (c)->counts[7] + (c)->counts[8] + \
	(c)->counts[9] + (c)->counts[10] + (c)->counts[11] + (c)->counts[12] + (c)->counts[13] + (c)->counts[14] + (c)->counts[15] + (c)->counts[16])
#define VALID_COUNTS(c) (any_first[1] == 0 && NOT_ONLY_ONES(c, 1) && EACH_LONGER(FIRST_IS, c) && ALL_CODES(c) <= 256)

/* 16 bits that begin with a code of n bits are not below this. It's the first one, with zeros behind it. */
#define LOWEST_OF(c, n) ((n) > 1 ? (int) (c)->limit[(n) > 1 ? (n) - 1 : 1] : 0)
/* So many codes have n bits at most, and so many have fewer. */
#define NUMBER_AFTER(c, n) ((c)->offset[n] + ((c)->limit[n] >> (16 - (n))))
#define BEFORE_IT(c, n) ((n) > 1 ? NUMBER_AFTER(c, (n) > 1 ? (n) - 1 : 1) : 0u)
#define LIMIT_FIRST(c) ((c)->limit[1] == (c)->counts[1] << 15 && (c)->offset[1] == 0)
#define LIMIT_IS(c, n, m) ((c)->limit[n] == (c)->limit[m] + ((c)->counts[n] << (16 - (n))) && \
	(c)->offset[n] + ((c)->limit[m] >> (16 - (n))) == NUMBER_AFTER(c, m))
/* codes_ready() has found limit() and value() in Lean, and the code is valid. */
#define CODES_READY(c) (LIMIT_FIRST(c) && EACH_LONGER(LIMIT_IS, c) && NUMBER_AFTER(c, 16) <= 256)

/* The equations of one step in Spec/WriterAppend.lean. These promises
 * concern the bytes actually committed. A wide store may leave arbitrary
 * values in the space reserved for subsequent calls. */
#pragma once

#define BOTTOM(x, n) ((uint64_t) (x) & ((1ull << (n)) - 1))
#define TOP_BITS(x, n) BOTTOM((uint64_t) (x) >> (-(unsigned) (n) & 63), n)
#define JOIN_LOW(v, n, x) ((v) | ((uint64_t) (x) << (n)))
#define JOIN_HIGH(v, x, n) (((v) << (n)) | (x))
#define COMPLETE(to, n, v) every(j, 7, j >= (n) / 8 || (to)[j] == (uint8_t) ((v) >> (8 * j)))
#define REMAIN(v, n) ((v) >> (8 * ((n) / 8)))
#define COMPLETE_BACKWARDS(end, n, v) every(j, 7, j >= (n) / 8 || \
	(end)[-1 - j] == (uint8_t) ((v) >> ((n) - 8 * (j + 1))))

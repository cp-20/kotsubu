/* The length counts include the extra symbol that reserves the
 * all-ones code. In the shortening step the parent of a pair can
 * itself be the row that receives the two new children. */
#pragma once

anything(any_length_row);
#define DEPTH_INDEX (any_length_row & 63)
#define DEPTH_AT(depths) ((depths)[DEPTH_INDEX])
#define DEPTH_PASSED(depths, limit) (DEPTH_INDEX <= (limit) || DEPTH_AT(depths) <= 1)
#define DEPTH_SEARCH(depths, from, at) (DEPTH_INDEX > (from) || DEPTH_INDEX <= (at) || !DEPTH_AT(depths))
#define DEPTH_DELTA(i, j) (0u - 2u * (DEPTH_INDEX == (i)) + (DEPTH_INDEX + 1 == (i)) + \
	2u * (DEPTH_INDEX == (j) + 1) - (DEPTH_INDEX == (j)))
#define DEPTH_KEPT(before_, last) ((before_) - (uint32_t) (DEPTH_INDEX == (last)))
#define DEPTH_BYTES(c, until, before_, last) (DEPTH_INDEX >= (until) || \
	(c)->count[DEPTH_INDEX] == (uint8_t) DEPTH_KEPT(before_, last))

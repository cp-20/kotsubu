/* Rank the bits from the least significant one. add_ones stores
 * eight bytes, of which exactly popcount(byte) are used. */
#pragma once

anything(any_group_bit);
#define GROUP_BIT (any_group_bit & 7)
#define GROUP_RANK(bits, at) __builtin_popcount((bits) & ((1u << (at)) - 1))
#define GROUP_BASE(more) ((unsigned) ((more) & 255))
#define GROUP_RANGE(more) (GROUP_BASE(more) <= 248 && (more) == 0x0101010101010101ULL * GROUP_BASE(more))
#define GROUP_WRITTEN(to, bits, more, at) (!((bits) >> (at) & 1) || \
	(to)[GROUP_RANK(bits, at)] == GROUP_BASE(more) + (at))

/* Which items stand for a length or a distance code of a lossless WebP picture, for the proofs of ../../vp8l-any.c.
 *
 * CBMC proves that add_number() gives these items. lean.mjs translates the functions at the end, and Lean proves that a reader
 * gets the same number back from them. A promise can't call a function, so the numbers are macros first. x is a uint32_t from 1 to 2^20. */
#pragma once

/* How many bits follow the prefix, and their value */
#define NUMBER_BITS(x) ((x) - 1 < 2 ? 0 : 30 - __builtin_clz((x) - 1))
#define NUMBER_REST(x) (((x) - 1) & ((1u << NUMBER_BITS(x)) - 1))
#define NUMBER_PREFIX(x) ((x) - 1 < 2 ? (x) - 1 : 2 * NUMBER_BITS(x) + (((x) - 1) >> NUMBER_BITS(x)))
/* The bits come in pieces of RAW_BITS from the lowest one on. The last piece can be shorter. */
#define NUMBER_ITEMS(x) (1 + (NUMBER_BITS(x) + RAW_BITS - 1) / RAW_BITS)
#define PIECE_BEGIN(k) (RAW_BITS * ((k) - 1))
#define PIECE_LONG(x, k) (NUMBER_BITS(x) - PIECE_BEGIN(k) < RAW_BITS ? NUMBER_BITS(x) - PIECE_BEGIN(k) : RAW_BITS)
/* Item k of these, for a prefix whose first item is `first` */
#define NUMBER_ITEM(x, first, k) ((k) == 0 ? (first) + NUMBER_PREFIX(x) : \
	RAW + (1u << PIECE_LONG(x, k)) + (NUMBER_REST(x) >> PIECE_BEGIN(k) & ((1u << PIECE_LONG(x, k)) - 1)))

static uint32_t
items_say_count(uint32_t x)
{
	return NUMBER_ITEMS(x);
}

static uint32_t
items_say_number(uint32_t x, uint32_t first, uint32_t k)
{
	return k == 0 ? first + NUMBER_PREFIX(x) : RAW + (1u << PIECE_LONG(x, (int) k)) + (NUMBER_REST(x) >> PIECE_BEGIN((int) k) & ((1u << PIECE_LONG(x, (int) k)) - 1));
}

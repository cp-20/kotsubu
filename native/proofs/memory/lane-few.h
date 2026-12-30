/* Lookups for the first three visible AC coefficients of a small block.
 * Included in jpeg-coefficients.h when checking the reader. */
#pragma once

#define FEW_INDEX(word) (((word) >> (AHEAD + 1 - FEW_BITS)) % FEW_TABLE)
#define FEW_LENGTH(x) (((x) >> (AT_SEEN + WINDOW - FEW_DC_BITS)) % (1 << FEW_DC_BITS))
#define FEW_STATE(total) (((total) >> AT_NEXT) % 4)
#define FEW_HERE(pos, total) (((pos) - (uint32_t) ((total) % 256)) & PLACE_MASK)
/* The test in few_open is an unsigned subtraction modulo 256. */
#define FEW_PENDING(total) ((total) % 256 < FEW_DONE || (total) % 256 >= 128 + FEW_DONE)
#define FEW_STEP_AT(c, total) (FEW_STATE(total) + 1 + (((c) >> 4) & 15))
#define FEW_ADD(level, where) ((where) > 4 ? 0 : FEW_VALUE(level, where))
#define FEW_BITS_OF(word) (~((word) << (63 - AHEAD)))
#define FEW_INPUT(place) LANE_WINDOW((((place) & PLACE_MASK) - 8) & PLACE_MASK)
#define FEW_LONG(c, place, rest) (((place) & PLACE_MASK) < 8 || !SAID(c, FEW_INPUT(place)) || \
	(rest) == (place) - (DC_SAYS(SAID_SYMBOL(c, FEW_INPUT(place)), said.length) & 63))
#define FEW_AMPLITUDE(c, place, e) (((place) & PLACE_MASK) < 8 || !SAID(c, FEW_INPUT(place)) || \
	(e) == AC_SAYS(SAID_SYMBOL(c, FEW_INPUT(place)), said.length, FEW_INPUT(place), 0))
#define FEW_PLACED_AT(x) ITEM_PLACE(x, LANES_WIDE)
#define FEW_NUMBER(number) lane_lists[(number)]
#define FEW_SHORT(number, limit) ((limit) && FEW_PLACED_AT(FEW_NUMBER(number)) - FEW_PLACED_AT(FEW_NUMBER((number) + 1)) <= (limit))

/* Start a second calculation at the unread bits of the word. Every
 * lookup is from the current state. Its entry advances both the sum and
 * the word, including the last lookup in a group. */
#define FEW_WALK(input, start) \
	uint64_t take = (input) << ((start) & 63), total = (start); int looks = 0
#define FEW_ADVANCE(w, all, table, entry) \
	__CPROVER_assert((w) == take && (all) == total && (entry) == (table)->next[FEW_STATE(total) * FEW_TABLE + FEW_INDEX(take)], \
		"a short lookup follows the bits and state of the preceding codes"); \
	take <<= (entry) % 64; total += (entry); looks++

/* A pass can be followed for any block that was still open. */
anything(any_few_block);
#define FEW_I ((uint32_t) any_few_block & 63)
#define FEW_FLAG(i) ((uint64_t) 1 << (i))
#define FEW_HAS(mask) (!!((mask) & FEW_FLAG(FEW_I)))

/* The scan caller checks what each part actually consumed. */
typedef struct {
	uint32_t from;
	int n, step;
	uint64_t *out;
	const Few *table;
	const Codes *dc, *ac;
} SmallRow;
typedef struct {
	uint32_t from;
	int n, x, y;
} LaneGroup;

/* The short band is numbered from zero. Each byte covers the
 * eight places immediately after the mean in a single square. */
#pragma once
anything(any_short_slot);
anything(any_short_bit);
anything(any_short_end);

#define SHORT_SLOT (any_short_slot & (ENTRIES - 1))
#define SHORT_BIT (any_short_bit & 7)
#define SHORT_END (any_short_end & (CHUNK - 1))
#define SHORT_PREFIX(bits) __builtin_popcount((bits) & ((1u << SHORT_BIT) - 1))
#define SHORT_PLACES(i) (0x0101010101010101ULL * (uint8_t) (SIDE * (i)))
#define SHORT_STAYS(l, old, pos, v_) (SHORT_SLOT >= (old) || \
	((l)->place[FRONT + SHORT_SLOT] == (pos) && (l)->level[SHORT_SLOT] == (v_)))

/* Where the color changes in a row. Most pixels of drawings are like the one on their left, and need no work. */
#pragma once
#include "contracts.h"
#include "simd.h"

/* More promises for vp8l-table.c, which is only for the proofs */
#ifdef COLORS_SAYS
#define COLORS_MEANS(...) __VA_ARGS__
/* The lowest bits, up to number i, and the highest bit of a number that has one among its lowest 16 */
#define UP_TO(i, bits) ((bits) & ((2u << ((i) & 15)) - 1))
#define HIGHEST(bits) ((31 - __builtin_clz((bits) | !(bits))) & 15)
#else
#define COLORS_MEANS(...)
#endif

/* Which of the 16 pixels from here on aren't like the one before them? `last` is in front of the first one. Meaning: values */
INLINE uint32_t
changes(const uint32_t *pixels, uint32_t last COLORS_MEANS(, int spot))
PROMISE(
	needs(object(pixels, 64))
	writes()
	gives(returned >> 16 == 0)
	/* The pixel at `spot` has the color of the last change up to there. */
	COLORS_MEANS(gives(spot < 0 || spot >= 16 || pixels[spot] == (UP_TO(spot, returned) ? pixels[HIGHEST(UP_TO(spot, returned))] : last)))
)
{
	const vec a = wasm_v128_load(pixels), b = wasm_v128_load(pixels + 4), c = wasm_v128_load(pixels + 8), d = wasm_v128_load(pixels + 12);
#define LIKE_BEFORE(before, v) wasm_i32x4_eq(v, wasm_i32x4_shuffle(before, v, 3, 4, 5, 6))
	const vec first = wasm_i16x8_narrow_i32x4(LIKE_BEFORE(wasm_i32x4_splat((int) last), a), LIKE_BEFORE(a, b));
	const vec second = wasm_i16x8_narrow_i32x4(LIKE_BEFORE(b, c), LIKE_BEFORE(c, d));
#undef LIKE_BEFORE
	return (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(first, second)) ^ 0xffff;
}

/* The same for the last pixels of a row, which can be less than 16 */
INLINE uint32_t
last_changes(const uint32_t *pixels, uint32_t last, int count)
PROMISE(needs(count >= 1 && count <= 1 << 16 && object(pixels, sizeof(uint32_t) * count)) writes() gives(returned >> 16 == 0 && (count >= 16 || returned >> count == 0)))
{
	if (count >= 16)
		return changes(pixels, last COLORS_MEANS(, -1));
	uint32_t found = 0;
	for (int i = 0; i < count; i++)
	LOOP(writes(i, last, found) keeps(i >= 0 && i <= count && found >> i == 0) lessens(count - i))
	{
		found |= (uint32_t) (pixels[i] != last) << i;
		last = pixels[i];
	}
	return found;
}

/* Included inside the private libwebp 1.6.0 palette implementation.
 * The two qsort calls operate on distinct ARGB words. Stable radix passes
 * on each byte produce the same unsigned order without indirect callbacks.
 */
#include <wasm_simd128.h>
#include "contracts.h"

/* So few colors are sorted faster by inserting them. */
enum { FEW_COLORS = 32 };

static void
insert_colors(uint32_t *values, int n)
PROMISE(
	needs(object(values, sizeof(*values) * n) && n >= 0 && n <= FEW_COLORS)
	writes(whole(values))
)
{
	for (int i = 1; i < n; i++)
	LOOP(
		writes(i, whole(values))
		keeps(i >= 1)
		lessens(n - i)
	)
	{
		uint32_t item = values[i];
		int j = i;
		while (j && values[j - 1] > item)
		LOOP(
			writes(j, whole(values))
			keeps(j >= 0 && j <= i)
			lessens(j)
		)
		{
			values[j] = values[j - 1];
			j--;
		}
		values[j] = item;
	}
}

/* Copy the colors in the order of one byte. Returns 0 if they all have the same
 * one. Then there is no copy. */
static int
colors_by_byte(const uint32_t *from, uint32_t *to, int n, unsigned shift)
PROMISE(
	needs(object(from, sizeof(*from) * n) && object(to, sizeof(*to) * n) && n >= 1 && n <= MAX_PALETTE_SIZE && shift <= 24)
	writes(whole(to))
)
{
	uint16_t places[256] = { 0 };
	unsigned next = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(places))
		places[(from[i] >> shift) & 255]++;
	if (places[(from[0] >> shift) & 255] == n)
		return 0;
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, next, whole(places))
	{
		const unsigned size = places[i];
		places[i] = next;
		next += size;
	}
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(to), whole(places))
	{
		const unsigned at = places[(from[i] >> shift) & 255]++;
		/* This is always true, but a proof can't know it. */
		if (at < (unsigned) n)
			to[at] = from[i];
	}
	return 1;
}

static void
sort_palette(uint32_t *values, int n)
PROMISE(
	needs(object(values, sizeof(*values) * n) && n >= 0 && n <= MAX_PALETTE_SIZE)
	writes(whole(values))
)
{
	if (n <= FEW_COLORS) {
		insert_colors(values, n);
		return;
	}
	uint32_t temp[MAX_PALETTE_SIZE];
	int in_temp = 0;             /* are the colors there now? */
	for (unsigned shift = 0; shift < 32; shift += 8)
	LOOP(
		writes(shift, in_temp, whole(values), whole(temp))
		keeps(shift <= 32 && shift % 8 == 0)
		lessens(32 - shift)
	)
		if (colors_by_byte(in_temp ? temp : values, in_temp ? values : temp, n, shift))
			in_temp = !in_temp;
	if (in_temp)
		memcpy(values, temp, n * sizeof(*values));
}

/* Score four colors at once. Absolute signed byte differences give the
 * circular distance on each channel (128 remains 128 when widened as an
 * unsigned byte). Pack the index below the score for a stable argmin.
 * Proof: values */
static inline int
nearest_color(const uint32_t *palette, int first, int n, uint32_t previous)
PROMISE(
	needs(object(palette, sizeof(*palette) * n) && first >= 0 && first < n && n <= MAX_PALETTE_SIZE)
	writes()
	gives(returned >= first && returned < n)
)
{
	int i = first;
	v128_t best = wasm_i32x4_splat(-1);
	const v128_t predictor = wasm_i32x4_splat(previous);
	v128_t index = wasm_i32x4_make(i, i + 1, i + 2, i + 3);
/* In each lane: no color yet, or one that was there */
#define SEEN(key, i) ((key) == UINT32_MAX ? (i) == first : ((key) & 255) >= (unsigned) first && ((key) & 255) < (unsigned) (i))
	for (; i + 4 <= n; i += 4)
	LOOP(
		writes(i, best, index)
		keeps(i >= first && i <= n && index.w[0] == (uint32_t) i && index.w[1] == (uint32_t) i + 1 && index.w[2] == (uint32_t) i + 2 && index.w[3] == (uint32_t) i + 3)
		keeps(SEEN(best.w[0], i) && SEEN(best.w[1], i) && SEEN(best.w[2], i) && SEEN(best.w[3], i))
		lessens(n - i)
	)
	{
		v128_t argb = wasm_v128_load(palette + i);
		v128_t diff = wasm_i8x16_abs(wasm_i8x16_sub(argb, predictor));
		v128_t pairs = wasm_u16x8_extadd_pairwise_u8x16(diff);
		v128_t all = wasm_u32x4_extadd_pairwise_u16x8(pairs);
		v128_t rgb = wasm_i32x4_sub(all, wasm_u32x4_shr(diff, 24));
		v128_t score = wasm_i32x4_add(all, wasm_i32x4_shl(rgb, 3));
		v128_t key = wasm_v128_or(wasm_i32x4_shl(score, 8), index);
		best = wasm_u32x4_min(best, key);
		index = wasm_i32x4_add(index, wasm_i32x4_splat(4));
	}
	best = wasm_u32x4_min(best, wasm_i32x4_shuffle(best, best, 2, 3, 0, 1));
	best = wasm_u32x4_min(best, wasm_i32x4_shuffle(best, best, 1, 0, 3, 2));
	uint32_t key = wasm_u32x4_extract_lane(best, 0);
	for (; i < n; i++)
	LOOP(
		writes(i, key)
		keeps(i >= first && i <= n && SEEN(key, i))
		lessens(n - i)
	)
	{
		uint32_t candidate = (PaletteColorDistance(palette[i], previous) << 8) | i;
		if (candidate < key)
			key = candidate;
	}
	return key & 255;
}

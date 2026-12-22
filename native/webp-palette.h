/* Included inside the private libwebp 1.6.0 palette implementation.
 * The two qsort calls operate on distinct ARGB words. Stable radix passes
 * on each byte produce the same unsigned order without indirect callbacks.
 */
#include <wasm_simd128.h>

static void
sort_palette(uint32_t *values, int n)
{
	if (n <= 32) {
		for (int i = 1; i < n; i++) {
			uint32_t item = values[i];
			int j = i;
			while (j && values[j - 1] > item) {
				values[j] = values[j - 1];
				j--;
			}
			values[j] = item;
		}
		return;
	}
	uint32_t temp[MAX_PALETTE_SIZE];
	uint32_t *src = values, *dst = temp;
	for (unsigned shift = 0; shift < 32; shift += 8) {
		uint16_t counts[256] = { 0 };
		for (int i = 0; i < n; i++)
			counts[(src[i] >> shift) & 255]++;
		if (counts[(src[0] >> shift) & 255] == n)
			continue;
		int next = 0;
		for (int i = 0; i < 256; i++) {
			int size = counts[i];
			counts[i] = next;
			next += size;
		}
		for (int i = 0; i < n; i++)
			dst[counts[(src[i] >> shift) & 255]++] = src[i];
		uint32_t *swap = src;
		src = dst;
		dst = swap;
	}
	if (src != values)
		memcpy(values, src, n * sizeof(*values));
}

/* Score four colors at once. Absolute signed byte differences give the
 * circular distance on each channel (128 remains 128 when widened as an
 * unsigned byte). Pack the index below the score for a stable argmin.
 */
static inline int
nearest_color(const uint32_t *palette, int first, int n, uint32_t previous)
{
	int i = first;
	v128_t best = wasm_i32x4_splat(-1);
	const v128_t predictor = wasm_i32x4_splat(previous);
	v128_t index = wasm_i32x4_make(i, i + 1, i + 2, i + 3);
	for (; i + 4 <= n; i += 4) {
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
	for (; i < n; i++) {
		uint32_t candidate = (PaletteColorDistance(palette[i], previous) << 8) | i;
		if (candidate < key)
			key = candidate;
	}
	return key & 255;
}

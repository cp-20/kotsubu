/* What coding an area in some way leaves behind, so that another way can be tried after it, and what the way costs */
#pragma once
#include "encoder-blocks.h"

/* What the next blocks need to know about one, for each 8 pixels, or `skip` and `mode` for each half of them. In a later frame, blocks of their own kind take `transform` for
 * the side of its transforms, and others `rest`. */
typedef struct {
	uint8_t skip[2], mode[2], side, transform, rest, palette;
} Note;

/* The pixels of an area with a side of 16 or 32, and what is known at its edges */
typedef struct {
	int side;                    /* of the area */
	uint8_t pixels[PLANES][AREA * AREA] __attribute__((aligned(16)));
	Note above[AREA / 8], left[AREA / 8];
	uint8_t sums_above[PLANES][AREA / 4], sums_left[PLANES][AREA / 4];
	KnownColors known_above[2][AREA / 8], known_left[2][AREA / 8];
	int before;
} Before;

/* Keep some bytes, or bring them back. */
STEP void
copy_there_or_back(void *kept, void *now, size_t bytes, int back)
{
	memcpy(back ? now : kept, back ? kept : now, bytes);
}

/* Copy a square of pixels with a side of 4, 8, 16 or 32 */
STEP void
copy_square(uint8_t *to, int step, const uint8_t *from, int stride, int n)
{
#pragma clang loop unroll(disable)
	for (int y = 0; y < n; y++, to += step, from += stride) {
		if (n < 16) {
			memcpy(to, from, 4);
			if (n == 8)
				memcpy(to + 4, from + 4, 4);
			continue;
		}
		wasm_v128_store(to, wasm_v128_load(from));
		if (n == 32)
			wasm_v128_store(to + 16, wasm_v128_load(from + 16));
	}
}

/* What the errors of an area are worth in the planes from `first` on, in 1 / 8 bits: the squares of their waves, in steps of blocks of
 * 8 x 8 pixels. The area can't be smaller than that in any of these planes. */
STEP int
price_of_errors(const Scene *s, const Before *source, int first, int planes, int x, int y, int log)
{
	uint8_t *at[PLANES];
	find_planes((Scene *) s, x, y, at);
	float all = 0;
	for (int k = first; k < planes; k++) {
		/* The area can be a part of the kept one, which starts at a multiple of its side. */
		const int halved = k ? s->halved : 0, n = 1 << log >> halved, side = source->side >> halved;
		const uint8_t *const from = source->pixels[k] + (y >> halved & (side - 1)) * side + (x >> halved & (side - 1));
		const vec *const factors = s->quantizers[k > 0][1].cost;
		vec sum = wasm_f32x4_const_splat(0);
		for (int v = 0; v < n; v += 8)
			for (int u = 0; u < n; u += 8) {
				vec rows[8], waves[8];
				for (int i = 0; i < 8; i++)
					rows[i] = wasm_i16x8_sub(load_low16(at[k] + (v + i) * PITCH + u), load_low16(from + (v + i) * side + u));
				waves_of_rows8(rows, waves);
				for (int i = 0; i < 8; i++) {
					const vec error = wasm_i16x8_q15mulr_sat(waves[i], factors[i]);
					sum = wasm_f32x4_add(sum, wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(error, error)));
				}
			}
		all += wasm_f32x4_extract_lane(sum, 0) + wasm_f32x4_extract_lane(sum, 1) + wasm_f32x4_extract_lane(sum, 2) + wasm_f32x4_extract_lane(sum, 3);
	}
	/* Prices of words are much less than that. */
	return (int) __builtin_fminf(all * (PRICE_OF_ERROR(8) / 64.0f), 1 << 28);
}

/* What words cost with the tables of now, in 1 / 8 bits. The bits of a float are about its logarithm. */
STEP int
price_of_words(const uint16_t *tables, const uint32_t *from, const uint32_t *to)
{
	int64_t sum = 0;
#pragma clang loop unroll(disable)
	for (const uint32_t *w = from; w < to; w++) {
		const unsigned place = *w >> WORD_PLACE;
		const uint16_t *const t = (const uint16_t *) ((const uint8_t *) tables + place);
		const int first = !(place & (*w & WORD_LONG ? 31 : 15)), last = !(*w >> WORD_LEAST & 255);
		const float probability = (float) ((first ? 32768 : t[0]) - (last ? 0 : t[1]) + 1);
		uint32_t bits;
		memcpy(&bits, &probability, 4);
		sum += bits;
	}
	return (int) (((int64_t) (to - from) * ((127 + 15) << 23) - sum) >> 20);
}

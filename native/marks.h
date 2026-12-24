/* Which pixels of a picture changed: a bit for each one, in a word for each
 * 16 pixels of a row. The first pixel has the lowest bit. */
#pragma once
#include <stdint.h>
#include "rect.h"
#include "simd.h"

/* The words of a row of w pixels */
#define MARK_WORDS(w) (((w) + 15) >> 4)

/* Words that follow each other */
typedef struct {
	int start, end;
} Run;

/* The first words from `start` to `end` which are not zero, or an empty run */
INLINE Run
first_run(const uint16_t *words, int start, int end)
{
	while (start < end && !words[start])
		start++;
	Run r = { start, start };
	while (r.end < end && words[r.end])
		r.end++;
	return r;
}

/* Store 16 pixels, and return their marks. */
INLINE unsigned
put_group(uint32_t *dst, vec a, vec b, vec c, vec d)
{
	const vec old3 = wasm_v128_load(dst + 12), old0 = wasm_v128_load(dst);
	const vec old1 = wasm_v128_load(dst + 4), old2 = wasm_v128_load(dst + 8);
	const vec low = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(a, old0), wasm_i32x4_eq(b, old1));
	const vec high = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(c, old2), wasm_i32x4_eq(d, old3));
	wasm_v128_store(dst + 12, d);
	wasm_v128_store(dst, a);
	wasm_v128_store(dst + 4, b);
	wasm_v128_store(dst + 8, c);
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(low, high)) ^ 0xffff;
}

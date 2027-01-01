/* Samples of the type Sample, which are bytes or have 16 bits, as vectors of numbers
 * with 16 bits. NAME() makes names for functions that depend on this type. */
#pragma once
#include <string.h>
#include "../simd.h"
#include "state.h"

#define BYTES (sizeof(Sample) == 1)
#define ALIGNED __attribute__((aligned(16)))

INLINE vec
NAME(wide)(const Sample *p)
{
	return BYTES ? wasm_u16x8_load8x8(p) : wasm_v128_load(p);
}

/* 4 or 8 numbers that are possible values of samples. */
INLINE void
NAME(put)(Sample *p, vec a, int n)
{
	if (BYTES) {
		const vec v = wasm_u8x16_narrow_i16x8(a, a);
		if (n == 4)
			wasm_v128_store32_lane(p, v, 0);
		else
			wasm_v128_store64_lane(p, v, 0);
	} else if (n == 4) {
		wasm_v128_store64_lane(p, a, 0);
	} else {
		wasm_v128_store(p, a);
	}
}

/* 16 of them */
INLINE void
NAME(put_two)(Sample *p, vec a, vec b)
{
	if (BYTES) {
		wasm_v128_store(p, wasm_u8x16_narrow_i16x8(a, b));
	} else {
		wasm_v128_store(p, a);
		wasm_v128_store(p + 8, b);
	}
}

INLINE vec
NAME(all)(int value)
{
	return BYTES ? wasm_i8x16_splat(value) : wasm_i16x8_splat(value);
}

/* This makes copies up to a multiple of 16 bytes. */
INLINE void
NAME(copy)(Sample *to, const Sample *from, int n)
{
	for (int i = 0; i < n; i += 16 / sizeof(Sample))
		wasm_v128_store(to + i, wasm_v128_load(from + i));
}

/* Copies of a value, up to a multiple of 16 bytes */
INLINE void
NAME(fill)(Sample *to, int value, int n)
{
	const vec v = NAME(all)(value);
	for (int i = 0; i < n; i += 16 / sizeof(Sample))
		wasm_v128_store(to + i, v);
}

INLINE int
NAME(limited)(int value, int bits)
{
	return value < 0 ? 0 : value > (1 << bits) - 1 ? (1 << bits) - 1 : value;
}

/* The nearest possible values of samples */
INLINE vec
NAME(limits)(vec a, vec most)
{
	/* Bytes have them when they are stored. */
	return BYTES ? a : wasm_i16x8_min(wasm_i16x8_max(a, wasm_i16x8_const_splat(0)), most);
}

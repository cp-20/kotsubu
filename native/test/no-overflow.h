/* The sanitizers find sums that don't fit into a number, but not in vectors, whose additions are defined without a sign. These
 * ones look. A test that includes its subject after this file gets them in place of the usual ones. */
#pragma once
#include <stdio.h>
#include <stdlib.h>
#include <wasm_simd128.h>

static inline v128_t
fitting(v128_t sum, v128_t signs, const char *name, const char *file, int line)
{
	if (wasm_v128_any_true(signs)) {
		printf("%s:%d: a number doesn't fit in %s\n", file, line, name);
		exit(1);
	}
	return sum;
}

/* A sum doesn't fit if both numbers have one sign and it has the other, and a difference if the first number and the
 * result have different ones, and that of the second is the one of the result. */
#define FITTING(name, bits, same) \
static inline v128_t \
fitting_##name(v128_t a, v128_t b, const char *file, int line) \
{ \
	const v128_t result = wasm_##name(a, b), wrong = wasm_v128_and(wasm_v128_xor(a, result), same(wasm_v128_xor(b, result))); \
	return fitting(result, wasm_i##bits##_lt(wrong, wasm_i8x16_const_splat(0)), #name, file, line); \
}
#define ITSELF(x) (x)
FITTING(i16x8_add, 16x8, ITSELF)
FITTING(i32x4_add, 32x4, ITSELF)
FITTING(i16x8_sub, 16x8, wasm_v128_not)
FITTING(i32x4_sub, 32x4, wasm_v128_not)

#define wasm_i16x8_add(a, b) fitting_i16x8_add(a, b, __FILE__, __LINE__)
#define wasm_i32x4_add(a, b) fitting_i32x4_add(a, b, __FILE__, __LINE__)
#define wasm_i16x8_sub(a, b) fitting_i16x8_sub(a, b, __FILE__, __LINE__)
#define wasm_i32x4_sub(a, b) fitting_i32x4_sub(a, b, __FILE__, __LINE__)

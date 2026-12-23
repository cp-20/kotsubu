/* Short names for SIMD operations, and how to write fast code for V8 */
#pragma once
#include <stdint.h>
#include <wasm_simd128.h>

/* V8 compiles a function when it is called for the first time, and optimizes
 * it later on another thread. Both take long for large functions, and short
 * requests are over by then. This keeps the steps of a codec apart. See also
 * the inlining limit in compact.sh. */
#define STEP static __attribute__((noinline))

#define INLINE static inline __attribute__((always_inline))

typedef v128_t vec;

/* Halves and interleavings. Each compiles to one unpack instruction. */
#define low_halves(a, b) wasm_i64x2_shuffle(a, b, 0, 2)
#define high_halves(a, b) wasm_i64x2_shuffle(a, b, 1, 3)
#define swap_halves(a) wasm_i64x2_shuffle(a, a, 1, 0)
#define zip_low8(a, b) wasm_i8x16_shuffle(a, b, 0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23)
#define zip_high8(a, b) wasm_i8x16_shuffle(a, b, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31)
#define zip_low16(a, b) wasm_i16x8_shuffle(a, b, 0, 8, 1, 9, 2, 10, 3, 11)
#define zip_high16(a, b) wasm_i16x8_shuffle(a, b, 4, 12, 5, 13, 6, 14, 7, 15)
#define zip_low32(a, b) wasm_i32x4_shuffle(a, b, 0, 4, 1, 5)
#define zip_high32(a, b) wasm_i32x4_shuffle(a, b, 2, 6, 3, 7)

/* V8 builds a constant again for each use, with up to five instructions.
 * Values from a volatile load stay in registers instead. LLVM and Binaryen
 * would replace any other load of a constant. */
INLINE vec
kept(const void *p)
{
	return *(const volatile vec *) p;
}
#define KEPT8(...) ({ static const int8_t t_[16] __attribute__((aligned(16))) = { __VA_ARGS__ }; kept(t_); })
#define KEPT16(...) ({ static const int16_t t_[8] __attribute__((aligned(16))) = { __VA_ARGS__ }; kept(t_); })
#define SPLAT16(x) KEPT16(x, x, x, x, x, x, x, x)
#define SPLATF(x) ({ static const float t_[4] __attribute__((aligned(16))) = { x, x, x, x }; kept(t_); })

/* LLVM sorts a block of code for a stack machine, so independent chains
 * follow each other instead of running side by side. V8 keeps that order.
 * This computes a value where it is written. */
#define IN_ORDER(x) __asm__ volatile("" : "+r"(x))

/* The most critical steps are in assembly. There, the operands of an
 * instruction are where V8 can use them without additional ones. */
#define GET "local.get "
#define SET "local.set "
#define TEE "local.tee "

/* Select bytes of one vector. A negative index selects zero. */
#define pick8(a, ...) wasm_i8x16_swizzle(a, KEPT8(__VA_ARGS__))
#define SPLAT8(x) KEPT8(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)
#define SPLAT32(x) KEPT16((int16_t) (x), (int16_t) ((x) >> 16), (int16_t) (x), (int16_t) ((x) >> 16), \
	(int16_t) (x), (int16_t) ((x) >> 16), (int16_t) (x), (int16_t) ((x) >> 16))
#define PAIR16(a, b) KEPT16(a, b, a, b, a, b, a, b)

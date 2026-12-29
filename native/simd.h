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

/* Some runtimes don't know relaxed SIMD. For them, compact.sh makes a module with RELAXED=0, and these take its
 * place. They need more instructions, but give the same results for all operands that the code below allows. */
#if !defined(__wasm_relaxed_simd__) && !defined(CBMC)
#define wasm_i8x16_relaxed_swizzle(a, places) wasm_i8x16_swizzle(a, places)
#define wasm_i16x8_relaxed_q15mulr(a, b) wasm_i16x8_q15mulr_sat(a, b)
#define wasm_i16x8_relaxed_laneselect(a, b, mask) wasm_v128_bitselect(a, b, mask)
#define wasm_i16x8_relaxed_dot_i8x16_i7x16(a, b) dot_of_bytes(a, b)
#endif
#if !defined(__wasm_relaxed_simd__)
/* Products of bytes, added in pairs of neighbors. A sum fits into 16 bits, because b has seven bits. */
INLINE vec
dot_of_bytes(vec a, vec b)
{
	const vec even = wasm_i16x8_mul(wasm_i16x8_shr(wasm_i16x8_shl(a, 8), 8), wasm_i16x8_shr(wasm_i16x8_shl(b, 8), 8));
	return wasm_i16x8_add(even, wasm_i16x8_mul(wasm_i16x8_shr(a, 8), wasm_i16x8_shr(b, 8)));
}
#endif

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
#ifndef CBMC
#define KEPT8(...) ({ static const int8_t t_[16] __attribute__((aligned(16))) = { __VA_ARGS__ }; kept(t_); })
#endif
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

/* V8 has a single instruction for each of these, and needs up to six for the ones
 * without "relaxed" in their names. In return, some results depend on the CPU. No
 * picture may depend on them, so each use has to know that its operands are others.
 * Proofs and test/other-cpu.c take any bits for these results, and the builds for
 * tests stop at such an operand. compact.sh allows no other relaxed instructions. */
#if __has_feature(address_sanitizer) && !defined(CBMC)
INLINE vec
fine_operand(vec v, vec wrong)
{
	if (wasm_v128_any_true(wrong))
		__builtin_trap();
	return v;
}
#define FINE_PLACES(v) ({ const vec p_ = v; fine_operand(p_, wasm_i8x16_gt(p_, wasm_i8x16_const_splat(15))); })
#define FINE_FACTOR(a, b) ({ const vec f_ = b, l_ = wasm_i16x8_const_splat(-32768); fine_operand(f_, wasm_v128_and(wasm_i16x8_eq(a, l_), wasm_i16x8_eq(f_, l_))); })
#define FINE_MASK(v) ({ const vec m_ = v; fine_operand(m_, wasm_v128_xor(m_, wasm_i16x8_shr(m_, 15))); })
#else
#define FINE_PLACES(v) (v)
#define FINE_FACTOR(a, b) (b)
#define FINE_MASK(v) (v)
#endif
/* The bytes of a at these places, or 0 for negative ones. None may be from 16 to 127. */
#define pick(a, places) wasm_i8x16_relaxed_swizzle(a, FINE_PLACES(places))
/* a * b / 2^15, rounded to the nearest number. Not both may be -32768. */
#define times(a, b) wasm_i16x8_relaxed_q15mulr(a, FINE_FACTOR(a, b))
/* The bits of a where the mask has ones, and those of b elsewhere. All bits of a lane
 * have to be equal in the mask. */
#define choose16(a, b, mask) wasm_i16x8_relaxed_laneselect(a, b, FINE_MASK(mask))

/* Pick bytes of one vector at constant places. A negative one gives zero. */
#define ARE_PLACES(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) ((a) < 16 && (b) < 16 && (c) < 16 && (d) < 16 && \
	(e) < 16 && (f) < 16 && (g) < 16 && (h) < 16 && (i) < 16 && (j) < 16 && (k) < 16 && (l) < 16 && (m) < 16 && (n) < 16 && (o) < 16 && (p) < 16)
#define pick8(a, ...) ({ _Static_assert(ARE_PLACES(__VA_ARGS__), "there are 16 places"); pick(a, KEPT8(__VA_ARGS__)); })
#define SPLAT8(x) KEPT8(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)
#define SPLAT32(x) KEPT16((int16_t) (x), (int16_t) ((x) >> 16), (int16_t) (x), (int16_t) ((x) >> 16), \
	(int16_t) (x), (int16_t) ((x) >> 16), (int16_t) (x), (int16_t) ((x) >> 16))
#define PAIR16(a, b) KEPT16(a, b, a, b, a, b, a, b)

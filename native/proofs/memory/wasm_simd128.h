/* The SIMD operations in plain C, for the proofs about memory. They only have
 * those which the proven files use. */
#pragma once
#include <stdint.h>
#include <string.h>

typedef union {
	uint8_t b[16];
	uint32_t w[4];
} v128_t;

/* The same at any address */
typedef struct {
	v128_t v;
} __attribute__((packed)) Loose;

static inline v128_t
wasm_v128_load(const void *p)
{
	return ((const Loose *) p)->v;
}

static inline void
wasm_v128_store(void *p, v128_t v)
{
	((Loose *) p)->v = v;
}

static inline int
wasm_v128_any_true(v128_t v)
{
	return (v.w[0] | v.w[1] | v.w[2] | v.w[3]) != 0;
}

static inline v128_t
wasm_u32x4_splat(uint32_t x)
{
	return (v128_t) { .w = { x, x, x, x } };
}
#define wasm_u32x4_const_splat(x) wasm_u32x4_splat(x)

static inline v128_t
wasm_v128_and(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] & b.w[0], a.w[1] & b.w[1], a.w[2] & b.w[2], a.w[3] & b.w[3] } };
}

static inline v128_t
wasm_i32x4_add(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] + b.w[0], a.w[1] + b.w[1], a.w[2] + b.w[2], a.w[3] + b.w[3] } };
}

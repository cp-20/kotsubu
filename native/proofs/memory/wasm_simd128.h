/* The SIMD operations in plain C, for the proofs about memory, and for tests
 * which don't run in WebAssembly. They only have those which these files use. */
#pragma once
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef union {
	uint8_t b[16];
	int16_t h[8];
	uint32_t w[4];
	float f[4];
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

/* Eight bytes as larger numbers */
static inline v128_t
wasm_u16x8_load8x8(const void *p)
{
	uint8_t from[8];
	memcpy(from, p, 8);
	v128_t v;
	for (int i = 0; i < 8; i++)
		v.h[i] = from[i];
	return v;
}

static inline v128_t
wasm_v128_load32_zero(const void *p)
{
	v128_t v = { .w = { 0, 0, 0, 0 } };
	memcpy(&v, p, 4);
	return v;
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

/* One value for each of n parts */
#define EACH(n, part, value) ({ \
	v128_t r_; \
	for (int i = 0; i < n; i++) \
		r_.part[i] = value; \
	r_; \
})

static inline v128_t
wasm_u32x4_splat(uint32_t x)
{
	return (v128_t) { .w = { x, x, x, x } };
}
#define wasm_u32x4_const_splat(x) wasm_u32x4_splat(x)
#define wasm_i32x4_splat(x) wasm_u32x4_splat((uint32_t) (x))
#define wasm_i32x4_const_splat(x) wasm_i32x4_splat(x)

static inline v128_t
wasm_i16x8_splat(int16_t x)
{
	return EACH(8, h, x);
}
#define wasm_i16x8_const_splat(x) wasm_i16x8_splat(x)

static inline v128_t
wasm_i8x16_splat(int8_t x)
{
	return EACH(16, b, (uint8_t) x);
}

#define wasm_i8x16_const_splat(x) wasm_i8x16_splat(x)

static inline v128_t
wasm_i32x4_make(int32_t a, int32_t b, int32_t c, int32_t d)
{
	return (v128_t) { .w = { (uint32_t) a, (uint32_t) b, (uint32_t) c, (uint32_t) d } };
}

static inline v128_t
wasm_f32x4_make(float a, float b, float c, float d)
{
	return (v128_t) { .f = { a, b, c, d } };
}

static inline v128_t
wasm_f32x4_splat(float x)
{
	return (v128_t) { .f = { x, x, x, x } };
}
#define wasm_f32x4_const_splat(x) wasm_f32x4_splat(x)

static inline v128_t
wasm_v128_and(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] & b.w[0], a.w[1] & b.w[1], a.w[2] & b.w[2], a.w[3] & b.w[3] } };
}

static inline v128_t
wasm_v128_or(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3] } };
}

static inline v128_t
wasm_v128_not(v128_t a)
{
	return (v128_t) { .w = { ~a.w[0], ~a.w[1], ~a.w[2], ~a.w[3] } };
}

static inline v128_t
wasm_i32x4_add(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] + b.w[0], a.w[1] + b.w[1], a.w[2] + b.w[2], a.w[3] + b.w[3] } };
}

static inline v128_t
wasm_i16x8_add(v128_t a, v128_t b)
{
	return EACH(8, h, (int16_t) (uint16_t) (a.h[i] + b.h[i]));
}

static inline v128_t
wasm_i8x16_add(v128_t a, v128_t b)
{
	return EACH(16, b, (uint8_t) (a.b[i] + b.b[i]));
}

static inline v128_t
wasm_u8x16_add_sat(v128_t a, v128_t b)
{
	return EACH(16, b, (uint8_t) (a.b[i] + b.b[i] < 255 ? a.b[i] + b.b[i] : 255));
}

static inline v128_t
wasm_u8x16_min(v128_t a, v128_t b)
{
	return EACH(16, b, a.b[i] < b.b[i] ? a.b[i] : b.b[i]);
}

static inline v128_t
wasm_u8x16_max(v128_t a, v128_t b)
{
	return EACH(16, b, a.b[i] > b.b[i] ? a.b[i] : b.b[i]);
}

/* The product of numbers in units of 1/32768, rounded */
static inline v128_t
wasm_i16x8_q15mulr_sat(v128_t a, v128_t b)
{
	return EACH(8, h, ({
		const int32_t v = (a.h[i] * b.h[i] + 0x4000) >> 15;
		(int16_t) (v < INT16_MAX ? v : INT16_MAX);
	}));
}

static inline v128_t
wasm_i16x8_shl(v128_t a, uint32_t bits)
{
	return EACH(8, h, (int16_t) (uint16_t) ((uint16_t) a.h[i] << (bits & 15)));
}

static inline v128_t
wasm_u16x8_shr(v128_t a, uint32_t bits)
{
	return EACH(8, h, (int16_t) ((uint16_t) a.h[i] >> (bits & 15)));
}

static inline v128_t
wasm_u16x8_extmul_low_u8x16(v128_t a, v128_t b)
{
	return EACH(8, h, (int16_t) (uint16_t) (a.b[i] * b.b[i]));
}

static inline v128_t
wasm_u16x8_extmul_high_u8x16(v128_t a, v128_t b)
{
	return EACH(8, h, (int16_t) (uint16_t) (a.b[i + 8] * b.b[i + 8]));
}

static inline v128_t
wasm_u16x8_extend_low_u8x16(v128_t a)
{
	return EACH(8, h, a.b[i]);
}

static inline v128_t
wasm_u16x8_extend_high_u8x16(v128_t a)
{
	return EACH(8, h, a.b[i + 8]);
}

static inline v128_t
wasm_u32x4_extend_low_u16x8(v128_t a)
{
	return EACH(4, w, (uint16_t) a.h[i]);
}

/* From numbers with a sign to smaller ones without */
static inline v128_t
wasm_u8x16_narrow_i16x8(v128_t a, v128_t b)
{
	return EACH(16, b, ({
		const int v = i < 8 ? a.h[i & 7] : b.h[i & 7];
		(uint8_t) (v < 0 ? 0 : v < 255 ? v : 255);
	}));
}

static inline v128_t
wasm_i16x8_narrow_i32x4(v128_t a, v128_t b)
{
	return EACH(8, h, ({
		const int32_t v = (int32_t) (i < 4 ? a.w[i & 3] : b.w[i & 3]);
		(int16_t) (v < INT16_MIN ? INT16_MIN : v < INT16_MAX ? v : INT16_MAX);
	}));
}

static inline v128_t
wasm_i8x16_shuffle_(v128_t a, v128_t b, const uint8_t from[16])
{
	return EACH(16, b, from[i] & 16 ? b.b[from[i] & 15] : a.b[from[i] & 15]);
}
#define wasm_i8x16_shuffle(a, b, ...) wasm_i8x16_shuffle_(a, b, (const uint8_t[16]) { __VA_ARGS__ })

static inline v128_t
wasm_i32x4_shuffle(v128_t a, v128_t b, int i, int k, int m, int n)
{
	const int from[4] = { i, k, m, n };
	v128_t v;
	for (int j = 0; j < 4; j++)
		v.w[j] = from[j] & 4 ? b.w[from[j] & 3] : a.w[from[j] & 3];
	return v;
}

#define wasm_i32x4_extract_lane(a, i) ((int32_t) (a).w[i])
#define wasm_f32x4_extract_lane(a, i) ((a).f[i])
#define wasm_u8x16_extract_lane(a, i) ((a).b[i])

static inline v128_t
wasm_f32x4_replace_lane(v128_t a, int i, float x)
{
	a.f[i & 3] = x;
	return a;
}

static inline v128_t
wasm_i32x4_min(v128_t a, v128_t b)
{
	return EACH(4, w, (int32_t) a.w[i] < (int32_t) b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_u32x4_min(v128_t a, v128_t b)
{
	return EACH(4, w, a.w[i] < b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_i32x4_sub(v128_t a, v128_t b)
{
	return EACH(4, w, a.w[i] - b.w[i]);
}

static inline v128_t
wasm_i32x4_abs(v128_t a)
{
	return EACH(4, w, a.w[i] >> 31 ? -a.w[i] : a.w[i]);
}

static inline v128_t
wasm_i32x4_shl(v128_t a, uint32_t n)
{
	return EACH(4, w, a.w[i] << (n & 31));
}

static inline v128_t
wasm_f32x4_add(v128_t a, v128_t b)
{
	return EACH(4, f, a.f[i] + b.f[i]);
}

static inline v128_t
wasm_f32x4_sub(v128_t a, v128_t b)
{
	return EACH(4, f, a.f[i] - b.f[i]);
}

static inline v128_t
wasm_f32x4_abs(v128_t a)
{
	return EACH(4, w, a.w[i] & INT32_MAX);
}

static inline v128_t
wasm_f32x4_mul(v128_t a, v128_t b)
{
	return EACH(4, f, a.f[i] * b.f[i]);
}

static inline v128_t
wasm_u32x4_shr(v128_t a, uint32_t n)
{
	return EACH(4, w, a.w[i] >> (n & 31));
}

static inline v128_t
wasm_i32x4_eq(v128_t a, v128_t b)
{
	return EACH(4, w, a.w[i] == b.w[i] ? UINT32_MAX : 0);
}

static inline int
wasm_i32x4_all_true(v128_t v)
{
	return v.w[0] && v.w[1] && v.w[2] && v.w[3];
}

static inline v128_t
wasm_f32x4_ne(v128_t a, v128_t b)
{
	return EACH(4, w, a.f[i] != b.f[i] ? UINT32_MAX : 0);
}

static inline v128_t
wasm_f32x4_min(v128_t a, v128_t b)
{
	return EACH(4, f, isnan(a.f[i]) || a.f[i] < b.f[i] ? a.f[i] : b.f[i]);
}

static inline v128_t
wasm_f32x4_max(v128_t a, v128_t b)
{
	return EACH(4, f, isnan(a.f[i]) || a.f[i] > b.f[i] ? a.f[i] : b.f[i]);
}

/* These take a if one of them is no number. */
static inline v128_t
wasm_f32x4_pmin(v128_t a, v128_t b)
{
	return EACH(4, f, b.f[i] < a.f[i] ? b.f[i] : a.f[i]);
}

static inline v128_t
wasm_f32x4_pmax(v128_t a, v128_t b)
{
	return EACH(4, f, a.f[i] < b.f[i] ? b.f[i] : a.f[i]);
}

static inline v128_t
wasm_f32x4_convert_i32x4(v128_t a)
{
	return EACH(4, f, (float) (int32_t) a.w[i]);
}

static inline v128_t
wasm_i32x4_trunc_sat_f32x4(v128_t a)
{
	return EACH(4, w, ({
		const float v = a.f[i];
		(uint32_t) (v > -2147483648.f ? v < 2147483648.f ? (int32_t) v : INT32_MAX : isnan(v) ? 0 : INT32_MIN);
	}));
}

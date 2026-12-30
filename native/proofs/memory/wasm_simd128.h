/* The SIMD operations in plain C, for the proofs about memory, and for tests
 * which don't run in WebAssembly. They only have those which our files use.
 * native/test/simd.c compares them with the real ones.
 *
 * Results of calculations hardly ever matter for memory. So a proof takes any
 * vector for them, which makes it much faster. Only loads, stores, comparisons,
 * selections of bits, and parts of a vector are exact. "Proof: values" before a
 * function asks for exact calculations. With "Proof: any-loads", loads give any
 * vector, too, if the bytes can be read. That helps if there are many of them,
 * because the solver compares the places of each two. */
#pragma once
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef union {
	uint8_t b[16];
	int16_t h[8];
	uint32_t w[4];
	uint64_t l[2];
	float f[4];
	double d[2];
} v128_t;

/* The same at any address, and parts of it. The solver needs much longer for
 * memcpy(). */
typedef struct {
	v128_t v;
} __attribute__((packed)) Loose;
typedef struct {
	int16_t v;
} __attribute__((packed)) Loose16;
typedef struct {
	uint32_t v;
} __attribute__((packed)) Loose32;
typedef struct {
	uint64_t v;
} __attribute__((packed)) Loose64;

#ifdef CBMC
v128_t nondet_vector(void);
#endif
/* The value of a load of so many bytes from p */
#ifdef ANY_LOADS
#define LOADED(p, size, value) ({ __CPROVER_assert(__CPROVER_r_ok(p, size), "all bytes of a load can be read"); nondet_vector(); })
#else
#define LOADED(p, size, value) (value)
#endif


/* One value for each of n parts, which can depend on i. A loop couldn't be
 * called from other loops that have promises. */
#define WASM_PART(i_, part, value) { enum { i = i_ }; r_.part[i] = value; }
#define PARTS_2(part, value) WASM_PART(0, part, value) WASM_PART(1, part, value)
#define PARTS_4(part, value) PARTS_2(part, value) WASM_PART(2, part, value) WASM_PART(3, part, value)
#define PARTS_8(part, value) PARTS_4(part, value) \
	WASM_PART(4, part, value) WASM_PART(5, part, value) WASM_PART(6, part, value) WASM_PART(7, part, value)
#define PARTS_16(part, value) PARTS_8(part, value) \
	WASM_PART(8, part, value) WASM_PART(9, part, value) WASM_PART(10, part, value) WASM_PART(11, part, value) \
	WASM_PART(12, part, value) WASM_PART(13, part, value) WASM_PART(14, part, value) WASM_PART(15, part, value)
#define EXACT(n, part, value) ({ v128_t r_; PARTS_##n(part, value) r_; })

/* With "Proof: bytewise", each byte is read and written on its own. If a promise is about single
 * bytes in a large object, the solver can lose what is in a vector otherwise. */
static inline v128_t
wasm_v128_load(const void *p)
{
#ifdef BYTEWISE
	return EXACT(16, b, ((const uint8_t *) p)[i]);
#else
	return LOADED(p, 16, ((const Loose *) p)->v);
#endif
}

/* Eight bytes as larger numbers */
static inline v128_t
wasm_u16x8_load8x8(const void *p)
{
	return LOADED(p, 8, ({ const uint64_t from = ((const Loose64 *) p)->v; EXACT(8, h, from >> 8 * i & 255); }));
}

static inline v128_t
wasm_u32x4_load16x4(const void *p)
{
	return LOADED(p, 8, ({ const uint64_t from = ((const Loose64 *) p)->v; EXACT(4, w, from >> 16 * i & 65535); }));
}

static inline v128_t
wasm_v128_load32_zero(const void *p)
{
	return LOADED(p, 4, ((v128_t) { .w = { ((const Loose32 *) p)->v, 0, 0, 0 } }));
}

static inline void
wasm_v128_store(void *p, v128_t v)
{
#ifdef BYTEWISE
#define STORED(k) ((uint8_t *) p)[k] = v.b[k]; ((uint8_t *) p)[k + 1] = v.b[k + 1]; ((uint8_t *) p)[k + 2] = v.b[k + 2]; ((uint8_t *) p)[k + 3] = v.b[k + 3];
	STORED(0) STORED(4) STORED(8) STORED(12)
#undef STORED
#else
	((Loose *) p)->v = v;
#endif
}

static inline int
wasm_v128_any_true(v128_t v)
{
	return (v.w[0] | v.w[1] | v.w[2] | v.w[3]) != 0;
}

#if defined(CBMC) && !defined(VALUES)
#define WASM_EACH(n, part, value) nondet_vector()
#else
#define WASM_EACH EXACT
#endif

static inline v128_t
wasm_v128_load32_splat(const void *p)
{
	return LOADED(p, 4, ({ const uint32_t x = ((const Loose32 *) p)->v; (v128_t) { .w = { x, x, x, x } }; }));
}

static inline v128_t
wasm_v128_load8_splat(const void *p)
{
	return LOADED(p, 1, ({ const uint8_t x = *(const uint8_t *) p; EXACT(16, b, x); }));
}

static inline v128_t
wasm_v128_load16_splat(const void *p)
{
	return LOADED(p, 2, ({ const int16_t x = ((const Loose16 *) p)->v; (v128_t) { .h = { x, x, x, x, x, x, x, x } }; }));
}

static inline v128_t
wasm_v128_load64_zero(const void *p)
{
	return LOADED(p, 8, ((v128_t) { .l = { ((const Loose64 *) p)->v, 0 } }));
}

static inline v128_t
wasm_v128_load32_lane(const void *p, v128_t v, int i)
{
	return LOADED(p, 4, ({ v.w[i & 3] = ((const Loose32 *) p)->v; v; }));
}

static inline v128_t
wasm_v128_load64_lane(const void *p, v128_t v, int i)
{
	v.l[i & 1] = ((const Loose64 *) p)->v;
	return v;
}

static inline void
wasm_v128_store32_lane(void *p, v128_t v, int i)
{
	((Loose32 *) p)->v = v.w[i & 3];
}

static inline void
wasm_v128_store64_lane(void *p, v128_t v, int i)
{
	((Loose64 *) p)->v = v.l[i & 1];
}

static inline void
wasm_v128_store16_lane(void *p, v128_t v, int i)
{
	((Loose16 *) p)->v = v.h[i & 7];
}

static inline void
wasm_v128_store8_lane(void *p, v128_t v, int i)
{
	*(uint8_t *) p = v.b[i & 15];
}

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
	return (v128_t) { .h = { x, x, x, x, x, x, x, x } };
}
#define wasm_i16x8_const_splat(x) wasm_i16x8_splat(x)
#define wasm_i16x8_const(...) ((v128_t) { .h = { __VA_ARGS__ } })

static inline v128_t
wasm_i8x16_splat(int8_t x)
{
	return EXACT(16, b, (uint8_t) x);
}

#define wasm_i8x16_const_splat(x) wasm_i8x16_splat(x)
#define wasm_u8x16_splat(x) wasm_i8x16_splat((int8_t) (x))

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

/* With "values", promises are about lanes of 16 bits. If CBMC knows nothing about a vector, it can
 * believe that its lanes of 32 bits have other values than those of 16 bits. */
#ifdef VALUES
#define BITS(value_of) EXACT(8, h, (int16_t) value_of(h, i))
#else
#define BITS(value_of) ((v128_t) { .w = { value_of(w, 0), value_of(w, 1), value_of(w, 2), value_of(w, 3) } })
#endif

static inline v128_t
wasm_v128_and(v128_t a, v128_t b)
{
#define BOTH(part, k) (a.part[k] & b.part[k])
	return BITS(BOTH);
}

static inline v128_t
wasm_v128_or(v128_t a, v128_t b)
{
#define ANY(part, k) (a.part[k] | b.part[k])
	return BITS(ANY);
}

static inline v128_t
wasm_v128_not(v128_t a)
{
#define INVERSE(part, k) (~a.part[k])
	return BITS(INVERSE);
}
#undef BITS
#undef BOTH
#undef ANY
#undef INVERSE

static inline v128_t
wasm_i32x4_add(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] + b.w[0], a.w[1] + b.w[1], a.w[2] + b.w[2], a.w[3] + b.w[3] } };
}

static inline v128_t
wasm_i16x8_add(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.h[i] + b.h[i]));
}

static inline v128_t
wasm_i8x16_add(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) (a.b[i] + b.b[i]));
}

static inline v128_t
wasm_u8x16_add_sat(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) (a.b[i] + b.b[i] < 255 ? a.b[i] + b.b[i] : 255));
}

static inline v128_t
wasm_u8x16_sub_sat(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, a.b[i] > b.b[i] ? a.b[i] - b.b[i] : 0);
}

/* The nearest number with a sign */
#define NEAREST(x, least, most) ({ const int x_ = (x); x_ < (least) ? (least) : x_ > (most) ? (most) : x_; })

static inline v128_t
wasm_i8x16_add_sat(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) NEAREST((int8_t) a.b[i] + (int8_t) b.b[i], INT8_MIN, INT8_MAX));
}

static inline v128_t
wasm_i8x16_sub_sat(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) NEAREST((int8_t) a.b[i] - (int8_t) b.b[i], INT8_MIN, INT8_MAX));
}

static inline v128_t
wasm_i16x8_add_sat(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) NEAREST(a.h[i] + b.h[i], INT16_MIN, INT16_MAX));
}

static inline v128_t
wasm_i16x8_sub_sat(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) NEAREST(a.h[i] - b.h[i], INT16_MIN, INT16_MAX));
}

static inline v128_t
wasm_u16x8_add_sat(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, ({
		const uint32_t v = (uint16_t) a.h[i] + (uint32_t) (uint16_t) b.h[i];
		(int16_t) (uint16_t) (v < 65535 ? v : 65535);
	}));
}

static inline v128_t
wasm_u8x16_shr(v128_t a, uint32_t bits)
{
	return WASM_EACH(16, b, (uint8_t) (a.b[i] >> (bits & 7)));
}

static inline v128_t
wasm_u8x16_min(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, a.b[i] < b.b[i] ? a.b[i] : b.b[i]);
}

static inline v128_t
wasm_u8x16_max(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, a.b[i] > b.b[i] ? a.b[i] : b.b[i]);
}

static inline v128_t
wasm_i8x16_min(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (int8_t) a.b[i] < (int8_t) b.b[i] ? a.b[i] : b.b[i]);
}

static inline v128_t
wasm_i8x16_max(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (int8_t) a.b[i] > (int8_t) b.b[i] ? a.b[i] : b.b[i]);
}

/* The product of numbers in units of 1/32768, rounded */
static inline v128_t
wasm_i16x8_q15mulr_sat(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, ({
		const int32_t v = (a.h[i] * b.h[i] + 0x4000) >> 15;
		(int16_t) (v < INT16_MAX ? v : INT16_MAX);
	}));
}

static inline v128_t
wasm_i16x8_shl(v128_t a, uint32_t bits)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) ((uint16_t) a.h[i] << (bits & 15)));
}

static inline v128_t
wasm_u16x8_shr(v128_t a, uint32_t bits)
{
	return WASM_EACH(8, h, (int16_t) ((uint16_t) a.h[i] >> (bits & 15)));
}

static inline v128_t
wasm_u16x8_extmul_low_u8x16(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.b[i] * b.b[i]));
}

static inline v128_t
wasm_u16x8_extmul_high_u8x16(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.b[i + 8] * b.b[i + 8]));
}

static inline v128_t
wasm_u16x8_extend_low_u8x16(v128_t a)
{
	return WASM_EACH(8, h, a.b[i]);
}

static inline v128_t
wasm_u16x8_extend_high_u8x16(v128_t a)
{
	return WASM_EACH(8, h, a.b[i + 8]);
}

static inline v128_t
wasm_u32x4_extend_low_u16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint16_t) a.h[i]);
}

/* From numbers with a sign to smaller ones without */
static inline v128_t
wasm_u8x16_narrow_i16x8(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, ({
		const int v = i < 8 ? a.h[i & 7] : b.h[i & 7];
		(uint8_t) (v < 0 ? 0 : v < 255 ? v : 255);
	}));
}

static inline v128_t
wasm_i16x8_narrow_i32x4(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, ({
		const int32_t v = (int32_t) (i < 4 ? a.w[i & 3] : b.w[i & 3]);
		(int16_t) (v < INT16_MIN ? INT16_MIN : v < INT16_MAX ? v : INT16_MAX);
	}));
}

static inline v128_t
wasm_i8x16_shuffle_(v128_t a, v128_t b, const uint8_t from[16])
{
	return WASM_EACH(16, b, from[i] & 16 ? b.b[from[i] & 15] : a.b[from[i] & 15]);
}
#define wasm_i8x16_shuffle(a, b, ...) wasm_i8x16_shuffle_(a, b, (const uint8_t[16]) { __VA_ARGS__ })

static inline v128_t
wasm_i32x4_shuffle(v128_t a, v128_t b, int i, int k, int m, int n)
{
#define FROM(i) ((i) & 4 ? b.w[(i) & 3] : a.w[(i) & 3])
	return (v128_t) { .w = { FROM(i), FROM(k), FROM(m), FROM(n) } };
#undef FROM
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
	return WASM_EACH(4, w, (int32_t) a.w[i] < (int32_t) b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_u32x4_max(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, a.w[i] > b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_u32x4_extmul_low_u16x8(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, (uint32_t) (uint16_t) a.h[i] * (uint16_t) b.h[i]);
}

static inline v128_t
wasm_u32x4_extmul_high_u16x8(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, (uint32_t) (uint16_t) a.h[i + 4] * (uint16_t) b.h[i + 4]);
}

static inline v128_t
wasm_u32x4_min(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, a.w[i] < b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_i32x4_sub(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, a.w[i] - b.w[i]);
}

static inline v128_t
wasm_i32x4_abs(v128_t a)
{
	return WASM_EACH(4, w, a.w[i] >> 31 ? -a.w[i] : a.w[i]);
}

static inline v128_t
wasm_i32x4_shl(v128_t a, uint32_t n)
{
	return WASM_EACH(4, w, a.w[i] << (n & 31));
}

static inline v128_t
wasm_f32x4_add(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, a.f[i] + b.f[i]);
}

static inline v128_t
wasm_f32x4_sub(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, a.f[i] - b.f[i]);
}

static inline v128_t
wasm_f32x4_abs(v128_t a)
{
	return WASM_EACH(4, w, a.w[i] & INT32_MAX);
}

static inline v128_t
wasm_f32x4_sqrt(v128_t a)
{
	return WASM_EACH(4, f, sqrtf(a.f[i]));
}

static inline v128_t
wasm_f32x4_mul(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, a.f[i] * b.f[i]);
}

static inline v128_t
wasm_u32x4_shr(v128_t a, uint32_t n)
{
	return WASM_EACH(4, w, a.w[i] >> (n & 31));
}

static inline v128_t
wasm_i32x4_eq(v128_t a, v128_t b)
{
	return EXACT(4, w, a.w[i] == b.w[i] ? UINT32_MAX : 0);
}

static inline int
wasm_i32x4_all_true(v128_t v)
{
	return v.w[0] && v.w[1] && v.w[2] && v.w[3];
}

static inline int
wasm_i8x16_all_true(v128_t v)
{
#define SOME(i) (v.b[i] != 0)
	return SOME(0) && SOME(1) && SOME(2) && SOME(3) && SOME(4) && SOME(5) && SOME(6) && SOME(7)
		&& SOME(8) && SOME(9) && SOME(10) && SOME(11) && SOME(12) && SOME(13) && SOME(14) && SOME(15);
#undef SOME
}

static inline v128_t
wasm_f32x4_ne(v128_t a, v128_t b)
{
	return EXACT(4, w, a.f[i] != b.f[i] ? UINT32_MAX : 0);
}

static inline v128_t
wasm_f32x4_gt(v128_t a, v128_t b)
{
	return EXACT(4, w, a.f[i] > b.f[i] ? UINT32_MAX : 0);
}

static inline v128_t
wasm_f32x4_lt(v128_t a, v128_t b)
{
	return EXACT(4, w, a.f[i] < b.f[i] ? UINT32_MAX : 0);
}

static inline v128_t
wasm_f32x4_le(v128_t a, v128_t b)
{
	return EXACT(4, w, a.f[i] <= b.f[i] ? UINT32_MAX : 0);
}

static inline v128_t
wasm_f32x4_min(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, isnan(a.f[i]) || a.f[i] < b.f[i] ? a.f[i] : b.f[i]);
}

static inline v128_t
wasm_f32x4_max(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, isnan(a.f[i]) || a.f[i] > b.f[i] ? a.f[i] : b.f[i]);
}

/* These take a if one of them is no number. */
static inline v128_t
wasm_f32x4_pmin(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, b.f[i] < a.f[i] ? b.f[i] : a.f[i]);
}

static inline v128_t
wasm_f32x4_pmax(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, a.f[i] < b.f[i] ? b.f[i] : a.f[i]);
}

static inline v128_t
wasm_f32x4_convert_i32x4(v128_t a)
{
	return WASM_EACH(4, f, (float) (int32_t) a.w[i]);
}

static inline v128_t
wasm_i32x4_trunc_sat_f32x4(v128_t a)
{
	return WASM_EACH(4, w, ({
		const float v = a.f[i];
		(uint32_t) (v > -2147483648.f ? v < 2147483648.f ? (int32_t) v : INT32_MAX : isnan(v) ? 0 : INT32_MIN);
	}));
}

static inline v128_t
wasm_u32x4_trunc_sat_f32x4(v128_t a)
{
	return WASM_EACH(4, w, a.f[i] > -1.f ? a.f[i] < 4294967296.f ? (uint32_t) a.f[i] : UINT32_MAX : 0);
}

/* ---- Comparisons ---- */

#define WASM_COMPARE(name, n, part, holds, all) \
static inline v128_t \
name(v128_t a, v128_t b) \
{ \
	return EXACT(n, part, holds ? all : 0); \
}
WASM_COMPARE(wasm_i8x16_eq, 16, b, a.b[i] == b.b[i], 255)
WASM_COMPARE(wasm_i8x16_ne, 16, b, a.b[i] != b.b[i], 255)
WASM_COMPARE(wasm_i8x16_gt, 16, b, (int8_t) a.b[i] > (int8_t) b.b[i], 255)
WASM_COMPARE(wasm_i8x16_lt, 16, b, (int8_t) a.b[i] < (int8_t) b.b[i], 255)
WASM_COMPARE(wasm_u8x16_gt, 16, b, a.b[i] > b.b[i], 255)
WASM_COMPARE(wasm_u8x16_lt, 16, b, a.b[i] < b.b[i], 255)
WASM_COMPARE(wasm_u8x16_ge, 16, b, a.b[i] >= b.b[i], 255)
WASM_COMPARE(wasm_i16x8_eq, 8, h, a.h[i] == b.h[i], -1)
WASM_COMPARE(wasm_i16x8_ne, 8, h, a.h[i] != b.h[i], -1)
WASM_COMPARE(wasm_i16x8_gt, 8, h, a.h[i] > b.h[i], -1)
WASM_COMPARE(wasm_i16x8_ge, 8, h, a.h[i] >= b.h[i], -1)
WASM_COMPARE(wasm_i16x8_lt, 8, h, a.h[i] < b.h[i], -1)
WASM_COMPARE(wasm_u16x8_ge, 8, h, (uint16_t) a.h[i] >= (uint16_t) b.h[i], -1)
WASM_COMPARE(wasm_i16x8_le, 8, h, a.h[i] <= b.h[i], -1)
WASM_COMPARE(wasm_i32x4_ne, 4, w, a.w[i] != b.w[i], UINT32_MAX)
WASM_COMPARE(wasm_i32x4_lt, 4, w, (int32_t) a.w[i] < (int32_t) b.w[i], UINT32_MAX)
WASM_COMPARE(wasm_i32x4_gt, 4, w, (int32_t) a.w[i] > (int32_t) b.w[i], UINT32_MAX)
WASM_COMPARE(wasm_u32x4_gt, 4, w, a.w[i] > b.w[i], UINT32_MAX)
WASM_COMPARE(wasm_u32x4_ge, 4, w, a.w[i] >= b.w[i], UINT32_MAX)
WASM_COMPARE(wasm_i64x2_eq, 2, l, a.l[i] == b.l[i], UINT64_MAX)
WASM_COMPARE(wasm_f64x2_lt, 2, l, a.d[i] < b.d[i], UINT64_MAX)

/* The highest bit of each part */
static inline uint32_t
wasm_i8x16_bitmask(v128_t v)
{
#define BIT(i) (uint32_t) (v.b[i] >> 7) << i
	return BIT(0) | BIT(1) | BIT(2) | BIT(3) | BIT(4) | BIT(5) | BIT(6) | BIT(7)
		| BIT(8) | BIT(9) | BIT(10) | BIT(11) | BIT(12) | BIT(13) | BIT(14) | BIT(15);
#undef BIT
}

static inline uint32_t
wasm_i16x8_bitmask(v128_t v)
{
#define BIT(i) (uint32_t) (v.h[i] < 0) << i
	return BIT(0) | BIT(1) | BIT(2) | BIT(3) | BIT(4) | BIT(5) | BIT(6) | BIT(7);
#undef BIT
}

static inline uint32_t
wasm_i32x4_bitmask(v128_t v)
{
	return v.w[0] >> 31 | v.w[1] >> 31 << 1 | v.w[2] >> 31 << 2 | v.w[3] >> 31 << 3;
}

static inline uint32_t
wasm_i64x2_bitmask(v128_t v)
{
	return (uint32_t) (v.l[0] >> 63 | v.l[1] >> 63 << 1);
}

/* ---- Bits, and parts of vectors ---- */

static inline v128_t
wasm_v128_xor(v128_t a, v128_t b)
{
	return (v128_t) { .w = { a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2], a.w[3] ^ b.w[3] } };
}

static inline v128_t
wasm_v128_andnot(v128_t a, v128_t b)
{
	return wasm_v128_and(a, wasm_v128_not(b));
}

static inline v128_t
wasm_v128_bitselect(v128_t a, v128_t b, v128_t mask)
{
	return wasm_v128_or(wasm_v128_and(a, mask), wasm_v128_andnot(b, mask));
}

static inline v128_t
wasm_u64x2_make(uint64_t a, uint64_t b)
{
	return (v128_t) { .l = { a, b } };
}
#define wasm_i64x2_const(a, b) wasm_u64x2_make((uint64_t) (a), (uint64_t) (b))
#define wasm_i64x2_splat(x) wasm_u64x2_make((uint64_t) (x), (uint64_t) (x))
#define wasm_i64x2_const_splat(x) wasm_i64x2_splat(x)
#define wasm_i32x4_const(a, b, c, d) wasm_i32x4_make(a, b, c, d)
#define wasm_i8x16_const(...) ({ const int8_t c_[16] = { __VA_ARGS__ }; EXACT(16, b, (uint8_t) c_[i]); })
#ifdef CBMC
/* The volatile load in simd.h is for code generation. A loop contract
 * can forget a static array declared inside the loop, even a constant.
 * Give every pass the very same bytes, including negative ones. */
#define KEPT8(...) ((v128_t) { .b = { __VA_ARGS__ } })
#endif

static inline v128_t
wasm_f64x2_make(double a, double b)
{
	return (v128_t) { .d = { a, b } };
}
#define wasm_f64x2_splat(x) wasm_f64x2_make(x, x)
#define wasm_f64x2_const_splat(x) wasm_f64x2_make(x, x)

#define wasm_i16x8_extract_lane(a, i) ((a).h[i])
#define wasm_u16x8_extract_lane(a, i) ((uint16_t) (a).h[i])
#define wasm_u32x4_extract_lane(a, i) ((a).w[i])
#define wasm_i64x2_extract_lane(a, i) ((int64_t) (a).l[i])
#define wasm_f64x2_extract_lane(a, i) ((a).d[i])

static inline v128_t
wasm_i16x8_replace_lane(v128_t a, int i, int16_t x)
{
	a.h[i & 7] = x;
	return a;
}

static inline v128_t
wasm_i64x2_shuffle(v128_t a, v128_t b, int i, int k)
{
	return (v128_t) { .l = { i & 2 ? b.l[i & 1] : a.l[i & 1], k & 2 ? b.l[k & 1] : a.l[k & 1] } };
}

static inline v128_t
wasm_i16x8_shuffle_(v128_t a, v128_t b, const uint8_t from[8])
{
	return EXACT(8, h, from[i] & 8 ? b.h[from[i] & 7] : a.h[from[i] & 7]);
}
#define wasm_i16x8_shuffle(a, b, ...) wasm_i16x8_shuffle_(a, b, (const uint8_t[8]) { __VA_ARGS__ })

static inline v128_t
wasm_i8x16_swizzle(v128_t a, v128_t from)
{
	return WASM_EACH(16, b, from.b[i] < 16 ? a.b[from.b[i] & 15] : 0);
}

/* ---- Relaxed operations ----
 *
 * Some of their results depend on the CPU. Our files don't use those: of
 * -32768 * -32768, of places from 16 to 127, of masks whose lanes have
 * different bits, and of numbers above 127 in b for sums of products. */
#define wasm_i16x8_relaxed_q15mulr(a, b) wasm_i16x8_q15mulr_sat(a, b)
#define wasm_i8x16_relaxed_swizzle(a, from) wasm_i8x16_swizzle(a, from)
#define wasm_i16x8_relaxed_laneselect(a, b, mask) wasm_v128_bitselect(a, b, mask)

static inline v128_t
wasm_i16x8_relaxed_dot_i8x16_i7x16(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) ((int8_t) a.b[2 * i] * b.b[2 * i] + (int8_t) a.b[2 * i + 1] * b.b[2 * i + 1]));
}

/* ---- Calculations ---- */

static inline v128_t
wasm_i8x16_sub(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) (a.b[i] - b.b[i]));
}

static inline v128_t
wasm_u16x8_sub_sat(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) ((uint16_t) a.h[i] > (uint16_t) b.h[i] ? (uint16_t) a.h[i] - (uint16_t) b.h[i] : 0));
}

static inline v128_t
wasm_i8x16_shl(v128_t a, uint32_t bits)
{
	return WASM_EACH(16, b, (uint8_t) (a.b[i] << (bits & 7)));
}

static inline v128_t
wasm_i8x16_abs(v128_t a)
{
	return WASM_EACH(16, b, a.b[i] & 128 ? (uint8_t) -a.b[i] : a.b[i]);
}

static inline v128_t
wasm_u8x16_avgr(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, (uint8_t) ((a.b[i] + b.b[i] + 1) >> 1));
}

static inline v128_t
wasm_i8x16_narrow_i16x8(v128_t a, v128_t b)
{
	return WASM_EACH(16, b, ({
		const int v = i < 8 ? a.h[i & 7] : b.h[i & 7];
		(uint8_t) (v < -128 ? -128 : v < 127 ? v : 127);
	}));
}

static inline v128_t
wasm_i16x8_sub(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.h[i] - b.h[i]));
}

static inline v128_t
wasm_i16x8_mul(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.h[i] * b.h[i]));
}

static inline v128_t
wasm_i16x8_abs(v128_t a)
{
	return WASM_EACH(8, h, (int16_t) (uint16_t) (a.h[i] < 0 ? -a.h[i] : a.h[i]));
}

static inline v128_t
wasm_i16x8_min(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, a.h[i] < b.h[i] ? a.h[i] : b.h[i]);
}

static inline v128_t
wasm_i16x8_max(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, a.h[i] > b.h[i] ? a.h[i] : b.h[i]);
}

static inline v128_t
wasm_u16x8_min(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (uint16_t) a.h[i] < (uint16_t) b.h[i] ? a.h[i] : b.h[i]);
}

static inline v128_t
wasm_u16x8_max(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, (uint16_t) a.h[i] > (uint16_t) b.h[i] ? a.h[i] : b.h[i]);
}

static inline v128_t
wasm_i16x8_shr(v128_t a, uint32_t bits)
{
	return WASM_EACH(8, h, (int16_t) (a.h[i] >> (bits & 15)));
}

static inline v128_t
wasm_i16x8_extend_low_i8x16(v128_t a)
{
	return WASM_EACH(8, h, (int8_t) a.b[i]);
}

static inline v128_t
wasm_i16x8_extend_high_i8x16(v128_t a)
{
	return WASM_EACH(8, h, (int8_t) a.b[i + 8]);
}

static inline v128_t
wasm_u16x8_extadd_pairwise_u8x16(v128_t a)
{
	return WASM_EACH(8, h, (int16_t) (a.b[2 * i] + a.b[2 * i + 1]));
}

/* From numbers with a sign to smaller ones without */
static inline v128_t
wasm_u16x8_narrow_i32x4(v128_t a, v128_t b)
{
	return WASM_EACH(8, h, ({
		const int32_t v = (int32_t) (i < 4 ? a.w[i & 3] : b.w[i & 3]);
		(int16_t) (uint16_t) (v < 0 ? 0 : v < UINT16_MAX ? v : UINT16_MAX);
	}));
}

/* Sums of two products */
static inline v128_t
wasm_i32x4_dot_i16x8(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, (uint32_t) (a.h[2 * i] * b.h[2 * i]) + (uint32_t) (a.h[2 * i + 1] * b.h[2 * i + 1]));
}

static inline v128_t
wasm_i32x4_mul(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, a.w[i] * b.w[i]);
}

static inline v128_t
wasm_i32x4_max(v128_t a, v128_t b)
{
	return WASM_EACH(4, w, (int32_t) a.w[i] > (int32_t) b.w[i] ? a.w[i] : b.w[i]);
}

static inline v128_t
wasm_i32x4_shr(v128_t a, uint32_t n)
{
	return WASM_EACH(4, w, (uint32_t) ((int32_t) a.w[i] >> (n & 31)));
}

static inline v128_t
wasm_i32x4_extend_low_i16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint32_t) a.h[i]);
}

static inline v128_t
wasm_i32x4_extend_high_i16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint32_t) a.h[i + 4]);
}

static inline v128_t
wasm_u32x4_extend_high_u16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint16_t) a.h[i + 4]);
}

static inline v128_t
wasm_u32x4_extadd_pairwise_u16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint32_t) (uint16_t) a.h[2 * i] + (uint16_t) a.h[2 * i + 1]);
}

static inline v128_t
wasm_i32x4_extadd_pairwise_i16x8(v128_t a)
{
	return WASM_EACH(4, w, (uint32_t) (a.h[2 * i] + a.h[2 * i + 1]));
}

static inline v128_t
wasm_i64x2_add(v128_t a, v128_t b)
{
	return WASM_EACH(2, l, a.l[i] + b.l[i]);
}

static inline v128_t
wasm_i64x2_shl(v128_t a, uint32_t bits)
{
	return WASM_EACH(2, l, a.l[i] << (bits & 63));
}

static inline v128_t
wasm_i64x2_sub(v128_t a, v128_t b)
{
	return WASM_EACH(2, l, a.l[i] - b.l[i]);
}

static inline v128_t
wasm_u64x2_extmul_low_u32x4(v128_t a, v128_t b)
{
	return WASM_EACH(2, l, (uint64_t) a.w[i] * b.w[i]);
}

static inline v128_t
wasm_u64x2_extmul_high_u32x4(v128_t a, v128_t b)
{
	return WASM_EACH(2, l, (uint64_t) a.w[i + 2] * b.w[i + 2]);
}

static inline v128_t
wasm_f32x4_div(v128_t a, v128_t b)
{
	return WASM_EACH(4, f, a.f[i] / b.f[i]);
}

static inline v128_t
wasm_f64x2_add(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, a.d[i] + b.d[i]);
}

static inline v128_t
wasm_f64x2_sub(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, a.d[i] - b.d[i]);
}

static inline v128_t
wasm_f64x2_mul(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, a.d[i] * b.d[i]);
}

static inline v128_t
wasm_f64x2_convert_low_i32x4(v128_t a)
{
	return (v128_t) { .d = { (int32_t) a.w[0], (int32_t) a.w[1] } };
}

static inline v128_t
wasm_f64x2_div(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, a.d[i] / b.d[i]);
}

/* These take a if one of them is no number. */
static inline v128_t
wasm_f64x2_pmin(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, b.d[i] < a.d[i] ? b.d[i] : a.d[i]);
}

static inline v128_t
wasm_f64x2_pmax(v128_t a, v128_t b)
{
	return WASM_EACH(2, d, a.d[i] < b.d[i] ? b.d[i] : a.d[i]);
}

static inline v128_t
wasm_f64x2_floor(v128_t a)
{
	return WASM_EACH(2, d, floor(a.d[i]));
}

static inline v128_t
wasm_f64x2_ceil(v128_t a)
{
	return WASM_EACH(2, d, ceil(a.d[i]));
}

static inline v128_t
wasm_f64x2_abs(v128_t a)
{
	return WASM_EACH(2, l, a.l[i] & INT64_MAX);
}

WASM_COMPARE(wasm_i32x4_ge, 4, w, (int32_t) a.w[i] >= (int32_t) b.w[i], UINT32_MAX)

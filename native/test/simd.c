/* Prints a sum of the results of each SIMD operation for random vectors.
 * simd.sh compares those of WebAssembly with the ones of the stand-ins in
 * proofs/memory/wasm_simd128.h. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <wasm_simd128.h>

static uint64_t seed;

static uint32_t
draw(void)
{
	seed = seed * 6364136223846793005u + 1442695040888963407u;
	return (uint32_t) (seed >> 32);
}

/* Bytes that are often the smallest and largest numbers, or the same ones */
static v128_t
vector(void)
{
	static const uint8_t edges[8] = { 0, 1, 127, 128, 129, 254, 255, 3 };
	uint8_t b[16];
	const uint32_t kind = draw() % 4;
	for (int i = 0; i < 16; i++)
		b[i] = (uint8_t) (kind == 0 ? draw() : kind == 1 ? edges[draw() % 8] : kind == 2 ? edges[draw() % 2 * 6] : (i & 1) * 255 * (draw() & 1));
	return wasm_v128_load(b);
}

/* Four or two numbers of an ordinary size */
static v128_t
floats(void)
{
	float f[4];
	for (int i = 0; i < 4; i++)
		f[i] = draw() % 8 ? (float) (int32_t) draw() / (float) (1 << draw() % 31) : i & 1 ? NAN : -0.f;
	return wasm_v128_load(f);
}

static v128_t
doubles(void)
{
	double d[2];
	for (int i = 0; i < 2; i++)
		d[i] = draw() % 8 ? (int32_t) draw() / (double) (1 << draw() % 31) : i & 1 ? NAN : -0.;
	return wasm_v128_load(d);
}

static void
add(uint64_t *sum, v128_t v)
{
	uint32_t w[4];
	memcpy(w, &v, 16);
	for (int i = 0; i < 4; i++)
		*sum = (*sum ^ w[i]) * 1099511628211u;
}

/* No number has many forms. */
static v128_t
same_nan(v128_t v)
{
	float f[4];
	memcpy(f, &v, 16);
	for (int i = 0; i < 4; i++)
		if (isnan(f[i]))
			f[i] = 12345;
	return wasm_v128_load(f);
}

static v128_t
same_nan2(v128_t v)
{
	double d[2];
	memcpy(d, &v, 16);
	for (int i = 0; i < 2; i++)
		if (isnan(d[i]))
			d[i] = 12345;
	return wasm_v128_load(d);
}

#define TEST(name, result) do { \
	uint64_t sum = 0; \
	seed = 1; \
	for (int i = 0; i < 20000; i++) { \
		const v128_t a = vector(), b = vector(), c = vector(), p = floats(), q = floats(), x = doubles(), y = doubles(); \
		const uint32_t n = draw(); \
		(void) a, (void) b, (void) c, (void) p, (void) q, (void) x, (void) y, (void) n; \
		add(&sum, result); \
	} \
	printf("%s %016llx\n", #name, (unsigned long long) sum); \
} while (0)
#define ONE(name) TEST(name, wasm_##name(a))
#define TWO(name) TEST(name, wasm_##name(a, b))
#define SHIFT(name) TEST(name, wasm_##name(a, n))
#define NUMBER(name) TEST(name, wasm_u32x4_splat((uint32_t) wasm_##name(a)))
#define FLOAT(name) TEST(name, same_nan(wasm_##name(p, q)))
#define DOUBLE(name) TEST(name, same_nan2(wasm_##name(x, y)))

int
main(void)
{
	uint8_t m[32];
	TWO(v128_and); TWO(v128_or); TWO(v128_xor); TWO(v128_andnot); ONE(v128_not);
	TEST(v128_bitselect, wasm_v128_bitselect(a, b, c));
	NUMBER(v128_any_true); NUMBER(i32x4_all_true); NUMBER(i8x16_bitmask); NUMBER(i16x8_bitmask); NUMBER(i32x4_bitmask); NUMBER(i8x16_all_true);
	TWO(i8x16_eq); TWO(i8x16_ne); TWO(i8x16_gt); TWO(i8x16_lt); TWO(i64x2_eq); NUMBER(i64x2_bitmask); TWO(u8x16_gt); TWO(u8x16_lt); TWO(u8x16_ge); TWO(u16x8_ge); TWO(i16x8_eq); TWO(i16x8_ne); TWO(i16x8_gt); TWO(i16x8_lt); TWO(i16x8_ge); TWO(i16x8_le); TWO(u32x4_gt);
	TWO(i32x4_eq); TWO(i32x4_ne); TWO(i32x4_lt); TWO(i32x4_gt); TWO(i32x4_ge); TWO(u32x4_ge);
	TEST(f32x4_gt, wasm_f32x4_gt(p, q)); TEST(f32x4_lt, wasm_f32x4_lt(p, q)); TEST(f32x4_le, wasm_f32x4_le(p, q)); TEST(f32x4_le same, wasm_f32x4_le(p, p)); TEST(f32x4_ne, wasm_f32x4_ne(p, q)); TEST(f32x4_ne same, wasm_f32x4_ne(p, p)); TEST(f64x2_lt, wasm_f64x2_lt(x, y));
	TWO(i8x16_add); TWO(i8x16_sub); TWO(u8x16_add_sat); TWO(u8x16_sub_sat); TWO(i8x16_add_sat); TWO(i8x16_sub_sat); TWO(i16x8_add_sat); TWO(i16x8_sub_sat); TWO(u16x8_sub_sat); SHIFT(i8x16_shl); TWO(u8x16_min); TWO(u8x16_max); TWO(i8x16_min); TWO(i8x16_max); TWO(u8x16_avgr); ONE(i8x16_abs); TWO(i8x16_swizzle);
	TWO(u8x16_narrow_i16x8); TWO(i8x16_narrow_i16x8);
	TWO(i16x8_add); TWO(i16x8_sub); TWO(i16x8_mul); TWO(i16x8_min); TWO(i16x8_max); TWO(u16x8_min); TWO(u16x8_max); TWO(u16x8_add_sat); ONE(i16x8_abs); TWO(i16x8_q15mulr_sat);
	/* Only what doesn't depend on the CPU */
	TEST(i16x8_relaxed_q15mulr, wasm_i16x8_relaxed_q15mulr(a, wasm_v128_or(b, wasm_i16x8_splat(1))));
	TEST(i8x16_relaxed_swizzle, wasm_i8x16_relaxed_swizzle(a, wasm_v128_and(b, wasm_i8x16_splat(-113))));
	TEST(i16x8_relaxed_laneselect, wasm_i16x8_relaxed_laneselect(a, b, wasm_i16x8_gt(b, c)));
	TEST(i16x8_relaxed_dot_i8x16_i7x16, wasm_i16x8_relaxed_dot_i8x16_i7x16(a, wasm_v128_and(b, wasm_i8x16_splat(127))));
	SHIFT(u8x16_shr); SHIFT(i64x2_shl); SHIFT(i16x8_shl); SHIFT(i16x8_shr); SHIFT(u16x8_shr);
	TWO(u16x8_extmul_low_u8x16); TWO(u16x8_extmul_high_u8x16); ONE(u16x8_extend_low_u8x16); ONE(u16x8_extend_high_u8x16);
	ONE(i16x8_extend_low_i8x16); ONE(i16x8_extend_high_i8x16); ONE(u16x8_extadd_pairwise_u8x16);
	TWO(i16x8_narrow_i32x4); TWO(u16x8_narrow_i32x4);
	TWO(i32x4_add); TWO(i32x4_sub); TWO(i32x4_mul); TWO(i32x4_min); TWO(i32x4_max); TWO(u32x4_min); TWO(u32x4_max); ONE(i32x4_abs); TWO(i32x4_dot_i16x8);
	SHIFT(i32x4_shl); SHIFT(i32x4_shr); SHIFT(u32x4_shr);
	ONE(i32x4_extend_low_i16x8); ONE(i32x4_extend_high_i16x8); ONE(u32x4_extend_low_u16x8); ONE(u32x4_extend_high_u16x8); ONE(u32x4_extadd_pairwise_u16x8); ONE(i32x4_extadd_pairwise_i16x8);
	TWO(u32x4_extmul_low_u16x8); TWO(u32x4_extmul_high_u16x8);
	TWO(i64x2_add); TWO(i64x2_sub); TWO(u64x2_extmul_low_u32x4); TWO(u64x2_extmul_high_u32x4);
	FLOAT(f32x4_add); FLOAT(f32x4_sub); FLOAT(f32x4_mul); FLOAT(f32x4_div); FLOAT(f32x4_min); FLOAT(f32x4_max); FLOAT(f32x4_pmin); FLOAT(f32x4_pmax);
	TEST(f32x4_abs, wasm_f32x4_abs(p)); TEST(f32x4_sqrt, wasm_f32x4_sqrt(wasm_f32x4_abs(p))); ONE(f32x4_convert_i32x4); TEST(i32x4_trunc_sat_f32x4, wasm_i32x4_trunc_sat_f32x4(p));
	TEST(u32x4_trunc_sat_f32x4, wasm_u32x4_trunc_sat_f32x4(p));
	DOUBLE(f64x2_add); DOUBLE(f64x2_sub); DOUBLE(f64x2_mul); DOUBLE(f64x2_div); DOUBLE(f64x2_pmin); DOUBLE(f64x2_pmax);
	ONE(f64x2_convert_low_i32x4); TEST(f64x2_floor, same_nan2(wasm_f64x2_floor(x))); TEST(f64x2_ceil, same_nan2(wasm_f64x2_ceil(x))); TEST(f64x2_abs, wasm_f64x2_abs(x));
	TEST(i8x16_shuffle, wasm_i8x16_shuffle(a, b, 0, 31, 2, 17, 4, 5, 6, 30, 8, 9, 16, 11, 12, 13, 1, 15));
	TEST(i16x8_shuffle, wasm_i16x8_shuffle(a, b, 0, 15, 2, 9, 4, 4, 14, 7));
	TEST(i32x4_shuffle, wasm_i32x4_shuffle(a, b, 7, 0, 5, 2));
	TEST(i64x2_shuffle, wasm_i64x2_shuffle(a, b, 1, 2)); TEST(i64x2_shuffle, wasm_i64x2_shuffle(a, b, 3, 0));
	TEST(make, wasm_i32x4_make(wasm_i32x4_extract_lane(a, 1), (int32_t) wasm_u32x4_extract_lane(b, 3), wasm_i16x8_extract_lane(a, 5), wasm_u8x16_extract_lane(b, 9)));
	TEST(const, wasm_v128_xor(wasm_i32x4_const(1, -2, 3, INT32_MIN), a));
	TEST(i16x8_const, wasm_v128_xor(wasm_i16x8_const(1, -2, 3, INT16_MIN, INT16_MAX, -6, 7, 8), a));
	TEST(u8x16_splat, wasm_u8x16_splat((uint8_t) n));
	TEST(i8x16_const, wasm_v128_xor(wasm_i8x16_const(1, -2, 3, INT8_MIN, 5, 6, -7, 8, 9, 10, 11, 12, 13, -14, 15, 127), a));
	TEST(i64x2_const, wasm_v128_xor(wasm_i64x2_const(1, -2), wasm_i64x2_splat(wasm_i64x2_extract_lane(a, 1))));
	TEST(u64x2_make, wasm_u64x2_make(n, (uint64_t) n << 33)); TEST(i64x2_splat, wasm_i64x2_splat(-(int64_t) n)); TEST(i64x2_extract_lane, wasm_i64x2_splat(wasm_i64x2_extract_lane(b, 0)));
	TEST(splat, wasm_v128_xor(wasm_i32x4_splat((int32_t) n), wasm_v128_xor(wasm_i16x8_splat((int16_t) n), wasm_i8x16_splat((int8_t) (n >> 9)))));
	TEST(f32x4_make, same_nan(wasm_f32x4_make(wasm_f32x4_extract_lane(p, 0), 2, wasm_f32x4_extract_lane(q, 3), -1)));
	TEST(f64x2_make, same_nan2(wasm_f64x2_make(wasm_f64x2_extract_lane(x, 1), wasm_f64x2_extract_lane(y, 0))));
	TEST(f64x2_splat, wasm_f64x2_splat(n)); TEST(f32x4_splat, wasm_f32x4_splat((float) n));
	TEST(f32x4_replace_lane, same_nan(wasm_f32x4_replace_lane(p, 2, (float) n))); TEST(i16x8_replace_lane, wasm_i16x8_replace_lane(a, 6, (int16_t) n));
#define MEMORY(name, ...) TEST(name, ({ \
		wasm_v128_store(m, a); wasm_v128_store(m + 16, b); \
		const uint32_t at = n % 16; \
		v128_t r = c; \
		__VA_ARGS__; \
		wasm_v128_xor(r, wasm_v128_xor(wasm_v128_load(m), wasm_v128_load(m + 16))); \
	}))
	MEMORY(load, r = wasm_v128_load(m + at));
	MEMORY(store, wasm_v128_store(m + at, c));
	MEMORY(u16x8_load8x8, r = wasm_u16x8_load8x8(m + at));
	MEMORY(u32x4_load16x4, r = wasm_u32x4_load16x4(m + at));
	MEMORY(load32_zero, r = wasm_v128_load32_zero(m + at));
	MEMORY(load64_zero, r = wasm_v128_load64_zero(m + at));
	MEMORY(load8_splat, r = wasm_v128_load8_splat(m + at));
	MEMORY(load16_splat, r = wasm_v128_load16_splat(m + at));
	MEMORY(load32_splat, r = wasm_v128_load32_splat(m + at));
	MEMORY(load32_lane, r = wasm_v128_load32_lane(m + at, r, 2));
	MEMORY(load64_lane, r = wasm_v128_load64_lane(m + at, r, 1));
	MEMORY(store16_lane, wasm_v128_store16_lane(m + at, c, 5));
	MEMORY(store8_lane, wasm_v128_store8_lane(m + at, c, 9));
	MEMORY(store32_lane, wasm_v128_store32_lane(m + at, c, 3));
	MEMORY(store64_lane, wasm_v128_store64_lane(m + at, c, 1));
	return 0;
}

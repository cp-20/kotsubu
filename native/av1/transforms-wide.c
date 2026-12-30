/* The inverse transforms that need 32 bits, and those of blocks without a loss: section 7.13 of the specification. Few blocks have such
 * large coefficients, so this has one loop for each step of the text, and the module stays small. transforms.c has the others. */
#include <string.h>
#include "kinds.h"
#include "lanes.h"
#include "transforms.h"

/* Four rows or columns, in the order of the text. Sums stay between two limits. */
typedef struct {
	vec t[64], low, high;
} Lanes;

/* 4096 * cos(pi / 128 * angle) */
static int
cosine(int angle)
{
	static const int16_t quarter[65] = {
		4096, 4095, 4091, 4085, 4076, 4065, 4052, 4036, 4017, 3996, 3973, 3948, 3920, 3889, 3857, 3822,
		3784, 3745, 3703, 3659, 3612, 3564, 3513, 3461, 3406, 3349, 3290, 3229, 3166, 3102, 3035, 2967,
		2896, 2824, 2751, 2675, 2598, 2520, 2440, 2359, 2276, 2191, 2106, 2019, 1931, 1842, 1751, 1660,
		1567, 1474, 1380, 1285, 1189, 1092, 995, 897, 799, 700, 601, 501, 401, 301, 201, 101, 0
	};
	angle &= 255;
	if (angle > 128)
		angle = 256 - angle;
	return angle <= 64 ? quarter[angle] : -quarter[128 - angle];
}

static vec
rounded(vec x)
{
	return wasm_i32x4_shr(wasm_i32x4_add(x, SPLAT32(2048)), 12);
}

static vec
scaled(vec x, int factor)
{
	return rounded(wasm_i32x4_mul(x, wasm_i32x4_splat(factor)));
}

static vec
within(const Lanes *l, vec x)
{
	return wasm_i32x4_max(wasm_i32x4_min(x, l->high), l->low);
}

/* B() and H() of the text. To flip them, change the first two numbers in H(), and call flip() in place of B(). */
static __attribute__((noinline)) void
turn(Lanes *l, int a, int b, int angle)
{
	const vec c = wasm_i32x4_splat(cosine(angle)), s = wasm_i32x4_splat(cosine(angle - 64)), x = l->t[a], y = l->t[b];
	l->t[a] = rounded(wasm_i32x4_sub(wasm_i32x4_mul(x, c), wasm_i32x4_mul(y, s)));
	l->t[b] = rounded(wasm_i32x4_add(wasm_i32x4_mul(x, s), wasm_i32x4_mul(y, c)));
}

static __attribute__((noinline)) void
flip(Lanes *l, int a, int b, int angle)
{
	turn(l, a, b, angle);
	const vec x = l->t[a];
	l->t[a] = l->t[b];
	l->t[b] = x;
}

static __attribute__((noinline)) void
cross(Lanes *l, int a, int b)
{
	const vec x = l->t[a], y = l->t[b];
	l->t[a] = within(l, wasm_i32x4_add(x, y));
	l->t[b] = within(l, wasm_i32x4_sub(x, y));
}

static int
reversed_bits(int bits, int x)
{
	int r = 0;
	for (int i = 0; i < bits; i++)
		r |= (x >> i & 1) << (bits - 1 - i);
	return r;
}

/* Groups of numbers, `half` pairs in each: the first with the last one, and so on. Every second group is flipped if `turns` is set. */
static __attribute__((noinline)) void
cross_groups(Lanes *l, int from, int end, int half, int turns)
{
	for (int i = 0; from + 2 * half * i < end; i++)
		for (int j = 0; j < half; j++) {
			const int a = from + 2 * half * i + j, b = from + 2 * half * (i + 1) - 1 - j;
			if (turns && i & 1)
				cross(l, b, a);
			else
				cross(l, a, b);
		}
}

#define EACH(i, count) for (int i = 0; i < (count); i++)

/* 7.13.2.3 for 2^n numbers */
static void
inverse_cosine(Lanes *l, int n)
{
	const int size = 1 << n;
	vec copy[64];
	memcpy(copy, l->t, sizeof(copy));
	EACH(i, size) l->t[i] = copy[reversed_bits(n, i)];
	if (n == 6)
		EACH(i, 16) turn(l, 32 + i, 63 - i, 63 - 4 * reversed_bits(4, i));
	if (n >= 5)
		EACH(i, 8) turn(l, 16 + i, 31 - i, 6 + (reversed_bits(3, 7 - i) << 3));
	cross_groups(l, 32, size, 1, 1);
	if (n >= 4)
		EACH(i, 4) turn(l, 8 + i, 15 - i, 12 + (reversed_bits(2, 3 - i) << 4));
	cross_groups(l, 16, smaller(size, 32), 1, 1);
	if (n == 6)
		EACH(i, 8) flip(l, 62 - i / 2 * 4 - i % 2, 33 + i / 2 * 4 + i % 2, 60 - 16 * reversed_bits(2, i / 2) + 64 * (i % 2));
	if (n >= 3)
		EACH(i, 2) turn(l, 4 + i, 7 - i, 56 - 32 * i);
	cross_groups(l, 8, smaller(size, 16), 1, 1);
	if (n >= 5)
		EACH(i, 4) flip(l, 30 - i / 2 * 4 - i % 2, 17 + i / 2 * 4 + i % 2, 24 + 64 * (i % 2) + 32 * (1 - i / 2));
	cross_groups(l, 32, size, 2, 1);
	flip(l, 0, 1, 32);
	turn(l, 2, 3, 48);
	cross_groups(l, 4, smaller(size, 8), 1, 1);
	if (n >= 4)
		EACH(i, 2) flip(l, 14 - i, 9 + i, 48 + 64 * i);
	cross_groups(l, 16, smaller(size, 32), 2, 1);
	if (n == 6)
		EACH(i, 8) flip(l, 61 - i / 4 * 8 - i % 4, 34 + i / 4 * 8 + i % 4, 56 - i / 4 * 32 + (i % 4 >> 1) * 64);
	cross_groups(l, 0, 4, 2, 0);
	if (n >= 3)
		flip(l, 6, 5, 32);
	cross_groups(l, 8, smaller(size, 16), 2, 1);
	if (n >= 5)
		EACH(i, 4) flip(l, 29 - i, 18 + i, 48 + (i >> 1) * 64);
	cross_groups(l, 32, size, 4, 1);
	cross_groups(l, 0, smaller(size, 8) & ~7, 4, 0);
	if (n >= 4)
		EACH(i, 2) flip(l, 13 - i, 10 + i, 32);
	cross_groups(l, 16, smaller(size, 32), 4, 1);
	if (n == 6)
		EACH(i, 8) flip(l, 59 - i, 36 + i, i < 4 ? 48 : 112);
	cross_groups(l, 0, smaller(size, 16) & ~15, 8, 0);
	if (n >= 5)
		EACH(i, 4) flip(l, 27 - i, 20 + i, 32);
	cross_groups(l, 32, size, 8, 1);
	cross_groups(l, 0, smaller(size, 32) & ~31, 16, 0);
	if (n == 6)
		EACH(i, 8) flip(l, 55 - i, 40 + i, 32);
	cross_groups(l, 0, size & ~63, 32, 0);
}

/* 7.13.2.6 */
static void
inverse_sine4(vec *t)
{
	const vec a = t[0], b = wasm_i32x4_mul(t[1], SPLAT32(3344)), c = t[2], d = t[3];
#define SUM3(p, q, r) wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_mul(a, SPLAT32(p)), wasm_i32x4_mul(c, SPLAT32(q))), wasm_i32x4_mul(d, SPLAT32(r)))
	const vec first = SUM3(1321, 3803, 2482), second = SUM3(2482, -1321, -3803);
	t[0] = rounded(wasm_i32x4_add(first, b));
	t[1] = rounded(wasm_i32x4_add(second, b));
	t[2] = rounded(SUM3(3344, -3344, 3344));
	t[3] = rounded(wasm_i32x4_sub(wasm_i32x4_add(first, second), b));
#undef SUM3
}

/* 7.13.2.7 and 7.13.2.8 for 2^n numbers, 8 or 16 */
static void
inverse_sine(Lanes *l, int n)
{
	const int size = 1 << n;
	vec copy[16];
	memcpy(copy, l->t, sizeof(copy));
	EACH(i, size) l->t[i] = copy[i & 1 ? i - 1 : size - i - 1];
	EACH(i, size / 2) flip(l, 2 * i, 2 * i + 1, n == 3 ? 60 - 16 * i : 62 - 8 * i);
	EACH(i, size / 2) cross(l, i, size / 2 + i);
	if (n == 4) {
		EACH(i, 2) flip(l, 8 + 2 * i, 9 + 2 * i, 56 - 32 * i);
		EACH(i, 2) flip(l, 13 + 2 * i, 12 + 2 * i, 8 + 32 * i);
		EACH(i, 8) cross(l, i + (i & 4), 4 + i + (i & 4));
	}
	for (int j = 4; j < size; j += 8)
		EACH(i, 2) flip(l, j + 3 * i, j + 1 + i, 48 - 32 * i);
	EACH(i, size / 2) cross(l, i + (i & ~1), 2 + i + (i & ~1));
	EACH(i, size / 4) flip(l, 2 + 4 * i, 3 + 4 * i, 32);
	memcpy(copy, l->t, sizeof(copy));
	EACH(i, size) {
		const vec x = copy[reversed_bits(4, i ^ i >> 1) >> (4 - n)];
		l->t[i] = i & 1 ? wasm_i32x4_neg(x) : x;
	}
}

/* 7.13.2.15 */
static void
scale(vec *t, int n)
{
	EACH(i, 1 << n) t[i] = n & 1 ? wasm_i32x4_shl(t[i], n / 2) : scaled(t[i], n == 2 ? 5793 : 11586);
}

static void
transform(Lanes *l, int n, int how)
{
	if (how == NOTHING)
		scale(l->t, n);
	else if (how == COSINE)
		inverse_cosine(l, n);
	else if (n == 2)
		inverse_sine4(l->t);
	else
		inverse_sine(l, n);
}

/* Four differences for one row, from the left to the right */
static void
add_row(uint8_t *pixels, vec change, int bits)
{
	if (bits == 8) {
		const vec old = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(pixels));
		wasm_v128_store32_lane(pixels, wasm_u8x16_narrow_i16x8(wasm_i16x8_add_sat(old, wasm_i16x8_narrow_i32x4(change, change)), old), 0);
	} else {
		const vec sum = wasm_i32x4_add(wasm_u32x4_load16x4(pixels), change);
		wasm_v128_store64_lane(pixels, wasm_u16x8_min(wasm_u16x8_narrow_i32x4(sum, sum), wasm_i16x8_splat((1 << bits) - 1)), 0);
	}
}

/* 7.13.2.10 */
static void
walsh4(int *t, int step, int shift)
{
	int a = t[0] >> shift, c = t[step] >> shift, d = t[2 * step] >> shift, b = t[3 * step] >> shift;
	a += c;
	d -= b;
	const int e = (a - d) >> 1;
	b = e - b;
	c = e - c;
	t[0] = a - b;
	t[step] = b;
	t[2 * step] = c;
	t[3 * step] = d + c;
}

static void
add_exact(uint8_t *pixels, int stride, int32_t *values, int bits)
{
	for (int y = 0; y < 4; y++)
		walsh4(values + y, 4, 2);
	for (int x = 0; x < 4; x++)
		walsh4(values + 4 * x, 1, 0);
	for (int y = 0; y < 4; y++)
		add_row(pixels + y * stride, wasm_i32x4_make(values[y], values[4 + y], values[8 + y], values[12 + y]), bits);
}

/* `values` has one column after the other. */
static void
add_wide(uint8_t *pixels, int stride, const int32_t *values, const Coefficients *c, int tw, int th, int bits)
{
	const int w = 4 << tw, h = 4 << th, stored = smaller(h, 32), shift = shifts[th][tw];
	const int columns = in_columns[c->kind], rows = in_rows[c->kind], bytes = 1 + (bits > 8);
	const int first = 1 << (bits + 7), second = 1 << (limit(bits + 6, 16, 18) - 1);
	int32_t all[64][64] = { 0 };
	Lanes l = { .low = wasm_i32x4_splat(-first), .high = wasm_i32x4_splat(first - 1) };
	for (int y = 0; y < c->rows; y += 4) {
		for (int x = 0; x < w; x++) {
			l.t[x] = x < 32 ? wasm_v128_load(values + x * stored + y) : SPLAT32(0);
			if (tw - th == 1 || th - tw == 1)
				l.t[x] = scaled(l.t[x], 2896);
		}
		transform(&l, tw + 2, rows);
		for (int x = 0; x < w; x++)
			wasm_v128_store(all[rows == FLIPPED ? w - 1 - x : x] + y, wasm_i32x4_shr(wasm_i32x4_add(l.t[x], wasm_i32x4_splat(1 << shift >> 1)), shift));
	}
	l.low = wasm_i32x4_splat(-second);
	l.high = wasm_i32x4_splat(second - 1);
	for (int x = 0; x < w; x += 4) {
		for (int y = 0; y < h; y++)
			l.t[y] = within(&l, wasm_i32x4_make(all[x][y], all[x + 1][y], all[x + 2][y], all[x + 3][y]));
		transform(&l, th + 2, columns);
		for (int y = 0; y < h; y++)
			add_row(pixels + y * stride + x * bytes, wasm_i32x4_shr(wasm_i32x4_add(l.t[columns == FLIPPED ? h - 1 - y : y], SPLAT32(8)), 4), bits);
	}
}

void
add_wide_transform(uint8_t *pixels, int stride, int16_t *values, const uint32_t *items, const Coefficients *c, int tw, int th, int bits, int lossless)
{
	int32_t wide[32 * 32] = { 0 };
	for (int i = 0; i < c->count; i++) {
		const int index = items[i] >> 20;
		wide[index] = (int32_t) (items[i] << 12) >> 12;
		values[index] = 0;
	}
	if (lossless)
		add_exact(pixels, stride, wide, bits);
	else
		add_wide(pixels, stride, wide, c, tw, th, bits);
}

#include "lanczos.h"
#include <stdlib.h>
#include "simd.h"

int
common_divisor(int a, int b)
{
	while (b) {
		const int rest = a % b;
		a = b;
		b = rest;
	}
	return a;
}

/* The kernel 3 sin(pi x) sin(pi x / 3) / (pi x)^2 is an expression of
 * y = sin(pi x / 3) / (pi x / 3), because sin 3a = 3 sin a - 4 sin^3 a. And y
 * is almost a polynomial of x^2. From -3 to 3, the kernel's error is below
 * 2e-13. */
typedef struct {
	vec terms[9], one, factor;
} Constants;

INLINE Constants
lanczos_constants(void)
{
#define TWICE(x) ({ static const double t_[2] __attribute__((aligned(16))) = { x, x }; kept(t_); })
	return (Constants) { { TWICE(0.9999999999999498), TWICE(-0.1827704518711227), TWICE(0.01002151142057532),
		TWICE(-0.00026166230712423204), TWICE(3.985343138251221e-06), TWICE(-3.973052428357013e-08),
		TWICE(2.7918798559604734e-10), TWICE(-1.446607263318429e-12), TWICE(5.1618557526464104e-15) },
		TWICE(1), TWICE(-1.4621636149762012) /* -4 pi^2 / 27 */ };
#undef TWICE
}

INLINE vec
lanczos(vec x, const Constants *k)
{
#define ADD(a, b, factor) wasm_f64x2_add(a, wasm_f64x2_mul(b, factor))
	const vec s = wasm_f64x2_mul(x, x), s2 = wasm_f64x2_mul(s, s), s4 = wasm_f64x2_mul(s2, s2);
	const vec low = ADD(ADD(k->terms[0], k->terms[1], s), ADD(k->terms[2], k->terms[3], s), s2);
	const vec high = ADD(ADD(k->terms[4], k->terms[5], s), ADD(k->terms[6], k->terms[7], s), s2);
	const vec y = ADD(low, ADD(high, k->terms[8], s4), s4), squared = wasm_f64x2_mul(y, y);
	return wasm_f64x2_mul(squared, ADD(k->one, k->factor, wasm_f64x2_mul(s, squared)));
#undef ADD
}

Lanczos
lanczos_axis(int from, int to, int num, int den, double before, int one)
{
	const double step = (double) num / den;
	const int divisor = common_divisor(num, den);
	return (Lanczos) { .from = from, .to = to, .one = one, .step = step, .first = (.5 - before) * step - .5,
		.scale = step > 1 ? step : 1, .period = den / divisor, .shift = num / divisor };
}

static double
center(const Lanczos *a, int i)
{
	return a->first + i * a->step;
}

int
lanczos_start(const Lanczos *a, int i)
{
	const double start = __builtin_ceil(center(a, i) - 3 * a->scale);
	return start > 0 ? start : 0;
}

int
lanczos_end(const Lanczos *a, int i)
{
	const int end = (int) __builtin_floor(center(a, i) + 3 * a->scale) + 1;
	return end < a->from ? end : a->from;
}

enum { VALUES = 128 };              /* of the kernel, which are kept at a time */

/* Write the kernel's values from x on for n samples, which is an even number.
 * They are step apart, and zero from end on. Returns their sum. */
STEP double
kernel_values(double x, double step, double end, int n, double *out)
{
	const Constants constants = lanczos_constants();
	const vec next = wasm_f64x2_splat(2 * step), behind = wasm_f64x2_splat(end);
	vec at = wasm_f64x2_make(x, x + step), sum = wasm_f64x2_splat(0);
	for (int i = 0; i < n; i += 2, at = wasm_f64x2_add(at, next)) {
		const vec values = wasm_v128_and(lanczos(at, &constants), wasm_f64x2_lt(at, behind));
		wasm_v128_store(out + i, values);
		sum = wasm_f64x2_add(sum, values);
	}
	return wasm_f64x2_extract_lane(sum, 0) + wasm_f64x2_extract_lane(sum, 1);
}

/* Write the weights for new sample i, whose entry in the table is out. The
 * work does not depend on the number of its samples: mispredicted branches
 * would take longer than the few additional values. */
STEP void
weigh_samples(const Lanczos *a, int i, Pair *out, int pairs)
{
	const int start = lanczos_start(a, i), end = lanczos_end(a, i), n = end - start;
	const Pair *const before = out - a->period * pairs;
	if (i >= a->period && start > a->shift && end < a->from && before->offset == start - a->shift) {
		/* The whole kernel is inside of the picture, also for that one. */
		for (int k = 0; k < pairs; k++) {
			out[k] = before[k];
			out[k].offset += a->shift;
		}
		return;
	}
	double values[VALUES];
	const double step = 1 / a->scale, x = (start - center(a, i)) * step, behind = x + (n - .5) * step;
	const int all = 2 * pairs + 3 & ~3;
	double total = 0;
	for (int j = 0; j < all; j += VALUES)
		total += kernel_values(x + j * step, step, behind, all - j < VALUES ? all - j : VALUES, values);
	/* The rounded sums are exact, so flat areas keep their color. Adding this
	 * number rounds to an integer, which the lowest bits show. */
	const vec factor = wasm_f64x2_splat(a->one / total), rounding = wasm_f64x2_splat(0x1.8p52);
	const vec zero = wasm_i32x4_const_splat(0), four = wasm_i32x4_splat(4);
	const vec first = wasm_i32x4_splat(start), count = wasm_i32x4_splat(n);
	vec sum = zero, previous = rounding, offsets = wasm_i32x4_make(0, 2, 0, 0);
	for (int j = 0; j < all; j += 4, offsets = wasm_i32x4_add(offsets, four)) {
		if (all > VALUES && j % VALUES == 0)
			kernel_values(x + j * step, step, behind, all - j < VALUES ? all - j : VALUES, values);
		vec changes[2];
		for (int half = 0; half < 2; half++) {
			const vec v = wasm_v128_load(values + j % VALUES + 2 * half);
			const vec sums = wasm_f64x2_add(sum, wasm_f64x2_add(v, low_halves(zero, v)));
			const vec rounded = wasm_f64x2_add(wasm_f64x2_mul(sums, factor), rounding);
			changes[half] = wasm_i64x2_sub(rounded, wasm_i64x2_shuffle(previous, rounded, 1, 2));
			previous = rounded;
			sum = high_halves(sums, sums);
		}
		const vec weights = wasm_i32x4_shuffle(changes[0], changes[1], 0, 2, 4, 6);
		/* Pairs behind the last sample start at the first one. */
		const vec places = wasm_i32x4_add(first, wasm_v128_and(offsets, wasm_i32x4_lt(offsets, count)));
		const vec both = zip_low32(places, wasm_i16x8_narrow_i32x4(weights, weights));
		if (j / 2 + 1 < pairs)
			wasm_v128_store(out + j / 2, both);
		else
			wasm_v128_store64_lane(out + j / 2, both, 0);
	}
}

int
lanczos_table(const Lanczos *a, Pair **out)
{
	/* The largest number of samples for a new one */
	const vec radius = wasm_f64x2_splat(3 * a->scale), from = wasm_f64x2_splat(a->from), one = wasm_f64x2_splat(1);
	vec most = wasm_f64x2_splat(0);
	for (int i = 0; i < a->to; i += 2) {
		const vec at = wasm_f64x2_make(center(a, i), center(a, i + 1 < a->to ? i + 1 : i));
		const vec start = wasm_f64x2_pmax(wasm_f64x2_ceil(wasm_f64x2_sub(at, radius)), wasm_f64x2_splat(0));
		const vec end = wasm_f64x2_pmin(wasm_f64x2_add(wasm_f64x2_floor(wasm_f64x2_add(at, radius)), one), from);
		most = wasm_f64x2_pmax(most, wasm_f64x2_sub(end, start));
	}
	most = wasm_f64x2_pmax(most, high_halves(most, most));
	const int pairs = ((int) wasm_f64x2_extract_lane(most, 0) + 1) / 2;
	if (!(*out = calloc(((a->to + 3) & ~3) * pairs, sizeof(Pair))))
		return 0;
	for (int i = 0; i < a->to; i++)
		weigh_samples(a, i, *out + i * pairs, pairs);
	return pairs;
}

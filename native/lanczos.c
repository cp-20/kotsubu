#include "lanczos.h"
#include <stdlib.h>
#include "simd.h"

int
common_divisor(int a, int b)
{
	while (b)
	LOOP(
		writes(a, b)
		keeps(b >= 0 && ((a == entered(a) && b == entered(b)) || (a <= entered(b) && b < a)))
		lessens(b)
	)
	{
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

/* Lanczos without its third lobes, which are weak: between 2 and 3 there is only 1/60 of the whole on each side.
 * The samples between 1 and 2 get that instead, with u^2 (1 - u) / 5. This is zero at 1 and 2, so nothing changes if there
 * is one source sample for each new one. */
INLINE vec
short_kernel(vec x, const Constants *k)
{
	const vec zero = wasm_f64x2_const_splat(0), one = wasm_f64x2_const_splat(1);
	const vec u = wasm_f64x2_pmax(zero, wasm_f64x2_sub(wasm_f64x2_abs(x), one));
	const vec more = wasm_f64x2_mul(wasm_f64x2_mul(u, u), wasm_f64x2_sub(one, u));
	return wasm_f64x2_add(lanczos(x, k), wasm_f64x2_mul(more, wasm_f64x2_const_splat(0.2)));
}

/* All but the complete source samples in a step */
static Lanczos
axis_without_whole(int from, int to, int num, int den, double before, int one)
PROMISE(
	needs(from >= 1 && from <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES && num >= 1 && den >= 1)
	writes()
	gives(AXIS(returned) && returned.from == from && returned.to == to && returned.period <= den && returned.shift <= num && returned.whole == 0)
)
{
	const double step = (double) num / den;
	const int divisor = common_divisor(num, den);
	return (Lanczos) { .from = from, .to = to, .one = one, .lobes = 3, .step = step, .first = (.5 - before) * step - .5,
		.scale = step > 1 ? step : 1, .period = den / divisor, .shift = num / divisor };
}

/* Proof: z3 */
Lanczos
lanczos_axis(int from, int to, int num, int den, double before, int one)
{
	Lanczos a = axis_without_whole(from, to, num, den, before, one);
	const int whole = num / den, half = from / 2;
	a.whole = whole < half ? whole : half;
	return a;
}

enum { VALUES = 128 };              /* of the kernel, which are kept at a time */

/* A table which gets the weights of new sample i */
#define TABLE_OF(a, i, table, pairs) \
	needs(object(a, sizeof(*(a))) && AXIS(*(a)) && (i) >= 0 && (i) < (a)->to && (pairs) >= 1 && (pairs) <= MOST_PAIRS) \
	needs(PAIR_TABLE(table, (a)->to, pairs))

/* Write the values of the kernel with so many lobes from x on for n samples, which is an even number.
 * They are step apart, and zero in front of start and from end on. Returns their sum. */
STEP double
kernel_values(int lobes, double x, double step, double start, double end, int n, double *out)
PROMISE(
	needs(n >= 0 && n <= VALUES && n % 2 == 0 && object(out, VALUES * sizeof(*out)))
	writes(whole(out))
)
{
	const Constants constants = lanczos_constants();
	const vec next = wasm_f64x2_splat(2 * step), before = wasm_f64x2_splat(start), behind = wasm_f64x2_splat(end);
	vec at = wasm_f64x2_make(x, x + step), sum = wasm_f64x2_splat(0);
	for (int i = 0; i < n; i += 2, at = wasm_f64x2_add(at, next))
	LOOP(
		writes(i, at, sum, whole(out))
		keeps(i >= 0 && i <= n && i % 2 == 0)
		lessens(n - i)
	)
	{
		const vec inside = wasm_v128_and(wasm_f64x2_lt(before, at), wasm_f64x2_lt(at, behind));
		const vec values = wasm_v128_and(lobes == 2 ? short_kernel(at, &constants) : lanczos(at, &constants), inside);
		wasm_v128_store(out + i, values);
		sum = wasm_f64x2_add(sum, values);
	}
	return wasm_f64x2_extract_lane(sum, 0) + wasm_f64x2_extract_lane(sum, 1);
}

/* Copy the weights of new sample `before` for sample i, if the whole kernel is
 * inside of the picture for both. */
static int
repeat_weights(const Lanczos *a, int i, int start, Pair *table, int pairs)
PROMISE(TABLE_OF(a, i, table, pairs) writes(whole(table)))
{
	if (i < a->period || start <= a->shift)
		return 0;
	const Pair *const before = table + line_start(i - a->period, PADDED(a->to), pairs);
	Pair *const out = table + line_start(i, PADDED(a->to), pairs);
	if (before->offset != start - a->shift)
		return 0;
	/* Two pairs at a time */
	const vec shift = wasm_i32x4_make(a->shift, 0, a->shift, 0);
	int k = 0;
	for (; k + 2 <= pairs; k += 2)
	COUNTS(k, pairs, whole(table))
		wasm_v128_store(out + k, wasm_i32x4_add(wasm_v128_load(before + k), shift));
	if (k < pairs)
		wasm_v128_store64_lane(out + k, wasm_i32x4_add(wasm_v128_load64_zero(before + k), shift), 0);
	return 1;
}

/* Correct the values for new sample i of the first and the last block, which lack a part: they count
 * so much less, in the middle of the rest. The n values begin with that for sample `first`.
 * Returns how much this adds to their sum. */
STEP double
correct_ends(const Lanczos *a, int i, int first, int n, double *values)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && first >= 0 && first <= 2 * MOST_SAMPLES)
	needs(n >= 0 && n <= VALUES && object(values, VALUES * sizeof(*values)))
	writes(whole(values))
)
{
	const Constants constants = lanczos_constants();
	double more = 0;
	for (int end = 0; end < 2; end++)
	COUNTS(end, 2, more, whole(values))
	{
		const int j = end ? a->from - 1 : 0, k = j - first;
		if (k < 0 || k >= n)
			continue;
		const double x = (j + (end ? -a->lack : a->lack) / 2 - center(a, i)) / a->scale;
		const vec at = wasm_f64x2_splat(x), kernel = a->lobes == 2 ? short_kernel(at, &constants) : lanczos(at, &constants);
		const double value = x > -a->lobes && x < a->lobes ? (1 - a->lack) * wasm_f64x2_extract_lane(kernel, 0) : 0;
		more += value - values[k];
		values[k] = value;
	}
	return more;
}

/* Write the weights for new sample i into the table. The work does not depend
 * on the number of its samples: mispredicted branches would take longer than
 * the few additional values. */
STEP void
weigh_samples(const Lanczos *a, int i, Pair *table, int pairs)
PROMISE(TABLE_OF(a, i, table, pairs) writes(whole(table)))
{
	const Window window = lanczos_window(a, i, pairs);
	const int start = window.start, end = window.end, n = end - start;
	if (end < a->from && repeat_weights(a, i, start, table, pairs))
		return;
	Pair *const out = table + line_start(i, PADDED(a->to), pairs);
	double values[VALUES];
	const double step = 1 / a->scale, x = (start - center(a, i)) * step, behind = x + (n - .5) * step;
	const double before = a->even ? -a->lobes - 1e-9 : -1e9;
	const int all = 2 * pairs + 3 & ~3;
#define SOME_VALUES(j) ({ \
	const int n_ = all - (j) < VALUES ? all - (j) : VALUES; \
	const double sum_ = kernel_values(a->lobes, x + (j) * step, step, before, behind, n_, values); \
	a->lack > 0 ? sum_ + correct_ends(a, i, start + (j), n_, values) : sum_; })
	double total = 0;
	for (int j = 0; j < all; j += VALUES)
	LOOP(
		writes(j, total, whole(values))
		keeps(j >= 0 && j % VALUES == 0 && j < all + VALUES)
		lessens(all + VALUES - j)
	)
		total += SOME_VALUES(j);
	/* The rounded sums are exact, so flat areas keep their color. Adding this
	 * number rounds to an integer, which the lowest bits show. */
	const vec factor = wasm_f64x2_splat(a->one / total), rounding = wasm_f64x2_splat(0x1.8p52);
	const vec zero = wasm_i32x4_const_splat(0), four = wasm_i32x4_splat(4);
	const vec first = wasm_i32x4_splat(start), count = wasm_i32x4_splat(n);
	vec sum = zero, previous = rounding, offsets = wasm_i32x4_make(0, 2, 0, 0);
	for (int j = 0; j < all; j += 4, offsets = wasm_i32x4_add(offsets, four))
	LOOP(
		writes(j, offsets, sum, previous, whole(values), whole(table))
		keeps(j >= 0 && j % 4 == 0 && j <= all)
		lessens(all - j)
	)
	{
		if (all > VALUES && j % VALUES == 0)
			(void) SOME_VALUES(j);
		vec changes[2];
		for (int half = 0; half < 2; half++)
		COUNTS(half, 2, sum, previous, whole(changes))
		{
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
	const vec radius = wasm_f64x2_splat(a->lobes * a->scale), from = wasm_f64x2_splat(a->from), one = wasm_f64x2_splat(1);
	const vec inside = wasm_f64x2_splat(a->lack / 2), last = wasm_f64x2_splat(a->from - 1 - a->lack / 2);
	vec most = wasm_f64x2_splat(0);
	for (int i = 0; i < a->to; i += 2)
	COUNTS(i, a->to + 1, most)
	{
		const vec at = wasm_f64x2_make(center(a, i), center(a, i + 1 < a->to ? i + 1 : i));
		/* Like in lanczos_window() */
		const vec low = wasm_f64x2_sub(at, radius), high = wasm_f64x2_add(at, radius);
		vec start = wasm_v128_andnot(wasm_f64x2_ceil(low), wasm_f64x2_lt(low, inside));
		if (a->even)
			start = wasm_f64x2_mul(wasm_f64x2_floor(wasm_f64x2_mul(start, wasm_f64x2_splat(.5))), wasm_f64x2_splat(2));
		const vec end = wasm_v128_bitselect(from, wasm_f64x2_add(wasm_f64x2_floor(high), one), wasm_f64x2_lt(last, high));
		most = wasm_f64x2_pmax(most, wasm_f64x2_sub(end, start));
	}
	most = wasm_f64x2_pmax(most, high_halves(most, most));
	const Window all = limited_window(0, wasm_f64x2_extract_lane(most, 0), a->from, a->from);
	/* There are never more than the limit: see Weights in proofs/Claims.lean. Memory relies on this line. */
	const int found = (all.end + 1) / 2, limit = PLAN_LANCZOS_EACH(a->whole), pairs = found < limit ? found : limit;
	grows(PADDED(a->to), pairs, a->to + 3, limit);
	Pair *const table = calloc(planned_each(product(PADDED(a->to), pairs), sizeof(Pair), PLAN_LANCZOS_PAIRS(a->to, a->whole)));
	*out = table;
	if (!table)
		return 0;
	for (int i = 0; i < a->to; i++)
	COUNTS(i, a->to, whole(table))
		weigh_samples(a, i, table, pairs);
	return pairs;
}

void
place_pairs(Pair *table, int all, int from, int size)
{
	const uint32_t last = (from - 1) * size;
	for (int i = 0; i < all; i++)
	LOOP(
		writes(i, whole(table))
		keeps(i >= 0 && i <= all && PLACED(table, i, from, size))
		lessens(all - i)
	)
	{
		/* None is behind the last sample. This is what makes sure of it. */
		const uint32_t offset = (uint32_t) table[i].offset * size;
		table[i].offset = offset < last ? offset : last;
	}
}

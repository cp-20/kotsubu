/* Functions with faults that prove.mjs has to notice, see faults.mjs. Each does
 * the right thing for fault 0. The others are mistakes that are easy to make,
 * and hard to find with samples. */
#include "../simd.h"

#define PROVE __attribute__((used, visibility("default")))

/* Two four-byte writes can overlap on the private stack. The last
 * one wins. Leave the other bytes as they were. */
PROVE void
packed_entries(const uint8_t *in, uint8_t *out, int fault)
{
	uint8_t local[8];
	__builtin_memcpy(local, in, 8);
	const int a = in[0] & 3, b = 1 + (in[1] & 3);
	__builtin_memcpy((fault == 3 ? out : local) + a, in + 8, 4);
	__builtin_memcpy(local + b, in + (fault == 1 ? 8 : 12), 4);
	if (fault == 2)
		local[7] = 0;
	if (fault != 3)
		__builtin_memcpy(out, local, 8);
}

/* A sum of all pixels so far, as for the filter Sub of PNG */
PROVE void
running_sum(const uint8_t *in, uint8_t *out, int n, int fault)
{
	vec last = wasm_i32x4_splat(0);
	for (int i = 0; i < n; i += 4) {
		vec x = wasm_v128_load(in + 4 * i);
		x = wasm_i8x16_add(x, wasm_i32x4_shuffle(wasm_i32x4_splat(0), x, 0, 4, 5, 6));
		x = wasm_i8x16_add(x, wasm_i64x2_shuffle(wasm_i32x4_splat(0), x, 0, 2));
		/* 1: only the first pixel of a vector gets the sum before it. */
		x = wasm_i8x16_add(x, fault == 1 ? wasm_i32x4_shuffle(last, wasm_i32x4_splat(0), 0, 4, 4, 4) : last);
		last = wasm_i32x4_shuffle(x, x, 3, 3, 3, 3);
		if (i + 4 <= n)
			wasm_v128_store(out + 4 * i, x);
		else
			__builtin_memcpy(out + 4 * i, &x, 4 * (n - i));
	}
	if (fault == 2)
		out[4 * n] = 0;
	if (fault == 3)
		(void) *(const volatile uint8_t *) (in + 4 * n + 16);
	if (fault == 4)
		*(volatile uint8_t *) (out + 4 * n) = out[4 * n];
}

/* The PNG average. Copy the row above after the first pixel if all
 * differences are zero and its next 16 pixels equal the first one. */
PROVE void
flat_average(const uint8_t *raw, const uint8_t *above, uint8_t *out, int fault)
{
	for (int i = 0; i < 4; i++)
		out[i] = raw[i] + above[i] / 2;
	const vec first = wasm_v128_load32_splat(out);
	vec changes = wasm_i32x4_splat(0);
	for (int i = 4; i < 68; i += 16) {
		/* 1: forget the last four pixels. 2: only check the differences. */
		if (fault != 1 || i != 52)
			changes = wasm_v128_or(changes, wasm_v128_load(raw + i));
		if (fault != 2)
			changes = wasm_v128_or(changes, wasm_v128_xor(first, wasm_v128_load(above + i)));
	}
	if (!wasm_v128_any_true(changes))
		__builtin_memcpy(out + 4, above + 4, 64);
	else
		for (int i = 4; i < 68; i++)
			out[i] = raw[i] + (out[i - 4] + above[i]) / 2;
}

/* Two short kernels, each with two pairs of adjacent pixels. Together
 * they cover six pixels. Where all six agree, reuse both sums. */
PROVE void
short_columns(const int16_t *rows, const int16_t *weights, int32_t *out, int fault)
{
	vec changes = wasm_i32x4_splat(0);
	/* 1: compare only the samples of the first column. */
	for (int i = 0; i < (fault == 1 ? 16 : 24); i += 8)
		changes = wasm_v128_or(changes, wasm_v128_xor(wasm_v128_load(rows + i), wasm_v128_load(rows + 24 + i)));
	for (int y = 0; y < 2; y++) {
		if (y && !wasm_v128_any_true(changes)) {
			__builtin_memcpy(out + 8, out, 32);
			continue;
		}
		for (int x = 0; x < 2; x++) {
			const int16_t *p = rows + 24 * y + 8 * x, *w = weights + 4 * x;
			/* 2: reuse the first pair of weights. 3: start the second kernel at the first sample. */
			if (fault == 3)
				p -= 8 * x;
			const vec a = wasm_i32x4_dot_i16x8(wasm_v128_load(p), wasm_v128_load32_splat(w));
			const vec b = wasm_i32x4_dot_i16x8(wasm_v128_load(p + 8), wasm_v128_load32_splat(w + (fault == 2 ? 0 : 2)));
			wasm_v128_store(out + 8 * y + 4 * x, wasm_i32x4_add(a, b));
		}
	}
}

/* x * k / 255, to the nearest number */
PROVE void
scaled(const uint8_t *in, const uint8_t *factors, uint8_t *out, int fault)
{
	const vec p = wasm_u16x8_extmul_low_u8x16(wasm_v128_load(in), wasm_v128_load(factors));
	vec x = wasm_i16x8_add(p, SPLAT16(128));
	x = wasm_u16x8_shr(wasm_i16x8_add(x, wasm_u16x8_shr(x, 8)), 8);
	/* 1: almost the same, but 15,808 of all 65,536 pairs are wrong by one. */
	if (fault == 1)
		x = wasm_u16x8_shr(wasm_i16x8_add(p, wasm_i16x8_splat(128)), 8);
	/* 2: only two of all pairs are wrong. */
	if (fault == 2)
		x = wasm_i16x8_sub(x, wasm_i16x8_eq(p, wasm_i16x8_splat((int16_t) (251 * 241))));
	/* 3: numbers from 128 on have a sign here. */
	x = fault == 3 ? wasm_i8x16_narrow_i16x8(x, x) : wasm_u8x16_narrow_i16x8(x, x);
	wasm_v128_store64_lane(out, x, 0);
}

/* The averages of four numbers each */
PROVE void
averages(const uint8_t *in, uint8_t *out, int fault)
{
	const vec x = wasm_v128_load(in), ones = wasm_i16x8_splat(1);
	const vec pairs = wasm_u16x8_extadd_pairwise_u8x16(x);
	vec sums = wasm_i32x4_dot_i16x8(pairs, ones);
	sums = wasm_u32x4_shr(wasm_i32x4_add(sums, wasm_i32x4_splat(2)), 2);
	/* 1: rounding twice is not the same as rounding once. */
	if (fault == 1) {
		const vec half = wasm_u16x8_shr(wasm_i16x8_add(pairs, ones), 1);
		sums = wasm_u32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(half, ones), wasm_i32x4_splat(1)), 1);
	}
	/* 2: the sum of four numbers doesn't fit into eight bits. */
	if (fault == 2) {
		const vec a = wasm_i8x16_add(x, wasm_i8x16_shuffle(x, x, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14));
		sums = wasm_u32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(wasm_v128_and(a, wasm_i16x8_splat(255)), ones), wasm_i32x4_splat(2)), 2);
	}
	sums = wasm_i16x8_narrow_i32x4(sums, sums);
	wasm_v128_store32_lane(out, wasm_u8x16_narrow_i16x8(sums, sums), 0);
}

/* A number with a sign, with more bits. The others are statements that former
 * versions of symbolic.mjs would have accepted. */
PROVE void
extension(const int32_t *in, int32_t *out, int fault)
{
	if (fault == 1)
		*out = (int8_t) *in;
	else if (fault == 2)
		*out = (int8_t) ((in[0] & 127) + (in[1] & 127));
	else if (fault == 3)
		*out = (int8_t) ((int8_t) in[0] * (int8_t) in[1] * (int8_t) in[2]);
	else
		*out = (in[0] & 127) + (in[1] & 127);
}

/* Each pair of numbers, up to 1024, times the cosine and the sine of an angle:
 * their sum above 128, limited to eight bits */
PROVE void
turned(const int16_t *in, uint8_t *out, int fault)
{
	/* 1: one factor is wrong in the last digits. */
	const vec factors = fault == 1 ? PAIR16(7568, 3131) : PAIR16(7568, 3135);
	/* 2: this rounds down. */
	const vec half = fault == 2 ? SPLAT32(0) : SPLAT32(1 << 12);
	const vec sums = wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(wasm_v128_load(in), factors), half), 13);
	vec x = wasm_i16x8_narrow_i32x4(sums, sums);
	/* 3: only ten bits of the sum remain. */
	if (fault == 3)
		x = wasm_i16x8_shr(wasm_i16x8_shl(x, 6), 6);
	x = wasm_i16x8_add(x, SPLAT16(128));
	wasm_v128_store32_lane(out, wasm_u8x16_narrow_i16x8(x, x), 0);
}

/* One pixel from four, whose colors count as much as their alpha. Where that
 * becomes zero, everything is zero. */
PROVE void
blended(const uint8_t *in, uint8_t *out, int fault)
{
	int sums[4] = { 0 };
	for (int i = 0; i < 4; i++, in += 4) {
		for (int c = 0; c < 3; c++)
			sums[c] += in[c] * in[3];
		sums[3] += 255 * in[3];
	}
	const vec f = wasm_f32x4_convert_i32x4(wasm_v128_load(sums));
	/* 1: alpha is a bit too large. */
	const vec part = fault == 1 ? SPLATF(1 / 1010.f) : SPLATF(1 / 1020.f);
	/* 2: all colors are a bit too dark. */
	const vec full = fault == 2 ? SPLATF(254.9f) : SPLATF(255);
	const vec inverse = wasm_f32x4_div(full, wasm_i32x4_shuffle(f, f, 3, 3, 3, 3));
	vec x = wasm_f32x4_mul(f, wasm_i32x4_shuffle(inverse, part, 0, 1, 2, 7));
	x = wasm_f32x4_pmin(SPLATF(255), wasm_f32x4_pmax(wasm_i32x4_const(0, 0, 0, 0), x));
	x = wasm_v128_and(wasm_f32x4_add(x, SPLATF(3 << 22)), SPLAT32(0xffff));
	x = wasm_i16x8_narrow_i32x4(x, x);
	x = wasm_u8x16_narrow_i16x8(x, x);
	/* 3: pixels without alpha keep a color. */
	if (fault != 3)
		x = wasm_v128_andnot(x, wasm_i32x4_eq(wasm_u32x4_shr(x, 24), wasm_i32x4_const(0, 0, 0, 0)));
	wasm_v128_store32_lane(out, x, 0);
}

/* The sum of two numbers, with 16 bits */
PROVE void
one_sum(const int16_t *in, int16_t *out)
{
	const vec x = wasm_v128_load32_zero(in);
	wasm_v128_store16_lane(out, wasm_i16x8_add(x, wasm_i16x8_shuffle(x, x, 1, 0, 3, 2, 5, 4, 7, 6)), 0);
}

/* The sum of two numbers and 10000, with 16 bits. Both steps limit their result,
 * and the second one moves the limits of the first one. */
PROVE void
limited_twice(const int16_t *a, const int16_t *b, int16_t *out)
{
	const vec sums = wasm_i16x8_add_sat(wasm_v128_load64_zero(a), wasm_v128_load64_zero(b));
	wasm_v128_store64_lane(out, wasm_i16x8_add_sat(sums, SPLAT16(10000)), 0);
}

PROVE void
limited_bytes(const uint8_t *in, uint8_t *out, int wrong)
{
	const vec v = wasm_u8x16_max(wasm_v128_load(in), wasm_i8x16_const_splat(16)), most = wasm_u8x16_const_splat(235);
	wasm_v128_store(out, wrong ? wasm_i8x16_min(v, most) : wasm_u8x16_min(v, most));
}

/* Which bytes are below 50? Those of hidden pixels are 0, because their numbers
 * are below zero, and all others are 100. 1: it forgets the hidden pixels. */
PROVE void
hidden_zeros(const uint8_t *in, uint8_t *out, int fault)
{
	vec hidden = SPLAT16(-5), others = SPLAT16(100);
	/* The compiler can't look behind this, so it calculates nothing itself. */
	__asm__("" : "+r"(hidden), "+r"(others));
	const vec numbers = wasm_v128_bitselect(hidden, others, wasm_i16x8_eq(wasm_u16x8_load8x8(in), SPLAT16(0)));
	const vec below = wasm_u8x16_lt(wasm_u8x16_narrow_i16x8(numbers, numbers), wasm_u8x16_const_splat(50));
	wasm_v128_store64_lane(out, fault ? SPLAT16(0) : below, 0);
}

/* Instructions whose results the specification leaves open for some operands.
 * Without a fault, there are no such operands. */
PROVE void
relaxed(const vec *in, vec *out, int kind, int fault)
{
	const vec a = in[0], b = in[1], c = in[2];
	const vec places = fault ? wasm_v128_and(b, wasm_i8x16_splat(31)) : wasm_v128_and(b, wasm_i8x16_splat(-113));
	const vec odd = fault ? b : wasm_v128_or(b, SPLAT16(1));
	const vec mask = fault ? c : wasm_i16x8_gt(b, c);
	const vec small = fault ? wasm_u8x16_min(b, wasm_i8x16_splat((char) 128)) : wasm_v128_and(b, wasm_i8x16_splat(127));
	*out = kind == 0 ? wasm_i8x16_relaxed_swizzle(a, places) : kind == 1 ? wasm_i16x8_relaxed_q15mulr(a, odd) :
		kind == 2 ? wasm_i16x8_relaxed_laneselect(a, b, mask) : wasm_i16x8_relaxed_dot_i8x16_i7x16(a, small);
}

/* The same for a float that has to fit into 32 bits */
PROVE void
relaxed_cast(const vec *in, vec *out)
{
	*out = wasm_i32x4_relaxed_trunc_f32x4(*in);
}

/* Two times the same operands. The difference of the results is not always zero. */
PROVE void
relaxed_twice(const vec *in, vec *out)
{
	const vec first = wasm_i8x16_relaxed_swizzle(in[0], in[1]);
	vec places = in[1];
	__asm__("" : "+r"(places));
	*out = wasm_v128_xor(first, wasm_i8x16_relaxed_swizzle(in[0], places));
}

/* The larger one of two numbers */
PROVE int
larger(const int *in, int fault)
{
	/* 1: the difference wraps around. */
	if (fault == 1 ? (int) ((unsigned) in[0] - in[1]) > 0 : in[0] > in[1])
		__asm__ volatile("");
	else
		return fault == 2 && in[0] == 123456789 ? in[0] - 1 : in[1];
	return in[0];
}

/* Which pixels have the hidden sample. 1: it looks at the first three again and again. */
PROVE void
hidden_pixels(const uint8_t *in, uint8_t *out, int key, int n, int fault)
{
	for (int x = 0; x < n; x++)
		out[x] = in[fault ? x % 3 : x] == key;
}

/* A product with another one in it, and then the same calculation for two pairs */
PROVE void
chained(const uint8_t *in, unsigned *out)
{
	const unsigned first = (in[0] * in[1] >> 8) + 1;
	out[0] = (first < 128 ? first << 1 : first) * in[2];
	for (int i = 1; i < 3; i++)
		out[i] = in[2 * i + 1] * (in[2 * i + 2] + 1);
}

/* The first number says what happens to the others. 1: one of the ways is wrong. */
PROVE int
many_ways(const uint8_t *in, int fault)
{
	switch (in[0]) {
	case 0: return in[1];
	case 1: return in[2] * 3;
	case 2: return in[1] ^ in[2];
	case 3: return fault ? in[1] : in[1] + in[2];
	case 4: return in[3];
	default: return in[3] - in[1];
	}
}

/* The sum of two numbers times their weights, which leaves out the second one if that is zero. 1: also if it is one */
PROVE void
without_zero(const uint8_t *in, int *out, int fault)
{
	out[0] = in[0] * in[1];
	if (in[2] <= fault)
		return;
	__asm__ volatile("");
	out[0] += in[2] * in[3];
}

static int calls;

/* This depends on what other functions have left behind. */
PROVE int
state(const int *in, int fault)
{
	return in[0] + (fault ? calls : 0);
}

PROVE void
count(int fault)
{
	calls += fault;
}

/* No proof executes this with such a size. */
PROVE int
rare_size(const int *in, int n)
{
	if (n == 1000)
		__asm__ volatile("");
	else
		return in[0];
	return 0;
}

/* Another function here has this name. */
#define larger larger_number
#include "../shrink.c"
#undef larger

/* Do 8 × 2 pixels look the same? The wrong version has limits only for the brightness and color of all of them together. */
PROVE int
swapped_colors(const uint32_t *now, const uint32_t *old, int step, int fault)
{
	Slack s = slack_of(step, 4);
	if (fault)
		s.each = 255;
	vec a[4], b[4];
	for (int i = 0; i < 4; i++) {
		a[i] = seen_color(wasm_v128_load(now + 4 * i));
		b[i] = seen_color(wasm_v128_load(old + 4 * i));
	}
	const Limits l = limits_of(&s);
	const vec bits = wasm_v128_or(wasm_v128_or(wasm_v128_xor(a[0], b[0]), wasm_v128_xor(a[1], b[1])), wasm_v128_or(wasm_v128_xor(a[2], b[2]), wasm_v128_xor(a[3], b[3])));
	return !is_seen(&l, a, b, bits, means_of(a), means_of(b));
}

/* ---- The four modes of the colors at once ---- */

/* What cost_of() adds up: lane k has the four waves with h = k. */
INLINE vec
lane_costs(vec c0, vec c1, vec limit0, vec limit1, vec price0, vec price1, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c0), y = wasm_i16x8_abs(c1);
	const vec a = wasm_i16x8_gt(x, limit0), b = wasm_i16x8_gt(y, limit1);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	const vec strong = wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b));
	const vec squares = wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2));
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, price0), wasm_i32x4_dot_i16x8(b, price1));
	return wasm_i32x4_add(squares, wasm_i32x4_add(wasm_i32x4_mul(prices, wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(strong, SPLAT16(1)), wasm_i32x4_splat(q->slope))));
}

/* Sums of neighbours in a, then in b */
INLINE vec
sums_of_two(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The coefficients of the colors for all four modes, of 8 blocks */
typedef struct {
	vec plain[8][2];             /* of the pixels themselves */
	vec vertical[8][2];          /* of what the vertical prediction misses */
	/* A prediction that depends on the row alone changes only the waves with h = 0. Those with v = 1 to 3 are the
	 * same for the horizontal mode and for TM: pairs of 0 and v = 1, and of v = 2 and 3 */
	int32_t beside[2][8] __attribute__((aligned(16)));
	int16_t mean[4][8] __attribute__((aligned(16)));     /* the first coefficient for each mode */
} ColorWaves;

/* Whether the TM prediction of any color would be cut off */
INLINE int
cut_off(const Large *p)
{
	vec all = wasm_i32x4_splat(0);
	for (int y = 0; y < 2; y++) {
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 4; i++)
			all = wasm_v128_or(all, wasm_i16x8_add(p->column[i], lift));
	}
	return wasm_v128_any_true(wasm_v128_and(all, wasm_i16x8_splat(-256)));
}

/* Transform the colors for all modes, and find about how much each one costs. */
STEP void
transform_colors(const Macroblock *m, ColorWaves *c, unsigned cost[4])
{
	const Matrix *const q = &m->chroma;
	const vec p0 = wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12), p1 = wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16);
	const vec without_mean = wasm_i16x8_const(0, -1, -1, -1, -1, -1, -1, -1), high = wasm_i32x4_const_splat(-65536), ones = SPLAT16(1);
	vec plain = wasm_i32x4_splat(0), vertical = plain, beside = plain, sums[2], less[4][2];
	for (int plane = 0; plane < 2; plane++) {
		const vec *const s = m->source.wide_chroma + 8 * plane;
		const Large *const e = &m->work.edges[1 + plane];
		for (int i = 0; i < 4; i++) {
			vec *const a = c->plain[4 * plane + i], *const b = c->vertical[4 * plane + i];
			const vec *const column = e->column + 2 * (i & 1);
			forward(s[2 * i], s[2 * i + 1], a);
			forward(wasm_i16x8_sub(s[2 * i], column[0]), wasm_i16x8_sub(s[2 * i + 1], column[1]), b);
			plain = wasm_i32x4_add(plain, lane_costs(wasm_v128_and(a[0], without_mean), a[1], q->limit[1], q->limit[1], p0, p1, q));
			vertical = wasm_i32x4_add(vertical, lane_costs(wasm_v128_and(b[0], without_mean), b[1], q->limit[1], q->limit[1], p0, p1, q));
		}
		/* The sums of rows of pixels, of two blocks in each vector */
		vec t[2], one[2], two[2], three[2];
		for (int y = 0; y < 2; y++) {
			const vec left = wasm_i16x8_add(s[4 * y], s[4 * y + 1]), right = wasm_i16x8_add(s[4 * y + 2], s[4 * y + 3]);
			t[y] = wasm_i16x8_add(low_halves(left, right), high_halves(left, right));
			const vec r = wasm_i16x8_shl(wasm_i16x8_sub(t[y], wasm_i16x8_shl(e->row[y], 2)), 3);
			one[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(21407, 8867, -8867, -21407, 21407, 8867, -8867, -21407));
			two[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(16384, -16384, -16384, 16384, 16384, -16384, -16384, 16384));
			three[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(8867, -21407, 21407, -8867, 8867, -21407, 21407, -8867));
		}
		const vec k0 = wasm_v128_and(sums_of_two(one[0], one[1]), high);
		const vec k1 = wasm_v128_or(wasm_u32x4_shr(sums_of_two(two[0], two[1]), 16), wasm_v128_and(sums_of_two(three[0], three[1]), high));
		wasm_v128_store(c->beside[0] + 4 * plane, k0);
		wasm_v128_store(c->beside[1] + 4 * plane, k1);
		beside = wasm_i32x4_add(beside, lane_costs(k0, k1, q->limit[1], q->limit[1], wasm_i16x8_const(-5, -6, -5, -6, -5, -6, -5, -6),
			wasm_i16x8_const(-8, -10, -8, -10, -8, -10, -8, -10), q));
		/* The first coefficient of a block is twice the sum of its 16 pixels: what a prediction takes from it. */
		sums[plane] = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(t[0], ones), wasm_i32x4_dot_i16x8(t[1], ones)), 1);
		const vec rows = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(e->row[0], ones), wasm_i32x4_dot_i16x8(e->row[1], ones)), 3);
		const vec pairs_of = sums_of_two(wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[0], e->column[1]), ones),
			wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[2], e->column[3]), ones));
		const vec columns = wasm_i32x4_shl(sums_of_two(pairs_of, pairs_of), 1);
		less[MODE_DC][plane] = wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->dc), 5);
		less[MODE_H][plane] = rows;
		less[MODE_V][plane] = columns;
		less[MODE_TM][plane] = wasm_i32x4_sub(wasm_i32x4_add(rows, columns), wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->corner), 5));
	}
	unsigned first[4];
	for (int mode = 0; mode < 4; mode++) {
		const vec means = wasm_i16x8_narrow_i32x4(wasm_i32x4_sub(sums[0], less[mode][0]), wasm_i32x4_sub(sums[1], less[mode][1]));
		wasm_v128_store(c->mean[mode], means);
		first[mode] = wasm_i32x4_extract_lane(sum_lanes(lane_costs(means, wasm_i32x4_splat(0), wasm_i16x8_splat(wasm_i16x8_extract_lane(q->limit[0], 0)), q->limit[1],
			SPLAT16(-5), SPLAT16(0), q)), 0);
	}
	const unsigned *const bits = m->settings->color_bits;
	const unsigned p = wasm_i32x4_extract_lane(plain, 0), k = wasm_i32x4_extract_lane(sum_lanes(beside), 0);
	const vec rest = wasm_i32x4_const(0, -1, -1, -1);
	const unsigned p3 = wasm_i32x4_extract_lane(sum_lanes(wasm_v128_and(plain, rest)), 0), v3 = wasm_i32x4_extract_lane(sum_lanes(wasm_v128_and(vertical, rest)), 0);
	cost[MODE_DC] = bits[MODE_DC] + first[MODE_DC] + p + p3;
	cost[MODE_H] = bits[MODE_H] + first[MODE_H] + k + p3;
	cost[MODE_V] = bits[MODE_V] + first[MODE_V] + p + v3;
	cost[MODE_TM] = bits[MODE_TM] + first[MODE_TM] + k + v3;
}

/* The coefficients of a block with this mode */
INLINE void
color_waves(const ColorWaves *c, int mode, int i, vec out[2])
{
	const vec *const from = mode == MODE_DC || mode == MODE_H ? c->plain[i] : c->vertical[i];
	vec a = from[0], b = from[1];
	if (mode == MODE_H || mode == MODE_TM) {
		a = wasm_i32x4_replace_lane(a, 0, c->beside[0][i]);
		b = wasm_i32x4_replace_lane(b, 0, c->beside[1][i]);
	}
	out[0] = wasm_i16x8_replace_lane(a, 0, c->mean[mode][i]);
	out[1] = b;
}


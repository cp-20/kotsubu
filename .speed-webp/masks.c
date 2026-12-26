/* ---- The modes of the colors in pairs ---- */

/* What cost_of() adds up: lane k has the four waves with h = k. */
INLINE vec
lane_costs(vec c0, vec c1, vec limit, vec price0, vec price1, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c0), y = wasm_i16x8_abs(c1);
	const vec a = wasm_i16x8_gt(x, limit), b = wasm_i16x8_gt(y, limit);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	const vec strong = wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b));
	const vec squares = wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2));
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, price0), wasm_i32x4_dot_i16x8(b, price1));
	return wasm_i32x4_add(squares, wasm_i32x4_add(wasm_i32x4_mul(prices, wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(strong, SPLAT16(1)), wasm_i32x4_splat(q->slope))));
}

/* The same for the first coefficients of 8 blocks */
INLINE unsigned
mean_costs(vec c, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c), a = wasm_i16x8_gt(x, wasm_i16x8_shuffle(q->limit[0], q->limit[0], 0, 0, 0, 0, 0, 0, 0, 0));
	const vec weak = wasm_v128_andnot(x, a);
	const vec bits = wasm_i32x4_add(wasm_i32x4_mul(wasm_i32x4_dot_i16x8(a, SPLAT16(-5)), wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(wasm_v128_and(x, a), SPLAT16(1)), wasm_i32x4_splat(q->slope)));
	return wasm_i32x4_extract_lane(sum_lanes(wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), bits)), 0);
}

/* Sums of neighbours in a, then in b */
INLINE vec
sums_of_two(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* What the modes of the colors share, for 8 blocks. A prediction that depends on the row alone changes only the waves
 * with h = 0. So the horizontal mode has the other waves of the pixels themselves, and TM those of the vertical mode.
 * Both have the same waves with h = 0 and v = 1 to 3: here as pairs of 0 and v = 1, and of v = 2 and 3. */
typedef struct {
	int32_t beside[2][8] __attribute__((aligned(16)));
	int16_t mean[4][8] __attribute__((aligned(16)));     /* the first coefficient for each mode */
	unsigned beside_cost;
	vec seen;                    /* a mask for the columns and rows of blocks, 32 bits for each */
	int cut_off;                 /* the TM prediction of some color would be */
} Shared;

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

STEP void
share_colors(const Macroblock *m, Shared *c)
{
	const Matrix *const q = &m->chroma;
	const vec high = wasm_i32x4_const_splat(-65536), ones = SPLAT16(1);
	vec beside = wasm_i32x4_splat(0), x[4][2];
	const vec seen = wasm_i32x4_eq(wasm_v128_and(wasm_i32x4_splat(m->unseen), wasm_i32x4_const(UNSEEN_COLOR, UNSEEN_COLOR * 2, UNSEEN_COLOR * 4, UNSEEN_COLOR * 8)), wasm_i32x4_splat(0));
	for (int plane = 0; plane < 2; plane++) {
		const vec *const s = m->source.wide_chroma + 8 * plane;
		const Large *const e = &m->work.edges[1 + plane];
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
		beside = wasm_i32x4_add(beside, wasm_v128_and(seen, lane_costs(k0, k1, q->limit[1], wasm_i16x8_const(-5, -6, -5, -6, -5, -6, -5, -6), wasm_i16x8_const(-8, -10, -8, -10, -8, -10, -8, -10), q)));
		/* The first coefficient of a block is twice the sum of its 16 pixels: what a prediction takes from it. */
		const vec sums = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(t[0], ones), wasm_i32x4_dot_i16x8(t[1], ones)), 1);
		const vec rows = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(e->row[0], ones), wasm_i32x4_dot_i16x8(e->row[1], ones)), 3);
		const vec pairs_of = sums_of_two(wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[0], e->column[1]), ones), wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[2], e->column[3]), ones));
		x[MODE_DC][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->dc), 5));
		x[MODE_H][plane] = wasm_i32x4_sub(sums, rows);
		x[MODE_V][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(sums_of_two(pairs_of, pairs_of), 1));
		x[MODE_TM][plane] = wasm_i32x4_add(wasm_i32x4_sub(x[MODE_V][plane], rows), wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->corner), 5));
	}
	for (int mode = 0; mode < 4; mode++)
		wasm_v128_store(c->mean[mode], wasm_i16x8_narrow_i32x4(wasm_v128_and(x[mode][0], seen), wasm_v128_and(x[mode][1], seen)));
	c->seen = seen;
	c->cut_off = cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]);
	c->beside_cost = wasm_i32x4_extract_lane(sum_lanes(beside), 0);
}

/* Transform the colors for DC and the horizontal mode, or for the vertical one and TM. Returns the cheaper one of both,
 * and lowers least to about how much it costs. If none is below that, the answer is before. */
STEP int
try_pair(const Macroblock *m, const Shared *c, int vertical, int before, unsigned *least, vec out[8][2])
{
	const Matrix *const q = &m->chroma;
	const vec p0 = wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12), p1 = wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16);
	const vec without_mean = wasm_i16x8_const(0, -1, -1, -1, -1, -1, -1, -1), use = wasm_i16x8_splat(-vertical);
	const vec seen[4] = { wasm_i32x4_shuffle(c->seen, c->seen, 0, 0, 0, 0), wasm_i32x4_shuffle(c->seen, c->seen, 1, 1, 1, 1),
		wasm_i32x4_shuffle(c->seen, c->seen, 2, 2, 2, 2), wasm_i32x4_shuffle(c->seen, c->seen, 3, 3, 3, 3) };
	vec sum = wasm_i32x4_splat(0);
	for (int i = 0; i < 8; i++) {
		const vec *const s = m->source.wide_chroma + 2 * i, *const column = m->work.edges[1 + (i >> 2)].column + 2 * (i & 1);
		forward(wasm_i16x8_sub(s[0], wasm_v128_and(column[0], use)), wasm_i16x8_sub(s[1], wasm_v128_and(column[1], use)), out[i]);
		sum = wasm_i32x4_add(sum, wasm_v128_and(seen[i & 3], lane_costs(wasm_v128_and(out[i][0], without_mean), out[i][1], q->limit[1], p0, p1, q)));
	}
	const int plain = vertical ? MODE_V : MODE_DC, with_rows = vertical ? MODE_TM : MODE_H;
	const unsigned *const bits = m->settings->color_bits;
	const unsigned column = wasm_i32x4_extract_lane(sum, 0), rest = wasm_i32x4_extract_lane(sum_lanes(sum), 0) - column;
	const unsigned a = bits[plain] + rest + column + mean_costs(wasm_v128_load(c->mean[plain]), q);
	const unsigned b = vertical && c->cut_off ? ~0u : bits[with_rows] + rest + c->beside_cost + mean_costs(wasm_v128_load(c->mean[with_rows]), q);
	const unsigned now = a < b ? a : b;
	if (now >= *least)
		return before;
	*least = now;
	return a <= b ? plain : with_rows;
}

/* Put the coefficients of a mode into those of its pair. */
INLINE void
finish_pair(const Shared *c, int mode, vec out[8][2])
{
	for (int i = 0; i < 8; i++) {
		if (mode == MODE_H || mode == MODE_TM) {
			out[i][0] = wasm_i32x4_replace_lane(out[i][0], 0, c->beside[0][i]);
			out[i][1] = wasm_i32x4_replace_lane(out[i][1], 0, c->beside[1][i]);
		}
		out[i][0] = wasm_i16x8_replace_lane(out[i][0], 0, c->mean[mode][i]);
	}
}


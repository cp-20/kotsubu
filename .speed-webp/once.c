/* ---- The four modes of the colors at once ---- */

/* The sums that make up a cost, for many coefficients: squares of the weak ones and strengths of the strong ones for each
 * lane with 32 bits, and minus the number of strong ones for each place */
typedef struct {
	vec squares, strengths, strong[2];
} Sums;

INLINE void
add_costs(Sums *s, vec c0, vec c1, vec limit)
{
	const vec x = wasm_i16x8_abs(c0), y = wasm_i16x8_abs(c1), a = wasm_i16x8_gt(x, limit), b = wasm_i16x8_gt(y, limit);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	s->squares = wasm_i32x4_add(s->squares, wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2)));
	s->strengths = wasm_i32x4_add(s->strengths, wasm_i32x4_dot_i16x8(wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b)), SPLAT16(1)));
	s->strong[0] = wasm_i16x8_add(s->strong[0], a);
	s->strong[1] = wasm_i16x8_add(s->strong[1], b);
}

/* The costs for each lane, with the prices of the places */
INLINE vec
costs_of(const Sums *s, vec price0, vec price1, const Matrix *q)
{
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(s->strong[0], price0), wasm_i32x4_dot_i16x8(s->strong[1], price1));
	return wasm_i32x4_add(s->squares, wasm_i32x4_add(wasm_i32x4_mul(prices, wasm_i32x4_splat(q->price)), wasm_i32x4_mul(s->strengths, wasm_i32x4_splat(q->slope))));
}

INLINE unsigned
sum_of(vec x)
{
	return wasm_i32x4_extract_lane(sum_lanes(x), 0);
}

/* The cost of the same coefficient of 8 blocks */
INLINE unsigned
cost_of_place(vec c, vec limit, vec price, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c), a = wasm_i16x8_gt(x, limit), weak = wasm_v128_andnot(x, a);
	const vec bits = wasm_i32x4_add(wasm_i32x4_mul(wasm_i32x4_dot_i16x8(a, price), wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(wasm_v128_and(x, a), SPLAT16(1)), wasm_i32x4_splat(q->slope)));
	return sum_of(wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), bits));
}

/* Sums of neighbours in a, then in b */
INLINE vec
sums_of_two(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The coefficients of 8 blocks of colors for all modes. What a prediction takes from the pixels is the same in all rows, in all
 * columns, or a sum of both. The same in all rows: it changes the waves with h = 1 or 3, and those with v = 0. The same in all
 * columns: only the waves with h = 0. */
typedef struct {
	vec plain[8][2];             /* of the pixels themselves */
	vec across[4][2];            /* those with h = 1 and 3 of two blocks, for the vertical mode and TM */
	/* Those with h = 0 for the horizontal mode and TM: pairs of 0 and v = 1, and of v = 2 and 3 */
	int32_t beside[2][8] __attribute__((aligned(16)));
	int16_t mean[4][8] __attribute__((aligned(16)));     /* v = 0 and h = 0 for each mode */
	int16_t second[8] __attribute__((aligned(16)));      /* v = 0 and h = 2 for the vertical mode and TM */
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

/* The first pass of forward(), with the unrounded waves with h = 1 and 3 */
INLINE void
rows_pass(vec d0, vec d1, vec *even, vec *odd, vec *one, vec *three)
{
	const vec a = wasm_i16x8_shl(d0, 5), b = swap_halves(wasm_i16x8_shl(d1, 5));
	vec sum = wasm_i16x8_add(a, b), diff = wasm_i16x8_sub(a, b);
	sum = pick8(sum, 0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15);
	diff = pick8(diff, 0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15);
	const vec o0 = wasm_i32x4_dot_i16x8(sum, PAIR16(16384, 16384)), o2 = wasm_i32x4_dot_i16x8(sum, PAIR16(16384, -16384));
	*one = wasm_i32x4_dot_i16x8(diff, PAIR16(21407, 8867));
	*three = wasm_i32x4_dot_i16x8(diff, PAIR16(8867, -21407));
	*even = wasm_i16x8_shuffle(wasm_u32x4_shr(o0, 16), *one, 0, 9, 2, 11, 4, 13, 6, 15);
	*odd = wasm_i16x8_shuffle(wasm_u32x4_shr(o2, 16), *three, 0, 9, 2, 11, 4, 13, 6, 15);
}

/* Transform the colors for all modes. Returns the one that costs the least. */
STEP int
transform_colors(const Macroblock *m, ColorWaves *c)
{
	const Matrix *const q = &m->chroma;
	const vec zero = wasm_i32x4_splat(0), high = wasm_i32x4_const_splat(-65536), ones = SPLAT16(1), limit = q->limit[1];
	const vec seen = wasm_i32x4_eq(wasm_v128_and(wasm_i32x4_splat(m->unseen), wasm_i32x4_const(UNSEEN_COLOR, UNSEEN_COLOR * 2, UNSEEN_COLOR * 4, UNSEEN_COLOR * 8)), zero);
	/* The first row of waves with h = 0 and 2 counts for each mode. */
	const vec others = wasm_i16x8_const(0, -1, -1, -1, 0, -1, -1, -1);
	const vec keep[4] = { wasm_i32x4_shuffle(seen, seen, 0, 0, 0, 0), wasm_i32x4_shuffle(seen, seen, 1, 1, 1, 1), wasm_i32x4_shuffle(seen, seen, 2, 2, 2, 2), wasm_i32x4_shuffle(seen, seen, 3, 3, 3, 3) };
	Sums plain = { zero, zero, { zero, zero } }, across = plain, beside = plain;
	vec x[4][2], second[2][2];
	for (int plane = 0; plane < 2; plane++) {
		const vec *const s = m->source.wide_chroma + 8 * plane;
		const Large *const e = &m->work.edges[1 + plane];
		vec one[2], three[2], skip, two[2], half[4];
		for (int i = 0; i < 2; i++) {
			rows_pass(e->column[2 * i], e->column[2 * i + 1], &skip, &two[i], &one[i], &three[i]);
			(void) skip;
		}
		for (int i = 0; i < 4; i++) {
			vec *const out = c->plain[4 * plane + i], even, odd, o1, o3;
			rows_pass(s[2 * i], s[2 * i + 1], &even, &odd, &o1, &o3);
			forward_pass(zip_low32(even, odd), zip_high32(even, odd), &out[0], &out[1]);
			add_costs(&plain, wasm_v128_and(out[0], wasm_v128_and(others, keep[i])), wasm_v128_and(out[1], keep[i]), limit);
			half[i] = wasm_i16x8_shuffle(wasm_u32x4_shr(wasm_i32x4_sub(o1, one[i & 1]), 16), wasm_i32x4_sub(o3, three[i & 1]), 0, 9, 2, 11, 4, 13, 6, 15);
		}
		for (int y = 0; y < 2; y++) {
			vec *const out = c->across[2 * plane + y];
			forward_pass(zip_low32(half[2 * y], half[2 * y + 1]), zip_high32(half[2 * y], half[2 * y + 1]), &out[0], &out[1]);
			const vec mask = y ? wasm_i32x4_shuffle(seen, seen, 2, 2, 3, 3) : wasm_i32x4_shuffle(seen, seen, 0, 0, 1, 1);
			add_costs(&across, wasm_v128_and(out[0], mask), wasm_v128_and(out[1], mask), limit);
		}
		/* The first row of waves with h = 2 */
		const vec *const p = c->plain[4 * plane];
		const vec h2 = wasm_i32x4_shr(wasm_i32x4_shl(low_halves(zip_high32(p[0], p[2]), zip_high32(p[4], p[6])), 16), 16);
		const vec d2 = wasm_i32x4_shr(wasm_i32x4_shl(zip_low32(two[0], two[1]), 16), 16);
		second[0][plane] = h2;
		second[1][plane] = wasm_i32x4_sub(h2, low_halves(d2, d2));

		/* The sums of rows of pixels, of two blocks in each vector */
		vec t[2], k1[2], k2[2], k3[2];
		for (int y = 0; y < 2; y++) {
			const vec left = wasm_i16x8_add(s[4 * y], s[4 * y + 1]), right = wasm_i16x8_add(s[4 * y + 2], s[4 * y + 3]);
			t[y] = wasm_i16x8_add(low_halves(left, right), high_halves(left, right));
			const vec r = wasm_i16x8_shl(wasm_i16x8_sub(t[y], wasm_i16x8_shl(e->row[y], 2)), 3);
			k1[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(21407, 8867, -8867, -21407, 21407, 8867, -8867, -21407));
			k2[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(16384, -16384, -16384, 16384, 16384, -16384, -16384, 16384));
			k3[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(8867, -21407, 21407, -8867, 8867, -21407, 21407, -8867));
		}
		const vec b0 = wasm_v128_and(sums_of_two(k1[0], k1[1]), high);
		const vec b1 = wasm_v128_or(wasm_u32x4_shr(sums_of_two(k2[0], k2[1]), 16), wasm_v128_and(sums_of_two(k3[0], k3[1]), high));
		wasm_v128_store(c->beside[0] + 4 * plane, b0);
		wasm_v128_store(c->beside[1] + 4 * plane, b1);
		add_costs(&beside, wasm_v128_and(b0, seen), wasm_v128_and(b1, seen), limit);
		/* The first coefficient of a block is twice the sum of its 16 pixels: what a prediction takes from it. */
		const vec sums = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(t[0], ones), wasm_i32x4_dot_i16x8(t[1], ones)), 1);
		const vec rows = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(e->row[0], ones), wasm_i32x4_dot_i16x8(e->row[1], ones)), 3);
		const vec pairs_of = sums_of_two(wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[0], e->column[1]), ones), wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[2], e->column[3]), ones));
		x[MODE_DC][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->dc), 5));
		x[MODE_H][plane] = wasm_i32x4_sub(sums, rows);
		x[MODE_V][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(sums_of_two(pairs_of, pairs_of), 1));
		x[MODE_TM][plane] = wasm_i32x4_add(wasm_i32x4_sub(x[MODE_V][plane], rows), wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->corner), 5));
	}
	const vec lanes = costs_of(&plain, wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12), wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16), q);
	const vec seen8 = wasm_i16x8_narrow_i32x4(seen, seen), other = wasm_i16x8_narrow_i32x4(second[1][0], second[1][1]);
	wasm_v128_store(c->second, other);
	const unsigned h0 = wasm_i32x4_extract_lane(lanes, 0), h2 = wasm_i32x4_extract_lane(lanes, 2);
	const unsigned k0 = sum_of(costs_of(&beside, wasm_i16x8_const(-5, -6, -5, -6, -5, -6, -5, -6), wasm_i16x8_const(-8, -10, -8, -10, -8, -10, -8, -10), q));
	const unsigned down = sum_of(lanes) - h0 + cost_of_place(wasm_v128_and(wasm_i16x8_narrow_i32x4(second[0][0], second[0][1]), seen8), limit, SPLAT16(-8), q);
	const unsigned along = h2 + sum_of(costs_of(&across, wasm_i16x8_const(-6, -8, -10, -12, -6, -8, -10, -12), wasm_i16x8_const(-10, -12, -14, -16, -10, -12, -14, -16), q)) +
		cost_of_place(wasm_v128_and(other, seen8), limit, SPLAT16(-8), q);
	const vec limit0 = wasm_i16x8_shuffle(q->limit[0], q->limit[0], 0, 0, 0, 0, 0, 0, 0, 0);
	const unsigned rest[4] = { [MODE_DC] = h0 + down, [MODE_H] = k0 + down, [MODE_V] = h0 + along, [MODE_TM] = k0 + along };
	const int without_tm = cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]);
	unsigned least = ~0u;
	int best = MODE_DC;
	for (int mode = 0; mode < 4; mode++) {
		const vec means = wasm_i16x8_narrow_i32x4(x[mode][0], x[mode][1]);
		wasm_v128_store(c->mean[mode], means);
		const unsigned cost = m->settings->color_bits[mode] + rest[mode] + cost_of_place(wasm_v128_and(means, seen8), limit0, SPLAT16(-5), q);
		if (cost < least && !(mode == MODE_TM && without_tm)) {
			least = cost;
			best = mode;
		}
	}
	return best;
}

/* The coefficients of a block with this mode */
INLINE void
color_waves(const ColorWaves *c, int mode, int i, vec out[2])
{
	vec a = c->plain[i][0], b = c->plain[i][1];
	if (mode == MODE_V || mode == MODE_TM) {
		const vec *const p = c->across[i >> 1];
		a = i & 1 ? wasm_i32x4_shuffle(a, p[0], 0, 6, 2, 7) : wasm_i32x4_shuffle(a, p[0], 0, 4, 2, 5);
		b = i & 1 ? wasm_i32x4_shuffle(b, p[1], 0, 6, 2, 7) : wasm_i32x4_shuffle(b, p[1], 0, 4, 2, 5);
		a = wasm_i16x8_replace_lane(a, 4, c->second[i]);
	}
	if (mode == MODE_H || mode == MODE_TM) {
		a = wasm_i32x4_replace_lane(a, 0, c->beside[0][i]);
		b = wasm_i32x4_replace_lane(b, 0, c->beside[1][i]);
	}
	out[0] = wasm_i16x8_replace_lane(a, 0, c->mean[mode][i]);
	out[1] = b;
}


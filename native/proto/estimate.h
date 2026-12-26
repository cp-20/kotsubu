/* What a transformed residual costs, without choosing levels: each strength u (in steps) is left out for u * u, or coded for a + b * u.
 * 58: 1 = 4x4 modes with it, from source pixels, 2 = from reconstructed ones; 60, 61: a, b; 62: large modes, too; 63: colors, too. */
static float
estimate(const vec c[2], const Matrix *q, int scale, int skip_mean)
{
	const float a = KNOB(60, .45f), b = KNOB(61, .15f);
	float sum = 0;
	int16_t in[16], step[16];
	wasm_v128_store(in, c[0]); wasm_v128_store(in + 8, c[1]);
	wasm_v128_store(step, q->step[0]); wasm_v128_store(step + 8, q->step[1]);
	const float unit = 1.f / (step[15] * scale);
	for (int i = skip_mean; i < 16; i++) { const float u = fabsf(in[i] * unit); sum += fminf(u * u, a + b * u); }
	return sum * step[15] * step[15] / 4;
}
static float
estimate_split(Macroblock *m, uint8_t mode[16])
{
	const float s = wasm_i16x8_extract_lane(m->small.step[1], 0), lambda = KNOB(51, .1f) * s * s / 4;
	const int again = KNOB(58, 0) > 1;
	const int up = *m->above_set, side = m->left.set;
	float total = lambda * vp8_bit_cost[145] / 256; int nz = 0;
	surround(m);
	for (int i = 0; i < 16; i++) {
		vec *const near = &NEAR(m, i & 3, i >> 2);
		const vec e = edge_of(near);
		const int above = i < 4 ? m->above_modes[i] & 15 : mode[i - 4], left = i & 3 ? mode[i - 1] : m->left.modes[i >> 2] & 15;
		float best = 1e30f; vec p = e;
		/* 64: only so many modes, those with the least squared errors. 65: weight of their bits there. 66: squared errors decide alone. */
		float first[SUBMODES]; int behind[SUBMODES] = { 0 };
		for (int k = 0; k < SUBMODES; k++)
			first[k] = sse(k == MODE_DC ? predict_dc(e) : k == MODE_TM ? predict_tm(e) : predict_mode(e, k), m->source.luma[i]) + KNOB(65, 1) * lambda * submode_cost[above][left][k] / 256.f;
		for (int k = 0; k < SUBMODES; k++) for (int j = 0; j < SUBMODES; j++) behind[k] += first[j] < first[k] || (first[j] == first[k] && j < k);
		for (int k = 0; k < SUBMODES; k++) {
			if (behind[k] >= (int) KNOB(64, 10)) continue;
			const vec now = k == MODE_DC ? predict_dc(e) : k == MODE_TM ? predict_tm(e) : predict_mode(e, k);
			vec c[2];
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], wasm_u16x8_extend_low_u8x16(now), wasm_u16x8_extend_high_u8x16(now), c);
			const float cost = estimate(c, &m->small, 4, 0) + lambda * submode_cost[above][left][k] / 256.f;
			if (cost < best) best = cost, mode[i] = k, p = now;
		}
		total += best;
		if (again) {
			const vec wide[2] = { wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p) };
			vec c[2], out[2];
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], wide[0], wide[1], c);
			nz |= wasm_v128_any_true(chosen_levels(out, c, &m->small, 3, context_of(nz, up, side, i, 4), 40)) << i;
			*near = pixels_of(out, &m->small, wide);
		}
		else *near = m->source.luma[i];
	}
	return total;
}
static float
estimate_large(Macroblock *m, int *mode)
{
	const float s = wasm_i16x8_extract_lane(m->small.step[1], 0), lambda = KNOB(51, .1f) * s * s / 4;
	float best = 1e30f;
	const int only = *mode;
	for (int k = 0; k < 4; k++) {
		if (KNOB(62, 0) == 0 && k != only) continue;
		vec p[32]; int16_t dc[16], wide[16];
		large_prediction(&m->work.edges[0], k, 4, p);
		float cost = lambda * (large_cost[k] + vp8_bit_cost[255 - 145]) / 256.f;
		for (int i = 0; i < 16; i++) {
			vec c[2];
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], p[2 * i], p[2 * i + 1], c);
			dc[i] = wasm_i16x8_extract_lane(c[0], 0);
			cost += estimate(c, &m->large, 4, 1);
		}
		second_forward(dc, wide);
		/* Units of the second transform: its steps are for the same errors as those of the means */
		const vec c2[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
		const float s2 = wasm_i16x8_extract_lane(m->second.step[1], 0);
		cost += estimate(c2, &m->second, 1, 0) / (s2 * s2) * s * s;
		if (cost < best) best = cost, *mode = k;
	}
	return best;
}
static int
estimate_colors(Macroblock *m, vec errors)
{
	int32_t first[4]; wasm_v128_store(first, wasm_i32x4_add(errors, wasm_v128_load(m->settings->chroma_score)));
	const float s = wasm_i16x8_extract_lane(m->chroma.step[1], 0), lambda = KNOB(51, .1f) * s * s / 4;
	float best = 1e30f; int mode = 0;
	for (int k = 0; k < 4; k++) {
		int behind = 0; for (int j = 0; j < 4; j++) behind += first[j] < first[k] || (first[j] == first[k] && j < k);
		if (KNOB(63, 0) > 1 && behind >= 2) continue;
		float cost = lambda * chroma_cost[k] / 256.f;
		for (int plane = 0; plane < 2; plane++) {
			vec p[8]; large_prediction(&m->work.edges[1 + plane], k, 2, p);
			for (int i = 0; i < 4; i++) {
				vec c[2]; const vec *const t = m->source.wide_chroma + 8 * plane + 2 * i;
				residual(t[0], t[1], p[2 * i], p[2 * i + 1], c);
				cost += estimate(c, &m->chroma, 4, 0);
			}
		}
		if (cost < best) best = cost, mode = k;
	}
	return mode;
}

/* Modes by rate and distortion with real predictions. Costs are in squared samples. */
static float mode_lambda(const Matrix *q, int knob)
{
	const float s = wasm_i16x8_extract_lane(q->step[1], 0);
	return KNOB(knob, 0) * s * s / 4 * KNOB(51, 1);
}
static float sse(vec a, vec b)
{
	const vec d0 = wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(a), wasm_u16x8_extend_low_u8x16(b)), d1 = wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(a), wasm_u16x8_extend_high_u8x16(b));
	const vec s = sum_lanes(wasm_i32x4_add(wasm_i32x4_dot_i16x8(d0, d0), wasm_i32x4_dot_i16x8(d1, d1)));
	return wasm_i32x4_extract_lane(s, 0);
}
/* Also counts lost activity: 55 is the weight of the difference of the energies of the waves (like psychovisual costs) */
static float
rd_split(Macroblock *m, uint8_t mode[16])
{
	const float lambda = mode_lambda(&m->small, 40), l = KNOB(40, 0);
	const int up = *m->above_set, side = m->left.set;
	const uint16_t *const kinds = vp8_bit_cost;
	float total = lambda * kinds[145] / 256;
	int nz = 0;
	surround(m);
	for (int i = 0; i < 16; i++) {
		vec *const near = &NEAR(m, i & 3, i >> 2);
		const vec e = edge_of(near);
		const int above = i < 4 ? m->above_modes[i] & 15 : mode[i - 4], left = i & 3 ? mode[i - 1] : m->left.modes[i >> 2] & 15;
		float best = 1e30f; vec kept_pixels = e; int kept_any = 0;
		for (int k = 0; k < SUBMODES; k++) {
			const vec p = k == MODE_DC ? predict_dc(e) : k == MODE_TM ? predict_tm(e) : predict_mode(e, k);
			const vec wide[2] = { wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p) };
			vec c[2], out[2]; float bits, error;
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], wide[0], wide[1], c);
			best_levels(out, c, &m->small, 3, context_of(nz, up, side, i, 4), l, &bits, &error);
			const vec pixels = pixels_of(out, &m->small, wide);
			const float cost = sse(pixels, m->source.luma[i]) + lambda * (bits + submode_cost[above][left][k] / 256.f);
			if (cost < best) best = cost, mode[i] = k, kept_pixels = pixels, kept_any = wasm_v128_any_true(wasm_v128_or(out[0], out[1]));
		}
		*near = kept_pixels; nz |= kept_any << i; total += best;
	}
	return total;
}

static float
rd_large(Macroblock *m, int *mode)
{
	const float lambda = mode_lambda(&m->small, 40), l = KNOB(40, 0);
	const int up = *m->above_set, side = m->left.set;
	float best = 1e30f;
	for (int k = 0; k < 4; k++) {
		vec p[32]; int16_t dc[16]; vec lv[16][2]; int nz = 0; float bits = 0;
		large_prediction(&m->work.edges[0], k, 4, p);
		for (int i = 0; i < 16; i++) {
			vec c[2]; float b;
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], p[2 * i], p[2 * i + 1], c);
			dc[i] = wasm_i16x8_extract_lane(c[0], 0);
			c[0] = wasm_i16x8_replace_lane(c[0], 0, 0);
			best_levels(lv[i], c, &m->large, 0, context_of(nz, up, side, i, 4), l, &b, NULL);
			nz |= wasm_v128_any_true(wasm_v128_or(lv[i][0], lv[i][1])) << i; bits += b;
		}
		int16_t wide[16]; vec y2[2]; float b;
		second_forward(dc, wide);
		const vec c2[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
		best_levels(y2, c2, &m->second, 1, (up >> 8 & 1) + (side >> 8 & 1), KNOB(42, l), &b, NULL); bits += b;
		wasm_v128_store(wide, wasm_i16x8_mul(y2[0], m->second.step[0])); wasm_v128_store(wide + 8, wasm_i16x8_mul(y2[1], m->second.step[1]));
		second_inverse(wide, dc);
		float cost = lambda * (bits + (large_cost[k] + vp8_bit_cost[255 - 145]) / 256.f);
		for (int i = 0; i < 16; i++) {
			const vec c0 = wasm_i16x8_replace_lane(wasm_i16x8_mul(lv[i][0], m->large.step[0]), 0, dc[i]);
			cost += sse(reconstruct(c0, wasm_i16x8_mul(lv[i][1], m->large.step[1]), p[2 * i], p[2 * i + 1]), m->source.luma[i]);
		}
		if (cost < best) best = cost, *mode = k;
	}
	return best;
}

static int
rd_colors(Macroblock *m)
{
	const float l = KNOB(41, KNOB(40, 0)), lambda = mode_lambda(&m->chroma, 41);
	float best = 1e30f; int mode = 0;
	for (int k = 0; k < 4; k++) {
		float cost = lambda * chroma_cost[k] / 256.f;
		for (int plane = 0; plane < 2; plane++) {
			const int up = *m->above_set >> (4 + 2 * plane), side = m->left.set >> (4 + 2 * plane); int nz = 0;
			vec p[8]; large_prediction(&m->work.edges[1 + plane], k, 2, p);
			for (int i = 0; i < 4; i++) {
				vec c[2], out[2]; float bits; const vec *const s = m->source.wide_chroma + 8 * plane + 2 * i;
				residual(s[0], s[1], p[2 * i], p[2 * i + 1], c);
				best_levels(out, c, &m->chroma, 2, context_of(nz, up, side, i, 2), l, &bits, NULL);
				nz |= wasm_v128_any_true(wasm_v128_or(out[0], out[1])) << i;
				cost += lambda * bits + sse(pixels_of(out, &m->chroma, p + 2 * i), m->source.chroma[4 * plane + i]);
			}
		}
		if (cost < best) best = cost, mode = k;
	}
	return mode;
}

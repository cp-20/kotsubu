/* Exact choices by rate and distortion, slow: what is the most that better decisions can bring?
 * 40, 41, 42: squared steps for each bit (brightness, colors, averages). 45: probabilities of a first pass.
 * 46: the largest error in steps. 43: errors of high frequencies count less. 50: modes 4x4, 53: large ones, 54: colors, 51: weight of their bits */
static int32_t bits_of[4][16][3][68], start_bits[4][16][3][2]; /* by position */
static int learned;
static int up_set, side_set;

static int bit_cost(int p, int bit) { return vp8_bit_cost[bit ? 255 - p : p]; }
static void
learn_costs(const TokenProbs from)
{
	static const uint8_t extra[6][11] = { { 159 }, { 165, 145 }, { 173, 148, 140 }, { 176, 155, 140, 135 }, { 180, 157, 141, 134, 130 }, { 254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129 } };
	static const int base[6] = { 5, 7, 11, 19, 35, 67 }, count[6] = { 1, 2, 3, 4, 5, 11 };
	for (int t = 0; t < 4; t++) for (int n = 0; n < 16; n++) for (int c = 0; c < 3; c++) {
		const uint8_t *p = from[t][bands[n]][c];
		for (int b = 0; b < 2; b++) start_bits[t][n][c][b] = bit_cost(p[0], b);
		for (int l = 0; l < 68; l++) {
			int r = bit_cost(p[1], l > 0);
			if (l) {
				r += 256 + bit_cost(p[2], l > 1);
				if (l > 1) {
					r += bit_cost(p[3], l > 4);
					if (l <= 4) { r += bit_cost(p[4], l > 2); if (l > 2) r += bit_cost(p[5], l == 4); }
					else {
						int k = 5; while (l < base[k]) k--;
						r += bit_cost(p[6], k > 1);
						if (k <= 1) r += bit_cost(p[7], k == 1);
						else { r += bit_cost(p[8], k > 3); r += bit_cost(p[k > 3 ? 10 : 9], k == 3 || k == 5); }
						for (int i = 0; i < count[k]; i++) r += bit_cost(extra[k][i], (l - base[k]) >> (count[k] - 1 - i) & 1);
					}
				}
			}
			bits_of[t][n][c][l] = r;
		}
	}
}

/* The best levels of a block. Returns its cost in squared steps, and only the bits with *bits. */
static float
best_levels(vec out[2], const vec c[2], const Matrix *q, int type, int context, float lambda, float *bits, float *error)
{
	int16_t in[16], step[16], level[16] = { 0 };
	wasm_v128_store(in, c[0]); wasm_v128_store(in + 8, c[1]);
	wasm_v128_store(step, q->step[0]); wasm_v128_store(step + 8, q->step[1]);
	const int first = type == 0, scale = type == 1 ? 1 : 4;
	const uint8_t *const scan = scans[type != 1];
	const float most = KNOB(46, 1.f), slope = KNOB(43, 0), unit = lambda / 256, whole_step = 1.f / ((float) step[15] * scale * step[15] * scale);
	float after[3] = { 0, 0, 0 }, inside[3] = { 1e30f, 1e30f, 1e30f }, rest = 0;
	uint8_t choice[16][3], stop[17][3];
	int nearest[16];
	memset(stop[16], 1, 3);
	for (int n = 15; n >= first; n--) {
		const int at = scan[n], s = step[at] * scale, a = abs(in[at]), near = (a + s / 2) / s;
		const float weight = whole_step / (1 + slope * n);
		float b[3], g[3];
		nearest[n] = near > 67 ? near : 0;
		for (int x = 0; x < 3; x++) {
			b[x] = 1e30f; choice[n][x] = 0;
			for (int l = near; l >= 0 && l >= near - 2; l--) {
				const float e = a - (float) l * s;
				if (l != near && e > most * s) break;
				const float r = e * e * weight + bits_of[type][n][x][l > 67 ? 67 : l] * unit + (l ? after[l > 1 ? 2 : 1] : inside[0]);
				if (r < b[x]) { b[x] = r; choice[n][x] = near - l; }
			}
		}
		const float zero = (float) a * a * weight;
		rest += zero;
		const int may = a <= most * s; /* may the rest be left out? */
		if (!may) rest = 1e30f;
		for (int x = 0; x < 3; x++) {
			const float end = rest + start_bits[type][n][x][0] * unit, go = b[x] + start_bits[type][n][x][1] * unit;
			stop[n][x] = end <= go;
			g[x] = end <= go ? end : go;
		}
		for (int x = 0; x < 3; x++) after[x] = g[x], inside[x] = b[x];
	}
	const float cost = after[context];
	int x = context, open = 1;
	float e2 = 0, r2 = 0;
	for (int n = first; n < 16; n++) {
		const int at = scan[n], s = step[at] * scale, a = abs(in[at]), near = (a + s / 2) / s;
		int l = 0;
		if (open && stop[n][x]) { open = -1; r2 += start_bits[type][n][x][0]; }
		if (open >= 0) {
			if (open) r2 += start_bits[type][n][x][1];
			l = near - choice[n][x];
			r2 += bits_of[type][n][x][l > 67 ? 67 : l];
			x = l > 1 ? 2 : l; open = l > 0;
		}
		else open = -1;
		if (open < 0) { for (; n < 16; n++) { const int k = scan[n]; e2 += (float) in[k] * in[k]; } break; }
		const float e = a - (float) l * s; e2 += e * e;
		level[at] = in[at] < 0 ? -l : l;
	}
	if (bits) *bits = r2 / 256;
	if (error) *error = e2;
	out[0] = wasm_v128_load(level); out[1] = wasm_v128_load(level + 8);
	return cost;
}

/* put_levels() with this choice, if it is asked for */
static vec
chosen_levels(vec out[2], const vec c[2], const Matrix *q, int type, int context, int knob)
{
	const float lambda = KNOB(knob, 0);
	if (!(lambda > 0)) {
		out[0] = levels_of(c[0], q->dead[0], q->inverse[0], q->zero[0]);
		out[1] = levels_of(c[1], q->dead[1], q->inverse[1], q->zero[1]);
	}
	else best_levels(out, c, q, type, context, lambda, NULL, NULL);
	return wasm_v128_or(out[0], out[1]);
}
INLINE int context_of(int nz, int up, int side, int i, int n)
{
	return (i < n ? up >> i & 1 : nz >> (i - n) & 1) + (i % n ? nz >> (i - 1) & 1 : side >> (i / n) & 1);
}

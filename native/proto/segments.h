/* 44: how many places finer or coarser for each doubling of the activity. 47: activity without a change. 48: most places finer, 49: coarser.
 * 56: activity = 0 mean, 1 the calmest quarter of blocks */
static float
activity(const Blocks *b)
{
	float each[16], sum = 0;
	for (int i = 0; i < 16; i++) {
		const vec x = b->wide_luma[2 * i], y = b->wide_luma[2 * i + 1];
		const float s = sum16(x) + sum16(y), q = wasm_i32x4_extract_lane(sum_lanes(wasm_i32x4_add(wasm_i32x4_dot_i16x8(x, x), wasm_i32x4_dot_i16x8(y, y))), 0);
		each[i] = sqrtf(fmaxf((q - s * s / 16) / 16, 0));
		sum += each[i];
	}
	if (KNOB(56, 0) > 0) {
		for (int i = 0; i < 16; i++) for (int j = i; j && each[j] < each[j - 1]; j--) { const float t = each[j]; each[j] = each[j - 1]; each[j - 1] = t; }
		sum = 0; for (int i = 0; i < 4 * (int) KNOB(56, 1); i++) sum += each[i];
		return log2f(1 + sum / (4 * (int) KNOB(56, 1)));
	}
	return log2f(1 + sum / 16);
}
/* The segment of a macroblock by fixed classes of its activity */
static int
choose_segment(const Blocks *b)
{
	if (!segments_on) return 0;
	const float offset = KNOB(44, 0) * (activity(b) - KNOB(47, 3)), low = -KNOB(48, 6), high = KNOB(49, 6);
	int best = 0;
	for (int s = 1; s < 4; s++) if (fabsf(offset - (low + (high - low) * s / 3)) < fabsf(offset - (low + (high - low) * best / 3))) best = s;
	return best;
}

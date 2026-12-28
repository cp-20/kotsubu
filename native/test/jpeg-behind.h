/* What the writer took for white and black samples of a block, for tests. This needs
 * jpeg-writer.c in front of it. */

/* How far each sample of this block of brightness is behind white (above 0) or black
 * (below 0). Zeros if the writer keeps its first levels. beyond: how far they should be, or NULL.
 * Returns whether the writer could do that. */
static int
block_behind(const uint8_t *samples, const int8_t *beyond, size_t stride, int quality, int8_t *behind)
{
	enum { ROOM = 3 + CHUNK };
	static int8_t levels[2][SQUARE * ROOM];
	static uint64_t masks[2][MASKS][ROOM];
	static int16_t means[2][ROOM], large[2][SQUARE * ROOM];
	uint8_t steps[SQUARE], both[SIDE * 2 * SIDE];
	const uint8_t yes = 1;
	int8_t far[SIDE * 2 * SIDE];
	Division d;
	find_steps(steps, 0, quality, 1);
	prepare_division(&d, steps, 0, quality, 1);
	/* A block of one color leaves the levels as they were. */
	memset(levels, 0, sizeof(levels));
	/* find_edges() reads two blocks. */
	for (int i = 0; i < SIDE * 2 * SIDE; i++)
	{
		both[i] = samples[i / (2 * SIDE) * stride + i % SIDE];
		far[i] = beyond ? beyond[i / (2 * SIDE) * stride + i % SIDE] : 0;
	}
	for (int i = 0; i < 2; i++) {
		const Blocks b = { levels[i], { masks[i][0], masks[i][1], masks[i][2] }, means[i], large[i], 3 };
		row_levels(&b, 0, 1, both, far, beyond && i ? &yes : NULL, 2 * SIDE, &d, i && are_coarse(steps));
	}
	memset(behind, 0, SQUARE);
	if (means[0][0] == means[1][0] && masks[0][0][0] == masks[1][0][0] && !memcmp(levels[0], levels[1], SQUARE))
		return 0;
	vec strengths[SIDE], x[SIDE], first[SIDE], wanted[SIDE], kept[SIDE];
	strengths_of(strengths, both, 2 * SIDE);
	for (int way = beyond != NULL; way >= 0; way--) {
		for (int j = 0; j < SIDE; j++)
			wanted[j] = wasm_i16x8_shl(wasm_i16x8_load8x8(far + 2 * SIDE * j), 3);
		strengths_behind(wanted);
		for (int j = 0; j < SIDE; j++)
			wanted[j] = way ? wasm_i16x8_add_sat(strengths[j], wanted[j]) : strengths[j];
		values_behind(x, wanted, both, 2 * SIDE, &d);
		for (int j = 0; j < SIDE; j++) {
			for (int k = 0; k < SIDE; k++) {
				const int now = ((int16_t *) &x[j])[k];
				behind[SIDE * j + k] = way && !now ? far[2 * SIDE * j + k] : now;
			}
			first[j] = wasm_i16x8_shl(wasm_i16x8_load8x8(behind + SIDE * j), 3);
		}
		if (!way || pushed_levels(first, kept, strengths, wanted, &d))
			return way;
	}
	return 0;
}

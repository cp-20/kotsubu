/* What the writer took for white and black samples of a block, for tests. This needs
 * jpeg-writer.c in front of it. */

/* How far each sample of this block of brightness is behind white (above 0) or black
 * (below 0). Zeros if the writer keeps its first levels. */
static void
block_behind(const uint8_t *samples, size_t stride, int quality, int8_t *behind)
{
	enum { ROOM = 3 + CHUNK };
	static int8_t levels[2][SQUARE * ROOM];
	static uint64_t masks[2][MASKS][ROOM];
	static int16_t means[2][ROOM], large[2][SQUARE * ROOM];
	uint8_t steps[SQUARE], both[SIDE * 2 * SIDE];
	Division d;
	find_steps(steps, TABLES[quality >= WHOLE_COLORS][0], quality);
	prepare_division(&d, steps);
	/* find_edges() reads two blocks. */
	for (int i = 0; i < SIDE * 2 * SIDE; i++)
		both[i] = samples[i / (2 * SIDE) * stride + i % SIDE];
	for (int i = 0; i < 2; i++) {
		const Blocks b = { levels[i], { masks[i][0], masks[i][1], masks[i][2] }, means[i], large[i], 3 };
		row_levels(&b, 0, 1, both, 2 * SIDE, &d, i && are_coarse(steps));
	}
	memset(behind, 0, SQUARE);
	if (means[0][0] == means[1][0] && masks[0][0][0] == masks[1][0][0] && !memcmp(levels[0], levels[1], SQUARE))
		return;
	vec strengths[SIDE], x[SIDE];
	strengths_of(strengths, both, 2 * SIDE);
	values_behind(x, strengths, both, 2 * SIDE, &d);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store64_lane(behind + SIDE * j, wasm_i8x16_narrow_i16x8(x[j], x[j]), 0);
}

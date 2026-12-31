/* The predictions of the lossless encoder, and what it finds out about pixels,
 * against plain code that follows RFC 9649. A wrong residual also gives wrong
 * pixels in lossless.c, but nobody would see there that the encoder chose
 * something from wrong numbers. */
#include "../vp8l-any.c"
#include "check.h"

static long tiles, rows_of_pixels, runs;

static int part(uint32_t x, int c) { return x >> 8 * c & 255; }

/* What the format predicts in one of the ways that the encoder uses */
static uint32_t
model_prediction(int mode, uint32_t left, uint32_t above, uint32_t between, uint32_t right)
{
	if (mode > 5)
		return mode == 6 ? right : between;
	uint32_t all = 0;
	int to_left = 0, to_above = 0;
	for (int c = 0; c < 4; c++) {
		to_left += abs(part(above, c) - part(between, c));
		to_above += abs(part(left, c) - part(between, c));
	}
	for (int c = 0; c < 4; c++) {
		const int l = part(left, c), a = part(above, c), b = part(between, c), mean = (l + a) / 2;
		const int value = mode == 0 ? l : mode == 1 ? a : mode == 2 ? mean : mode == 3 ? (to_left < to_above ? l : a)
			: mode == 4 ? l + a - b : mean + (mean - b) / 2;
		all |= (uint32_t) (value < 0 ? 0 : value > 255 ? 255 : value) << 8 * c;
	}
	return all;
}

static uint32_t
model_less_green(uint32_t x)
{
	const uint32_t green = x >> 8 & 255;
	return (x & 0xff00ff00) | ((x >> 16) - green & 255) << 16 | ((x & 255) - green & 255);
}

static uint32_t
model_rest(uint32_t x, uint32_t prediction)
{
	uint32_t all = 0;
	for (int c = 0; c < 4; c++)
		all |= (uint32_t) (part(x, c) - part(prediction, c) & 255) << 8 * c;
	return model_less_green(all);
}

/* Pixels that are random, similar to their neighbors, equal, or extreme */
static void
draw(uint32_t *pixels, size_t n, int stride)
{
	const int kind = some(5), opaque = some(3);
	for (size_t i = 0; i < n; i++) {
		const uint32_t near = !i ? 0xff808080 : i >= (size_t) stride && some(2) ? pixels[i - stride] : pixels[i - 1];
		uint32_t x = some(1 << 16) << 16 | some(1 << 16);
		if (kind == 1 || (kind == 4 && some(3)))
			x = near;
		else if (kind == 2)
			for (int c = 0; c < 4; c++)
				x = (x & ~(255u << 8 * c)) | (uint32_t) (part(near, c) + (int) some(7) - 3 & 255) << 8 * c;
		else if (kind == 3)
			x = (some(2) ? 0xff : 0) | (some(2) ? 0xff00 : 0) | (some(2) ? 0xff0000 : 0) | (some(2) ? 0xff000000 : 0);
		pixels[i] = opaque || some(200) ? x | 0xff000000 : x;
		if (!opaque && kind == 0)
			pixels[i] = x;
	}
}

static void
check_tile(void)
{
	const int stride = VIEW + some(40), step = stride * (1 + some(2) * (COUNT_STEP - 1)), rows = 1 + some(TILE), room = TILE + some(20);
	const size_t n = stride + (rows - 1) * (size_t) step + VIEW, size = (rows - 1) * (size_t) room + TILE;
	uint32_t *const block = malloc(sizeof(uint32_t) * n), *const to = malloc(sizeof(uint32_t) * size);
	draw(block, n, stride);
	for (int mode = 0; mode < 6; mode++) {
		for (size_t i = 0; i < size; i++)
			to[i] = 0x12345678;
		int opaque = 1;
		const int got = predict_tile(mode, block, stride, step, rows, to, room);
		for (int y = 0; y < rows; y++) {
			const uint32_t *const p = block + stride + y * (size_t) step + 4, *const up = p - stride;
			for (int x = 0; x < TILE; x++) {
				const uint32_t want = model_rest(p[x], model_prediction(mode, p[x - 1], up[x], up[x - 1], 0)), found = to[y * (size_t) room + x];
				opaque &= p[x] >> 24 == 255;
				if (found != want)
					fail("prediction %d at %d, %d of a tile: %08x instead of %08x", mode, x, y, found, want);
			}
			for (int x = TILE; x < room && y < rows - 1; x++)
				if (to[y * (size_t) room + x] != 0x12345678)
					fail("prediction %d writes behind a row", mode);
		}
		if (got != opaque)
			fail("prediction %d: opaque is %d instead of %d", mode, got, opaque);
	}
	free(to);
	free(block);
	tiles++;
}

static void
check_survey(void)
{
	const int stride = VIEW + some(40), rows = 1 + some(TILE), step = some(2) ? 2 : 5;
	const size_t n = rows * (size_t) stride + VIEW;
	uint32_t *const block = malloc(sizeof(uint32_t) * n);
	draw(block, n, stride);
	unsigned sums[6] = { 0 }, equal = 0, seen = 0;
	uint32_t all = 0xffffffff;
	for (int y = 0; y < rows; y += step, seen++)
		for (int x = 0; x < TILE; x++) {
			const uint32_t *const p = block + stride + y * (size_t) stride + 4 + x, left = p[-1], above = p[-stride], between = p[-stride - 1];
			all &= *p;
			equal += *p == left || *p == above;
			for (int mode = 0; mode < 6; mode++) {
				const uint32_t rest = model_rest(*p, model_prediction(mode, left, above, between, 0));
				for (int c = 0; c < 4; c++)
					sums[mode] += smaller(abs((int8_t) part(rest, c)), 16);
			}
		}
	int best = 5;
	for (int mode = 4; mode >= 0; mode--)
		if (sums[mode] < sums[best])
			best = mode;
	Tile tile;
	vec found = wasm_i32x4_splat(-1);
	survey_tile(block, stride, rows, step, &tile, &found);
	if (tile.mode != best || tile.energy != sums[best] * 4 / seen || tile.flat != equal * 4 / seen)
		fail("survey of %d rows: prediction %d, energy %d, flat %d instead of %d, %d, %d", rows, tile.mode, tile.energy, tile.flat, best,
			sums[best] * 4 / seen, equal * 4 / seen);
	if (is_opaque(found) != (all >> 24 == 255))
		fail("survey of %d rows: opaque is %d", rows, is_opaque(found));
	free(block);
}

/* About how many bits these bytes take */
static unsigned
model_bits(uint32_t x, int first, int last)
{
	unsigned bits = 0;
	for (int c = first; c <= last; c++) {
		const int size = abs((int8_t) part(x, c));
		bits += size > 12 ? 8 : (int) (2 * log2(1 + size) + 0.5);
	}
	return bits;
}

/* A tile whose quarters have ways to predict of their own */
static void
check_quarters(void)
{
	const int stride = VIEW + some(40), first = some(3) == 0, rows = 1 + some(TILE - first), edge = HALF - first, step = 1 + some(8), room = TILE + some(20);
	const size_t n = rows * (size_t) stride + VIEW;
	uint32_t *const block = malloc(sizeof(uint32_t) * n), *const to = malloc(sizeof(uint32_t) * TILE * room);
	draw(block, n, stride);
	const View v = { block, stride, rows, first };
	Quarters last, now;
	Tile tile;
	for (int q = 0; q < 4; q++)
		last.of[q] = some(MORE_MODES);
	const int alone = some(4) == 0;
	vec found = wasm_i32x4_splat(-1);
	survey_quarters(v, alone ? NULL : &last, &tile, &now, &found);
	unsigned sums[4][MORE_MODES] = { { 0 } }, equal = 0, bits = 0;
	uint32_t all = 0xffffffff;
	for (int y = 0; y < rows; y++)
		for (int x = 0; x < TILE; x++) {
			const uint32_t *const p = block + (y + 1) * (size_t) stride + 4 + x, *const up = p - stride;
			all &= *p;
			equal += *p == p[-1] || *p == *up;
			for (int k = 0; k < MORE_MODES; k++)
				sums[(y >= edge) * 2 + (x >= HALF)][k] += model_bits(model_rest(*p, model_prediction(k, p[-1], *up, up[-1], up[1])), 0, 3);
		}
	for (int q = 0; q < 4; q++) {
		int best = q % 2 ? now.of[q - 1] : alone ? 0 : last.of[q + 1];
		unsigned least = sums[q][best];
		for (int k = 0; k < MORE_MODES; k++)
			if (sums[q][k] + CHANGE < least) {
				least = sums[q][k] + CHANGE;
				best = k;
			}
		bits += least;
		if (now.of[q] != best)
			fail("quarter %d of %d rows: prediction %d instead of %d", q, rows, now.of[q], best);
	}
	if (tile.energy != bits * 4 / rows || tile.flat != equal * 4 / rows)
		fail("survey of quarters, %d rows: energy %d, flat %d instead of %d, %d", rows, tile.energy, tile.flat, bits * 4 / rows, equal * 4 / rows);
	if (is_opaque(found) != (all >> 24 == 255))
		fail("survey of quarters, %d rows: opaque is %d", rows, is_opaque(found));
	const Photo s = { .fine = 1, .quarters = &now };
	predict_view(&s, 0, v, step, to, room);
	for (int y = 0; y * step < rows; y++)
		for (int x = 0; x < TILE; x++) {
			const uint32_t *const p = block + (y * step + 1) * (size_t) stride + 4 + x, *const up = p - stride;
			const int mode = now.of[(y * step >= edge) * 2 + (x >= HALF)];
			const uint32_t want = model_rest(*p, model_prediction(mode, p[-1], *up, up[-1], up[1]));
			if (to[y * (size_t) room + x] != want)
				fail("quarters: %08x instead of %08x with mode %d at %d, %d", to[y * (size_t) room + x], want, mode, x, y * step);
		}
	free(to);
	free(block);
}

/* About how many bits red and blue take with these factors */
static unsigned
related_bits(const uint32_t *tile, int rows, const Tile *t)
{
	uint32_t copy[TILE * TILE];
	unsigned bits = 0;
	memcpy(copy, tile, sizeof(copy));
	relate_tile(copy, rows, TILE, TILE, *t);
	for (int i = 0; i < rows * TILE; i++)
		bits += model_bits(copy[i], 0, 0) + model_bits(copy[i], 2, 2);
	return bits;
}

static void
check_factors(void)
{
	const int rows = 1 + some(TILE), least = some(2) ? 2 : 4;
	uint32_t tile[TILE * TILE];
	draw(tile, TILE * TILE, TILE);
	const Tile last = { .green_red = some(256) - 128, .green_blue = some(256) - 128, .red_blue = some(256) - 128 };
	Tile t = { 0 }, better;
	relate_colors(tile, rows, &t);
	better = t;
	refine_factors(tile, rows, NULL, least, &better);
	const unsigned before = related_bits(tile, rows, &t), after = related_bits(tile, rows, &better);
	if (after > before)
		fail("factors for %d rows: %u bits after %u", rows, after, before);
	Tile same = t;
	refine_factors(tile, rows, &last, least, &same);
	const int kept = same.green_red == last.green_red && same.green_blue == last.green_blue && same.red_blue == last.red_blue;
	const int found = same.green_red == better.green_red && same.green_blue == better.green_blue && same.red_blue == better.red_blue;
	if (related_bits(tile, rows, &last) <= after + rows * 3 / 4 ? !kept : !found)
		fail("factors for %d rows: neither the best ones nor those of the last tile", rows);
}

/* A decoder adds parts of green and red, as the format defines it. */
static void
check_related(void)
{
	const int rows = 1 + some(TILE), cols = 1 + some(TILE), distance = cols + some(20);
	const size_t n = (rows - 1) * (size_t) distance + cols;
	uint32_t *const pixels = malloc(sizeof(uint32_t) * n), *const to = malloc(sizeof(uint32_t) * n);
	draw(pixels, n, distance);
	memcpy(to, pixels, sizeof(uint32_t) * n);
	const Tile tile = { .green_red = some(256) - 128, .green_blue = some(256) - 128, .red_blue = some(256) - 128 };
	relate_tile(to, rows, cols, distance, tile);
	for (size_t i = 0; i < n; i++) {
		uint32_t x = to[i];
		if (i % distance < (size_t) cols) {
			const int green = (int8_t) part(x, 1), red = (uint8_t) (part(x, 2) + (tile.green_red * green >> 5));
			const int blue = (uint8_t) (part(x, 0) + (tile.green_blue * green >> 5) + (tile.red_blue * (int8_t) red >> 5));
			x = (x & 0xff00ff00) | (uint32_t) red << 16 | blue;
		}
		if (x != pixels[i])
			fail("related colors: %08x instead of %08x", x, pixels[i]);
	}
	free(to);
	free(pixels);
}

static void
check_green(void)
{
	const int w = 1 + some(60), h = 1 + some(5), stride = w + some(9);
	const size_t n = (size_t) w * h, reach = VP8L_REACH(stride, w, h);
	uint32_t *const pixels = malloc(sizeof(uint32_t) * reach), *const to = malloc(sizeof(uint32_t) * n);
	draw(pixels, reach, stride);
	const int got = less_green_all(pixels, reach, stride, w, to, n);
	int opaque = 1;
	for (size_t i = 0; i < n; i++) {
		const uint32_t x = pixels[i / w * stride + i % w];
		opaque &= x >> 24 == 255;
		if (to[i] != model_less_green(x))
			fail("less green: %08x instead of %08x", to[i], model_less_green(x));
	}
	if (got != opaque)
		fail("less green: opaque is %d instead of %d", got, opaque);
	const uint32_t prediction = pixels[some(reach)];
	if (rest_of(pixels[0], prediction) != model_rest(pixels[0], prediction))
		fail("the rest of a single pixel");
	free(to);
	free(pixels);
	rows_of_pixels += h;
}

static void
check_equal(void)
{
	const unsigned most = 1 + some(some(4) ? 40 : 4096), distance = 1 + some(20), i = distance + some(20), same = some(most + 3);
	const size_t n = i + most + 3;
	uint32_t *const p = malloc(sizeof(uint32_t) * n);
	for (size_t k = 0; k < n; k++)
		p[k] = k < i ? some(1 << 24) : k < i + same ? p[k - distance] : p[k - distance] ^ 1u << some(32);
	const unsigned got = equal_pixels(p, i, i - distance, most), want = same < most ? same : most;
	if (got != want)
		fail("%u equal pixels instead of %u", got, want);
	free(p);
	runs++;
}

/* The same with runs of equal pixels, and the mask that tells where they are */
static void
check_equal_runs(void)
{
	const unsigned most = 1 + some(some(4) ? 300 : 4096), distance = 1 + some(some(2) ? 20 : 300), i = distance + some(20), same = some(most + 3), often = 1 + some(100);
	const size_t n = i + most + 3;
	uint32_t *const p = malloc(sizeof(uint32_t) * n);
	uint8_t *const left = malloc(MASK(n));
	for (size_t k = 0; k < n; k++)
		p[k] = k < i || k > i + same ? (k && some(often) ? p[k - 1] : (uint32_t) some(3)) : k < i + same ? p[k - distance] : p[k - distance] ^ 1u << some(32);
	compare_pixels(p, n, 1, left);
	const unsigned got = equal_places(p, left, i, i - distance, most), want = same < most ? same : most;
	if (got != want)
		fail("%u equal pixels in runs instead of %u", got, want);
	free(left);
	free(p);
	runs++;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 20000);
	for (int i = 0; i < n; i++) {
		check_tile();
		check_survey();
		check_quarters();
		check_factors();
		check_related();
		check_green();
		check_equal();
		check_equal_runs();
	}
	printf("predict: %ld tiles, %ld rows without green, %ld runs of pixels\n", tiles, rows_of_pixels, runs);
	return finish();
}

/* The parts of the AV1 encoder that compare ways for 8 x 8 pixels: transforms against those of our decoder, which has them all in
 * lanes of 32 bits, and prices against a plain count. Mistakes in these prices would only make files larger.
 *
 *   av1-tries [ROUNDS [SEED]] */
#include "check.h"
/* The checks and the decoder both have this function, and the decoder and the encoder this name. */
#define smaller smaller_
#include "../av1/transforms.h"
#undef smaller
#define FROM_LUMA FROM_LUMA_
#define SMOOTH SMOOTH_
/* The encoder has more functions than these parts. */
#pragma clang diagnostic ignored "-Wunused-function"
#include "../av1/encoder-tries.h"
#include "no-overflow.h"

/* Pixels of a block with its prediction, both by rows: noise, or the largest changes that there can be */
static void
paint(uint8_t *own, uint8_t *guess, int side)
{
	const int way = some(6), noise = 1 + some(255), u = some(8), v = some(8);
	for (int y = 0; y < side; y++) {
		for (int x = 0; x < side; x++) {
			const int i = y * PITCH + x, high = way == 0 ? some(2) : way == 1 ? cos((2 * x + 1) * u * M_PI / 2 / side) * cos((2 * y + 1) * v * M_PI / 2 / side) >= 0 :
				way == 2 ? sin((x + 1) * (2 * u + 1) * M_PI / (2 * side + 1)) * sin((y + 1) * (2 * v + 1) * M_PI / (2 * side + 1)) >= 0 : 1;
			own[i] = way < 4 ? 255 * high : some(noise);
			guess[i] = way < 4 ? 255 * !high : some(noise);
		}
	}
}

/* The largest number of these waves, for values that a block without a loss has */
static int
worst_of(const uint8_t *a, const uint8_t *b, int side)
{
	int worst = 0;
	for (int i = 0; i < side * PITCH; i++)
		if (i % PITCH < side)
			worst = abs(a[i] - b[i]) > worst ? abs(a[i] - b[i]) : worst;
	return worst;
}

/* What a decoder makes of the levels of a transform of this kind */
static void
decode(uint8_t *pixels, const int16_t *levels, const Quantizer *q, int log, enum Transform kind)
{
	static const uint8_t kinds[TRANSFORMS] = { DCT_DCT, ADST_ADST, ADST_DCT, DCT_ADST, IDENTITY, V_DCT, H_DCT };
	const int side = 1 << log;
	static int16_t values[32 * 32];
	uint32_t items[64];
	Coefficients c = { .end = 2, .kind = kinds[kind], .columns = side, .rows = side };
	for (int i = 0; i < side * side; i++) {
		const int across = kind == COSINE_ACROSS ? i % side : i / side, down = kind == COSINE_ACROSS ? i / side : i % side;
		if (levels[i])
			items[c.count++] = (uint32_t) (across * side + down) << 20 | ((levels[i] * ((const int16_t *) q->step)[i]) & 0xfffff);
	}
	add_wide_transform(pixels, PITCH, values, items, &c, log - 2, log - 2, 8, 0);
}

/* All transforms have to be those of a decoder, and waves with small steps have to give the pixels back. */
static void
check_transforms(void)
{
	static Quantizer q[QUANTIZERS][SIZES];
	const int log = 2 + some(2), side = 1 << log, index = some(3) ? some(256) : some(24), second = log == 2 ? some(2) : 0;
	const enum Transform kind = some(TRANSFORMS);
	prepare_quantizer(&q[OF_LUMA][log - 2], index, index, some(2) ? 3 + 2 * some(4) : 0, 0, log);
	prepare_quantizer(&q[OF_OTHERS][log - 2], index, index, 0, 0, log);
	const Quantizer *const used = &q[quantizer_of(kind)][log - 2];
	uint8_t own[8 * PITCH] __attribute__((aligned(16))) = { 0 }, guess[8 * PITCH] __attribute__((aligned(16))) = { 0 }, is[8 * PITCH];
	paint(own, guess, 8);
	vec rest[8], waves[8];
	int16_t levels[64] __attribute__((aligned(16)));
	int end;
	for (int y = 0; y < 8; y++)
		rest[y] = wasm_i16x8_sub(load_low16(own + y * PITCH), load_low16(guess + y * PITCH));
	if (log == 3) {
		vec others[3][8];
		if (kind == COSINES)
			waves_of_rows8(rest, waves);
		else if (kind < PLAIN)
			waves_with_sines8(rest, waves, kind);
		else {
			waves_of_others8(rest, others);
			memcpy(waves, others[kind - PLAIN], sizeof(waves));
		}
		memcpy(is, guess, sizeof(is));
		end = code_one((const Quantizer (*)[SIZES]) q, waves, kind, levels, is);
	}
	else {
		vec others[3][4], pixels, before = wasm_i8x16_const_splat(0);
		if (kind == COSINES)
			waves_of_rows4(rest[0], rest[1], rest[2], rest[3], waves);
		else if (kind < PLAIN)
			waves_with_sines4(rest, waves, kind);
		else {
			waves_of_others4(rest, others);
			memcpy(waves, others[kind - PLAIN], 4 * sizeof(vec));
		}
		/* The second one of both blocks next to each other */
		for (int y = 0; y < 4; y++) {
			memmove(own + y * PITCH, own + y * PITCH + 4 * second, 4);
			memmove(guess + y * PITCH, guess + y * PITCH + 4 * second, 4);
			memcpy((uint8_t *) &before + 4 * y, guess + y * PITCH, 4);
		}
		before = wasm_v128_xor(before, SPLAT8(-128));
		end = code_quarter((const Quantizer (*)[SIZES]) q, waves + 2 * second, kind, before, levels, &pixels);
		pixels = wasm_v128_xor(pixels, SPLAT8(-128));
		for (int y = 0; y < 4; y++)
			memcpy(is + y * PITCH, (uint8_t *) &pixels + 4 * y, 4);
	}
	if (end < 0)
		return;
	uint8_t *const expected = guess;
	if (end)
		decode(expected, levels, used, log, kind);
	const int wrong = worst_of(is, expected, side), lost = worst_of(is, own, side);
	if (wrong)
		fail("transform %d with a side of %d and quantizer %d: %d away from a decoder", kind, side, index, wrong);
	/* The largest error of all waves together is much larger than what is likely. */
	if (index < 4 && lost > 4)
		fail("transform %d with a side of %d and quantizer %d loses %d", kind, side, index, lost);
}

/* The price of a transform, counted wave by wave as the specification has their contexts, section 8.3.2 */
static int
plain_price(const uint8_t *x, const Prices *p, const uint16_t *tables, int log, int lines)
{
	const int side = 1 << log, count = side * side;
	int low[8 + 4][8 + 4] = { 0 }, last = 0, sum = 0;
	for (int i = 0; i < count; i++) {
		const int level = (x[i] + 3) / 8, error = x[i] - 8 * level;
		low[i / side][i % side] = at_most(level, 3);
		if (level && numbers[log - 2][lines][i] > last)
			last = numbers[log - 2][lines][i];
		sum += PRICE_OF_ERROR(error);
	}
	if (!last)
		return sum + p->none;
	int bits = 0;
	while (1 << bits < last)
		bits++;
	sum += p->some + p->ends[bits];
	for (int i = 0; i < count; i++) {
		const int number = numbers[log - 2][lines][i], a = i / side, b = i % side, level = (x[i] + 3) / 8;
		const int near = low[a][b + 1] + low[a + 1][b] + (lines ? low[a][b + 2] + low[a][b + 3] + low[a][b + 4] : low[a + 1][b + 1] + low[a][b + 2] + low[a + 2][b]);
		const int place = lines ? 5 * at_most(b, 2) : a + b < 2 ? 1 : a + b < 4 ? 6 : 11, context = !lines && !i ? 0 : place + at_most((near + 1) / 2, 4);
		const int base = lines ? AT_BASE_LINES + (log - 2) * LINE_CONTEXTS : AT_BASE + 2 * (log - 2) * BASE_CONTEXTS;
		const int of_last = last == 1 ? 0 : last - 1 <= count / 8 ? 1 : last - 1 <= count / 4 ? 2 : 3;
		if (number > last)
			continue;
		const int first = number == last ? price_in(tables, AT_LAST + 2 * (log - 2) * 4 + of_last, at_most(level, 3) - 1, 3) : price_in(tables, base + context, at_most(level, 3), 4);
		sum += at_most(first + ((const uint8_t *) &p->more)[at_most(level, 15)], 255);
	}
	return sum;
}

/* Any probabilities. At least one of 256 keeps each price below a byte. */
static void
any_probabilities(uint16_t tables[8 * PROBABILITY_VECTORS])
{
	for (int at = 0; at < PROBABILITY_VECTORS; at++) {
		int left = 32768;
		for (int i = 1; i < 8; i++)
			tables[8 * at + i] = left = 128 * (8 - i) + some(left - 128 * (8 - i));
	}
}

static void
check_prices(void)
{
	static uint16_t tables[8 * PROBABILITY_VECTORS];
	any_probabilities(tables);
	PriceList list = { .ready = 0 };
	prepare_price_list(&list, tables, 1);
	for (int tries = 0; tries < 20; tries++) {
		const int log = 2 + some(2), lines = some(2), many = 1 + some(12), most = 1 + (some(4) ? some(40) : some(248));
		vec x[4];
		for (int i = 0; i < 64; i++)
			((uint8_t *) x)[i] = some(many) ? some(4) : some(most);
		const Prices *const p = &list.of[log - 2][lines];
		const int is = log == 2 ? price4(x[0], p, lines) : price8(x, p, lines), expected = plain_price((const uint8_t *) x, p, tables, log, lines);
		if (is != expected)
			fail("price %d instead of %d for a side of %d, lines %d", is, expected, 1 << log, lines);
	}
}

/* The quick estimate has to be the same as the full one with only two kinds of transforms. */
static void
check_quick(void)
{
	static uint16_t tables[8 * PROBABILITY_VECTORS];
	static Quantizer q[QUANTIZERS][SIZES];
	const int index = some(256);
	any_probabilities(tables);
	prepare_quantizer(&q[OF_LUMA][0], index, index, 3 + 2 * some(4), 0, 2);
	prepare_quantizer(&q[OF_OTHERS][0], index, index, 0, 0, 2);
	Trial t = { .tables = tables, .q = (const Quantizer (*)[SIZES]) q, .kinds = 7, .no_above = !some(4), .no_left = !some(4), .corner = some(256) - 128 };
	uint8_t pixels[6][16];
	const int noise = 1 + some(256), least = some(257 - noise);
	for (int i = 0; i < 6 * 16; i++)
		pixels[i / 16][i % 16] = least + some(noise);
	for (int i = 0; i < 6; i++)
		*(i < 4 ? &t.quarters[i] : i == 4 ? &t.above : &t.left) = wasm_v128_load(pixels[i]);
	static const uint8_t modes[] = { FLAT, FROM_ABOVE, FROM_LEFT, SMOOTH_, NEAREST };
	Guess g = { .mode = modes[some(5)], .number = -1, .price = some(100) };
	if (!t.no_above && !t.no_left && some(2)) {
		g.number = some(ANGLES);
		find_direction(all_angles[g.number], &g.mode, &g.steps);
	}
	uint8_t kinds[MOST_KINDS];
	int prices[MOST_KINDS], expected = g.price;
	load_kinds(&t, &g, 2, kinds, prices);
	for (int i = 0; i < 4; i++) {
		vec waves[MOST_KINDS][4];
		const vec guess = guess_quarter(&t, t.quarters, &g, i);
		waves_of_quarters((const vec [2]) { t.quarters[i] }, (const vec [2]) { guess }, kinds, 7, waves);
		int few = INT_MAX;
		for (int k = 0; k < MOST_KINDS; k++)
			if (kinds[k] == COSINES || kinds[k] == PLAIN)
				few = at_most(few, prices[k] + sum16(pairs_of(costs_of(waves[k][0], waves[k][1], q[quantizer_of(kinds[k])][0].cost))));
		expected += few;
	}
	const int is = quick_cost_of_four(&t, &g);
	if (is != expected)
		fail("a quick estimate of %d instead of %d for mode %d", is, expected, g.mode);
	if (cost_of_four(&t, &g) > is + COST_OF_FOUR)
		fail("the full estimate is more than the quick one, %d, for mode %d", is, g.mode);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	prepare_orders();
	for (int i = 0; i < 1000 * n; i++)
		check_transforms();
	for (int i = 0; i < 20 * n; i++)
		check_prices();
	prepare_directions();
	for (int i = 0; i < 200 * n; i++)
		check_quick();
	return finish();
}

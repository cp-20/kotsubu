/* The functions with SIMD in the writer of PNG files against plain models. Other ones only
 * choose between valid files. So a mistake in them would never show up in the pixels. */
#include "../deflate-blocks.c"
#include "../deflate-parts.c"
#include "../deflate-paths.c"
#include "../deflate.c"
#include "../png-writer.c"
#include "check.h"

static long hits, copies, costs, steps_seen, longer, joins, tails, moved_ends, new_lists;

/* A few words in any order, so each has many places before with other bytes behind it */
static void
draw_words(uint8_t *to, size_t n)
{
	uint8_t words[5][12];
	for (int i = 0; i < 5 * 12; i++)
		words[i / 12][i % 12] = some(256);
	for (size_t i = 0; i < n; i += 12)
		memcpy(to + i, words[some(5)], n - i < 12 ? n - i : 12);
}

/* Bytes that often appear again: words, noise, a few values, small ones, or runs */
static void
draw_bytes(uint8_t *to, size_t n)
{
	const int kind = some(5), far = 1 + some(300);
	if (kind == 4) {
		draw_words(to, n);
		return;
	}
	for (size_t i = 0; i < n; i++)
		to[i] = kind == 0 ? some(256) : kind == 1 ? some(3) * 85 : kind == 2 ? some(7) - 3 : i < 4 || !some(40) ? some(256) : to[i - 4];
	for (int k = some(20); k > 0; k--) {
		const size_t length = 1 + some(600), from = some(n), at = from + far * (1 + some(3));
		for (size_t i = 0; i < length && at + i < n; i++)
			to[at + i] = to[from + i];
	}
}

/* ---- Matches ---- */

static size_t
plain_same(const uint8_t *p, size_t distance, size_t most)
{
	size_t n = 0;
	const uint8_t *const from = p - distance;
	while (n < most && p[n] == from[n])
		n++;
	return n;
}

static void
check_lengths(const uint8_t *window)
{
	for (int k = 0; k < 200; k++) {
		const size_t distance = 1 + some(some(2) ? 8 : 2000), at = VECTOR + 2000 + some(WINDOW - 5000), most = some(some(2) ? 40 : 2500);
		const uint8_t *const p = window + at;
		if (same_bytes(wasm_v128_load(p), p - distance) != plain_same(p, distance, VECTOR))
			fail("same_bytes: another length");
		if (extend_match(window, at, distance, 0, most) != plain_same(p, distance, most))
			fail("extend_match: another length");
		size_t before = 0;
		while (before < 7 && p[-1 - (int) before] == p[-1 - (int) before - (int) distance])
			before++;
		if (same_before(window, at, distance) != before)
			fail("same_before: another length");
		const size_t length = 200 + some(200);
		const int unit = 1 + some(4), cut = length > LONGEST && distance != (size_t) unit && plain_same(p + LONGEST, unit, VECTOR) == VECTOR;
		if (limited(p, length, distance, unit) != (cut ? LONGEST : length))
			fail("limited: another length");
	}
	const size_t n = some(100), from = some(1000);
	uint8_t to[128];
	memset(to, 1, sizeof(to));
	copy_literals(to, window + from, n);
	if (memcmp(to, window + from, n))
		fail("copy_literals: other bytes");
}

/* ---- Costs ---- */

static void
draw_uses(Uses *u)
{
	uint32_t *const all = (uint32_t *) u;
	const int kind = some(3);
	for (int i = 0; i < (int) USES; i++)
		all[i] = kind == 0 ? some(1000) : kind == 1 ? (some(9) ? 0 : some(100000)) : 1 + some(3);
	if (!some(20))
		memset(u, 0, sizeof(*u));
}

static void
check_most_common(const uint32_t *literals)
{
	const int except = some(LITERALS + 1) - 1;
	uint32_t all, kinds, sum = 0, used = 0, most = 0;
	const int name = most_common(literals, except, &all, &kinds);
	for (int i = 0; i < LITERALS; i++) {
		sum += literals[i];
		used += literals[i] != 0;
		if (i != except && literals[i] > most)
			most = literals[i];
	}
	if (all != sum || kinds != used || (most && (literals[name] != most || name == except)))
		fail("most_common: %d of %u in %u kinds", name, all, kinds);
}

/* The bits that a match saves for each of its lengths, see gains_of() */
static void
plain_gains(const Costs *c, const uint8_t *p, int *gains)
{
	uint8_t near[2][16], length[16], name[2][16];
	wasm_v128_store(near[0], c->by_first);
	wasm_v128_store(near[1], c->by_second);
	wasm_v128_store(name[0], c->first);
	wasm_v128_store(name[1], c->second);
	wasm_v128_store(length, c->lengths);
	int cost[16], four[16], eight[16];
	for (int i = 0; i < 16; i++) {
		int least = 255;
		for (int k = 0; k < 2; k++)
			least = smaller(least, near[k][smaller(abs((int8_t) (p[i] - name[k][0])), 15)]);
		cost[i] = least;
	}
	for (int i = 0; i < 16; i++) {
		four[i] = 0;
		for (int k = i; k >= 0 && k > i - 4; k--)
			four[i] += cost[k];
		eight[i] = (four[i] + (i < 4 ? 0 : four[i - 4]) + 1) / 2;
		const int gain = smaller(eight[i] + (i < 8 ? 0 : eight[i - 8]), 255) - length[i];
		gains[i] = gain > 0 ? gain : 0;
	}
}

/* The shared multiplier gives the integer part of each division, also of those without a
 * rest, where rounding it down would give one less. */
static void
check_multiplier(void)
{
	const uint32_t factor = 1 + some(200), part = 1 + some(DEFLATE_ROOM / factor), sum = factor * part;
	const uint32_t total = some(2) ? part * (1 + some((1 << 24) / part)) : 1 + some(1 << 24);
	const uint64_t scale = multiplier(total, sum);
	for (uint32_t n = 0; n <= sum; n += some(2) ? factor : 1 + some(sum / 8 + 1))
		if ((n * scale >> 31) != (uint64_t) n * total / sum)
			fail("multiplier: another quotient for %u * %u / %u", n, total, sum);
}

/* The expected uses have the same integer parts as with separate divisions,
 * including when one sample stands for several bytes. */
static void
check_expected(const uint8_t *window)
{
	const uint32_t n = some(3) ? 1 + some(DEFLATE_ROOM) : DEFLATE_ROOM, sum = n + 1;
	uint32_t counts[LITERALS] = { 0 }, total = 0, usual = 0, literals[LITERALS];
	Uses u;
	count_bytes(counts, window, n, 8);
	expect_rows(&u, counts, sum);
	for (int i = 0; i < LITERALS; i++) {
		total += counts[i];
		if (u.literals[i] != (uint64_t) counts[i] * (16 * EXPECTED) / sum + 1)
			fail("expect_rows: a different count for %d in %u bytes", i, n);
		literals[i] = u.literals[i] + 16 * counts[i];
		usual += literals[i];
	}
	if (total != n)
		fail("count_bytes: %u instead of %u", total, n);
	expect_new(literals, counts, sum);
	for (int i = 0; i < LITERALS; i++)
		if (literals[i] != (u.literals[i] + 16 * counts[i] + (uint64_t) counts[i] * usual / sum) / 2)
			fail("expect_new: a different count for %d in %u bytes", i, n);
}

static void
check_costs(const uint8_t *window)
{
	Uses u;
	Costs c;
	draw_uses(&u);
	check_most_common(u.literals);
	costs_for(&c, &u);
	uint32_t all, kinds;
	const int first = most_common(u.literals, -1, &all, &kinds), second = most_common(u.literals, first, &all, &kinds);
	uint8_t names[2][16], table[16];
	wasm_v128_store(names[0], c.first);
	wasm_v128_store(names[1], c.second);
	for (int i = 0; i < 16; i++)
		if (names[0][i] != first || names[1][i] != second)
			fail("costs_for: other literals");
	const int bits = some(100), usual = some(45);
	wasm_v128_store(table, costs_around(u.literals, first, bits, usual));
	for (int i = 0; i < 16; i++) {
		const uint32_t n = u.literals[(first + i) & 255] + u.literals[(first - i) & 255];
		if (table[i] != (i == 15 ? usual : between(4, bits + 4 - log_of(n + 1), 44)))
			fail("costs_around: another cost");
	}
	for (int k = 0; k < 50; k++) {
		const uint8_t *const p = window + some(WINDOW);
		int gains[16];
		uint8_t found[16];
		plain_gains(&c, p, gains);
		wasm_v128_store(found, gains_of(&c, wasm_v128_load(p)));
		for (int i = 0; i < 16; i++)
			if (found[i] != gains[i])
				fail("gains_of: %d instead of %d for %d bytes", found[i], gains[i], i + 1);
	}
	costs++;
}

/* ---- Tables ---- */

static Match
plain_better(Match best, const Deflater *d, size_t at, size_t distance, size_t most, const int *gains)
{
	const uint8_t *const p = d->window + at;
	size_t length = plain_same(p, distance, VECTOR);
	if (length < SHORTEST)
		return best;
	int gain = gains[length - 1] - d->costs.distances[highest_bit(distance - 1)];
	if (length == VECTOR) {
		length = most < VECTOR ? most : plain_same(p, distance, most);
		gain += (length - VECTOR) / 2 - 2 * highest_bit(length / VECTOR);
	}
	return gain > best.gain ? (Match) { length, distance, gain } : best;
}

static void
check_tables(Deflater *d, Tables *mine)
{
	Uses u;
	draw_uses(&u);
	costs_for(&d->costs, &u);
	memset(d->tables, 0, sizeof(Tables));
	/* The quick search looks at no place of a series, see deflate_quickly(). */
	const int ways = some(4) ? WAYS : 0;
	d->tables->compared = ways ? 0x5555 : 0;
	*mine = *d->tables;
	const int unit = 1 + some(4);
	size_t at = BEGIN + some(1000);
	for (int k = 0; k < 400; k++, at += unit) {
		const uint8_t *const p = d->window + at;
		const vec here = wasm_v128_load(p);
		const Slots s = slots_of(p, here, unit);
		/* The same pixels have the same places. What is behind them doesn't matter. */
		uint8_t copy[16];
		memcpy(copy, p, 16);
		if (unit == 3)
			memset(copy + 12, some(256), 4);
		const Slots again = slots_of(copy, wasm_v128_load(copy), unit);
		int large = 0;
		for (int i = 0; i < (unit == 3 ? 6 : 8); i++)
			large |= abs((int8_t) p[i]) > 1;
		if (memcmp(&s, &again, sizeof(s)))
			fail("slots_of: it depends on other pixels");
		copy[15 - (unit == 3 ? 4 : 0)] ^= 1;
		const Slots other = slots_of(copy, wasm_v128_load(copy), unit);
		if (large != (other.series == s.series && other.hash == s.hash))
			fail("slots_of: another length of the series");
		const size_t room = 20 + some(300), along = plain_same(p, unit, room);
		if (along >= VECTOR && along + VECTOR <= room) {
			const uint8_t *const distances = d->costs.distances;
			const Match beyond = match_beyond((Match) { along, unit, ALONG }, d->tables, d->window, d->oldest, at, room, unit, distances);
			if (beyond.length > room || plain_same(p, beyond.distance, room) < beyond.length)
				fail("match_beyond: this is not a copy");
			if (beyond.distance != (size_t) unit && (beyond.length < along + LONGER || cost_of(distances, beyond.distance) > cost_of(distances, unit) + DEARER))
				fail("match_beyond: %zu bytes from %zu aren't worth it", beyond.length, beyond.distance);
			longer += beyond.distance != (size_t) unit;
		}
		int gains[16];
		uint8_t bytes[16];
		plain_gains(&d->costs, p, gains);
		for (int i = 0; i < 16; i++)
			bytes[i] = gains[i];
		const size_t reach = at - d->oldest < HISTORY ? at - d->oldest : HISTORY, most = some(some(2) ? 20 : 400);
		Match best = { 0, unit, 0 };
		const Match found = best_known(best, d->tables, d->window, d->oldest, &s, at, here, most, bytes, d->costs.distances);
		size_t distance = (at - mine->one[s.one]) & 0xffff;
		if (distance - 1 < reach)
			best = plain_better(best, d, at, distance, most, gains);
		for (int i = 0; i < ways; i++) {
			distance = (at - mine->places[s.series][i]) & 0xffff;
			if (mine->hashes[s.series][i] == s.hash && distance - 1 < reach)
				best = plain_better(best, d, at, distance, most, gains);
		}
		distance = (at - mine->four[s.four]) & 0xffff;
		if (best.length < VECTOR && distance - 1 < reach)
			best = plain_better(best, d, at, distance, most, gains);
		if (found.length != best.length || found.distance != best.distance || found.gain != best.gain)
			fail("best_known: %zu bytes from %zu instead of %zu from %zu", found.length, found.distance, best.length, best.distance);
		hits += best.length != 0;
		remember_place(d->tables, &s, at);
		mine->one[s.one] = mine->four[s.four] = at;
		for (int i = WAYS - 1; i > 0; i--) {
			mine->hashes[s.series][i] = mine->hashes[s.series][i - 1];
			mine->places[s.series][i] = mine->places[s.series][i - 1];
		}
		mine->hashes[s.series][0] = s.hash;
		mine->places[s.series][0] = at;
	}
	if (memcmp(d->tables, mine, sizeof(Tables)))
		fail("remember_place: other tables");
}

/* ---- The fast search ---- */

static uint32_t
plain_pixel(const uint8_t *p, int unit)
{
	/* Pixels with one or two bytes are too short, so it takes four bytes from there. */
	return p[0] | p[1] << 8 | p[2] << 16 | (unit == 3 ? 0 : (uint32_t) p[3] << 24);
}

static int
all_below(uint32_t pixel, int limit)
{
	for (int i = 0; i < 4; i++)
		if (abs((int8_t) (pixel >> 8 * i)) > limit)
			return 0;
	return 1;
}

static void
check_scan(Deflater *d, uint32_t *marks)
{
	memset(d->tables, 0, sizeof(Tables));
	memset(marks, 0, 4 << MARK_BITS);
	const int unit = 1 + some(4);
	for (size_t at = BEGIN + some(50), k = 0; k < 4; k++) {
		const size_t stop = at + 1 + some(3000), count = (unit == 1 ? scan_1 : unit == 2 ? scan_2 : unit == 3 ? scan_3 : scan_4)(d, at, stop);
		size_t n = 0;
		for (; at < stop; at += 4 * unit) {
			uint32_t now[4], slot[4], found[4];
			for (int i = 0; i < 4; i++) {
				const uint8_t *const p = d->window + at + i * unit;
				const int step = unit == 3 ? 3 : 4;
				const uint32_t a = plain_pixel(p, unit), b = plain_pixel(p + step, unit), c = plain_pixel(p + 2 * step, unit);
				const uint32_t hash = a * 0x9e3779b1 + (all_below(a, 8) ? b * 0x85ebca77 : 0) + (all_below(a, 2) && all_below(b, 2) ? c * 0xc2b2ae3d : 0);
				slot[i] = hash >> (32 - MARK_BITS);
				now[i] = ((at + i * unit) & 0xffff) | (hash << MARK_BITS & 0xffff0000);
				found[i] = marks[slot[i]];
				marks[slot[i]] = now[i];
			}
			for (int i = 0; i < 4; i++) {
				const uint32_t away = (now[i] - found[i]) & 0xffff;
				if (now[i] >> 16 != found[i] >> 16 || away > HISTORY)
					continue;
				if (n < count && d->found[n] != (away | (uint32_t) (at + i * unit) << 16))
					fail("scan: unit %d, pixel %zu + %d: %08x instead of %08x, now %08x before %08x", unit, at, i, d->found[n], away | (uint32_t) (at + i * unit) << 16, now[i], found[i]);
				n++;
			}
		}
		if (n != count)
			fail("scan: %zu places instead of %zu", count, n);
		copies += n;
	}
	if (memcmp(marks, d->tables->marks, 4 << MARK_BITS))
		fail("scan: another table");
}

/* ---- Kinds of files ---- */

static void
draw_colors(uint32_t *pixels, size_t n)
{
	uint32_t palette[400];
	const int colors = 1 + some(some(3) ? 20 : 400), gray = some(2), opaque = some(2), runs = some(2);
	for (int i = 0; i < colors; i++) {
		palette[i] = gray ? some(256) * 0x10101 | some(256) << 24 : some(65536) << 16 | some(65536);
		palette[i] |= opaque ? 255u << 24 : 0;
	}
	for (size_t i = 0; i < n; i++)
		pixels[i] = runs && i && some(30) ? pixels[i - 1] : palette[some(colors)];
	/* One pixel is another kind. */
	if (some(2))
		pixels[some(n)] ^= 1u << some(32);
}

static void
check_colors(void)
{
	const size_t n = 1 + some(some(2) ? 40 : 3000);
	uint32_t *const pixels = malloc(4 * n);
	draw_colors(pixels, n);
	const uint8_t *const p = (const uint8_t *) pixels;
	int opaque = 1, gray = 1, kinds = 0;
	uint32_t *const seen = malloc(4 * n);
	for (size_t i = 0; i < n; i++) {
		opaque &= p[4 * i + 3] == 255;
		gray &= p[4 * i] == p[4 * i + 1] && p[4 * i] == p[4 * i + 2];
		int k = 0;
		while (k < kinds && seen[k] != pixels[i])
			k++;
		if (k == kinds)
			seen[kinds++] = pixels[i];
	}
	if (all_opaque(p, n) != opaque || all_gray(p, n) != gray)
		fail("another answer about opaque or gray pixels");
	static Palette palette;
	memset(&palette, some(256), sizeof(palette));
	const int few = find_colors(&palette, p, n);
	if (few != (kinds <= COLORS) || (few && palette.count != kinds))
		fail("find_colors: %d instead of %d", palette.count, kinds);
	if (few) {
		for (int i = 1; i < kinds; i++)
			if (palette.colors[i - 1] >> 24 == 255 && palette.colors[i] >> 24 != 255)
				fail("find_colors: an opaque color before others");
		uint8_t *const indices = calloc(n + 15, 1);
		find_indices(&palette, p, indices, n);
		for (size_t i = 0; i < n; i++)
			if (indices[i] >= kinds || palette.colors[indices[i]] != pixels[i])
				fail("find_indices: another color");
		for (int depth = 1; depth <= 4; depth *= 2) {
			for (size_t i = 0; i < n; i++)
				indices[i] &= (1 << depth) - 1;
			const size_t size = (n + 15) / 16 * 2 * depth;
			uint8_t *const joined = malloc(size), *const plain = calloc(size, 1);
			pack_indexes(joined, indices, n, depth);
			for (size_t i = 0; i < n; i++)
				plain[i * depth / 8] |= indices[i] << (8 - depth - i * depth % 8);
			if (memcmp(joined, plain, size))
				fail("pack_indexes: other bytes for %d bits", depth);
			free(joined);
			free(plain);
		}
		free(indices);
	}
	free(seen);
	free(pixels);
}

/* 64 colors with equal steps, for all steps up to 4. With one factor for all of them, some would need 60 looks in the table. */
static void
check_ramps(void)
{
	static Palette palette;
	for (int ramp = 0; ramp < 9 * 9 * 9 * 9; ramp++) {
		const int step[4] = { ramp % 9 - 4, ramp / 9 % 9 - 4, ramp / 81 % 9 - 4, ramp / 729 - 4 };
		uint32_t pixels[64] = { 0 };
		uint8_t indices[64 + 15];
		for (int i = 0; i < 64; i++)
			for (int c = 0; c < 4; c++)
				pixels[i] |= (uint32_t) ((step[c] < 0 || (c == 3 && !step[c]) ? 255 : c == 3) + step[c] * (i * 37 % 64)) << 8 * c;
		if (!find_colors(&palette, (const uint8_t *) pixels, 64))
			fail("ramp %d: too many colors", ramp);
		find_indices(&palette, (const uint8_t *) pixels, indices, 64);
		for (int i = 0; i < 64; i++) {
			if (indices[i] >= palette.count || palette.colors[indices[i]] != pixels[i])
				fail("ramp %d: another color", ramp);
			unsigned looks = 0;
			while (looks < FAR_PLACE && palette.key[(color_place(pixels[i], palette.factor, 10) + looks) % SLOTS] != pixels[i])
				looks++;
			if (looks == FAR_PLACE)
				fail("ramp %d: a color is far from its place", ramp);
		}
	}
}

/* ---- Filters ---- */

/* As in chapter 9 of the specification */
static uint8_t
plain_rest(int filter, int here, int left, int above, int corner)
{
	const int p = left + above - corner, a = abs(p - left), b = abs(p - above), c = abs(p - corner);
	switch (filter) {
	case SUB: return here - left;
	case UP: return here - above;
	case AVERAGE: return here - (left + above) / 2;
	case PAETH: return here - (a <= b && a <= c ? left : b <= c ? above : corner);
	default: return here;
	}
}

static uint8_t
rest_at(int filter, const uint8_t *row, const uint8_t *above, int i)
{
	return plain_rest(filter, row[i], i < 4 ? 0 : row[i - 4], above[i], i < 4 ? 0 : above[i - 4]);
}

static void
check_filters(const uint8_t *above, size_t stride, int width)
{
	static const int kinds[4] = { GRAY, GRAY_ALPHA, RGB, RGBA };
	/* Bytes of a BGRA pixel */
	static const uint8_t orders[4][4] = { { 0 }, { 0, 3 }, { 2, 1, 0 }, { 2, 1, 0, 3 } };
	static Writer w;
	const uint8_t *const row = above + stride;
	const int k = some(4), unit = k + 1;
	w.kind = kinds[k];
	w.depth = 8;
	w.from.w = width;
	measure_rows(&w);
	if (w.unit != unit || w.row != (size_t) width * unit)
		fail("measure_rows: another size");
	uint8_t *const to = malloc(width * unit + sizeof(vec));
	for (int filter = NONE; filter < FILTERS; filter++) {
		write_filtered(filter, above, stride, to, width, unit, w.order);
		for (int i = 0; i < width * unit; i++)
			if (to[i] != rest_at(filter, row, above, i / unit * 4 + orders[k][i % unit])) {
				fail("filter %d: another byte %d in a row of %d pixels", filter, i, width);
				break;
			}
	}
	free(to);
}

static void
check_choice(const uint8_t *above, size_t stride, int width)
{
	static const uint8_t small[16] = { 0, 8, 13, 16, 19, 21, 22, 24, 25, 27, 28, 29, 30, 30, 31, 32 };
	static const uint8_t large[16] = { 0, 5, 11, 14, 17, 19, 21, 23, 24, 24, 24, 24, 24, 24, 24, 24 };
	const uint8_t *const row = above + stride;
	const int blocks = (width - 1) / BLOCK, end = blocks * BLOCK + 1;
	uint32_t changed = 0, matches = 0;
	int along = 0, below = 0;
	for (int x = 1; x < end; x++) {
		const int left = !memcmp(row + 4 * x, row + 4 * x - 4, 4), up = !memcmp(row + 4 * x, above + 4 * x, 4);
		for (int i = 4 * x; i < 4 * x + 4; i++)
			changed += row[i] != row[i - 4] && row[i] != above[i];
		matches += !((left && along) || (up && below));
		along = left;
		below = up;
	}
	const uint32_t plain = 114 + 96 * matches + 40 * changed;
	if (plain_cost(above, stride, blocks) != plain)
		fail("plain_cost: another cost of %d pixels", width);
	int best = SUB;
	uint32_t least = UINT32_MAX, cost = 0, found[FILTERS];
	for (int filter = SUB; filter < FILTERS; filter++) {
		uint32_t sum = 0, count = 0, runs = 0;
		int zero = 0;
		for (int x = 1; x < end; x++) {
			int none = 1;
			for (int i = 4 * x; i < 4 * x + 4; i++) {
				const int size = abs((int8_t) rest_at(filter, row, above, i));
				sum += small[smaller(size, 15)] + large[size >> 4];
				count += size != 0;
				none &= size == 0;
			}
			runs += zero && !none;
			zero = none;
		}
		if (sum < least) {
			least = sum;
			best = filter;
			cost = 978 + 116 * runs + sum + 30 * count;
		}
	}
	const int choice = best_filter(above, stride, blocks, found);
	if (choice != best || found[best] != cost)
		fail("best_filter: %d for %u instead of %d for %u", choice, found[choice], best, cost);
}

/* All pixels of a narrow row count, and the last one as often as whole blocks need. */
static void
check_narrow(const uint8_t *above, size_t stride, int width)
{
	uint8_t full[2][4 * (NARROW + 1)];
	const int blocks = width < 3 ? 1 : (width + BLOCK - 2) / BLOCK, end = blocks * BLOCK + 1;
	for (int i = 0; i < 4 * end; i++) {
		const int from = i < 4 * width ? i : 4 * width - 4 + i % 4;
		full[0][i] = above[from];
		full[1][i] = above[stride + from];
	}
	uint32_t costs[FILTERS];
	const int best = best_filter(full[0], sizeof(full[0]), blocks, costs);
	if (choose_filter(above, stride, width, -1, 1) != best)
		fail("choose_filter: another filter for %d pixels", width);
	const int choice = choose_filter(above, stride, width, -1, 0);
	if (choice != NONE && choice != best)
		fail("choose_filter: %d is neither the best filter nor none", choice);
}

static void
check_rows(void)
{
	const int width = 4 + some(some(3) ? 70 : 2000);
	const size_t stride = 4 * width + 4 * some(3);
	uint8_t *const above = malloc(stride + 4 * width), *const row = above + stride;
	draw_bytes(above, stride + 4 * width);
	if (some(2))
		for (int i = 0; i < 4 * width; i++)
			row[i] = some(9) ? above[i] : above[i] + some(40) - 20;
	check_filters(above, stride, width);
	if (width > BLOCK)
		check_choice(above, stride, width);
	if (width <= NARROW)
		check_narrow(above, stride, width);
	if (some(2)) {
		memcpy(row, above, 4 * width);
		if (some(2))
			row[some(4 * width)] ^= 1 << some(8);
	}
	if (same_row(above, stride, width) != !memcmp(row, above, 4 * width))
		fail("same_row: another answer");
	free(above);
}

/* The sums of four bytes for all pairs of literals, whose codes write_pairs() uses, are in
 * its output. Compare that with one literal after another. */
static void
check_pairs(void)
{
	static uint64_t pairs[PAIRS];
	static Codes c;
	static uint8_t one[PACKED + SPARE], other[PACKED + SPARE];
	const int longest = 1 + some(15);
	for (int i = 0; i < LITERALS; i++) {
		const unsigned length = 1 + some(longest);
		c.literals[i] = CODE(some(1u << length), length);
	}
	make_pairs(pairs, c.literals);
	const size_t n = LONG_RUN + some(3000);
	uint8_t *const from = malloc(n);
	const int range = some(2) ? 32 : 40;
	for (size_t i = 0; i < n; i++)
		from[i] = some(2 * range) - range;
	Bits a = { .packed = one, .count = some(8) }, b;
	b = a;
	b.packed = other;
	const size_t done = write_pairs(from, n, &c, pairs, &a);
	uint8_t *to = other;
	for (size_t i = 0; i < done; i++)
		to = append_code(to, c.literals[from[i]], &b.bits, &b.count);
	if (done % 8 || (a.size < PACKED && n - done >= 8) || a.count != b.count || a.size != (size_t) (to - other) || memcmp(one, other, a.size) ||
		(a.count && a.bits >> (64 - a.count) != b.bits >> (64 - b.count)))
		fail("write_pairs: another output for %zu literals", n);
	free(from);
}

/* A one-pixel update must give the same stream as the usual search. */
static void
check_pixel(Deflater *d)
{
	for (int i = 0; i < 256; i++) {
		const uint8_t row[5] = { 0, i, 255 - i, (i + 143) & 255, (i + 144) & 255 };
		uint8_t data[13];
		deflate_pixel(data, row);
		Output out = { 0 };
		deflate_start(d, sizeof(row), 4, 0, &out);
		memcpy(deflate_room(d, sizeof(row)), row, sizeof(row));
		if (!deflate_push(d, sizeof(row), PLAIN) || !deflate_end(d) || !out.first || out.size != sizeof(data) ||
				out.first->size != sizeof(data) || memcmp(out.first->data, data, sizeof(data)))
			fail("another stream for the pixel with red %d", i);
		output_clear(&out);
	}
}

/* Some pixels like the one before, then something that came earlier, with the same pixels in front of it */
static void
check_beyond(Deflater *d)
{
	Uses u;
	draw_uses(&u);
	costs_for(&d->costs, &u);
	memset(d->tables, 0, sizeof(Tables));
	uint8_t *const w = d->window;
	const uint8_t *const costs = d->costs.distances;
	const size_t unit = 1 + some(4), run = VECTOR + some(100), tail = VECTOR + some(60), all = unit + run + tail;
	const size_t first = BEGIN + unit + some(3000), at = first + all + some(some(2) ? 100 : 20000), oldest = some(4) ? d->oldest : first + some(40);
	for (size_t i = 0; i < all; i++)
		w[first - unit + i] = i >= unit && i < unit + run ? w[first - 2 * unit + i] : some(256);
	memcpy(w + at - unit, w + first - unit, all);
	w[at + run + some(tail)] ^= 1;
	const size_t most = run + tail + some(20), along = plain_same(w + at, unit, most), reach = at - oldest < HISTORY ? at - oldest : HISTORY;
	if (along + VECTOR > most)
		return;
	const Slots old = slots_of(w + first + along, wasm_v128_load(w + first + along), unit), s = slots_of(w + at + along, wasm_v128_load(w + at + along), unit);
	remember_place(d->tables, &old, first + along);
	Match best = { along, unit, ALONG };
	if (at - first <= reach && (old.one == s.one || old.four == s.four)) {
		const size_t length = plain_same(w + at, at - first, most);
		if (length >= along + LONGER && cost_of(costs, at - first) <= cost_of(costs, unit) + DEARER)
			best = (Match) { length, at - first, ALONG };
	}
	const Match beyond = match_beyond((Match) { along, unit, ALONG }, d->tables, w, oldest, at, most, unit, costs);
	if (beyond.length != best.length || beyond.distance != best.distance)
		fail("match_beyond: %zu bytes from %zu instead of %zu from %zu", beyond.length, beyond.distance, best.length, best.distance);
	longer += best.length != along;
}

/* Which matches does a new one replace? Try each number of them. */
static void
check_joined(Deflater *d)
{
	Uses u;
	draw_uses(&u);
	costs_for(&d->costs, &u);
	const uint8_t *const costs = d->costs.distances;
	Sequence *const list = d->block.list;
	const size_t all = 12, count = some(all + 1), oldest = some(2) ? VECTOR : BEGIN, at = BEGIN + 4000 + some(3000), from = some(3) ? BEGIN : at - some(500);
	const size_t distance = 1 + some(some(3) ? 9 : 5000), length = SHORTEST + some(some(2) ? 20 : 900), run = some(some(9) ? 4 : 90), room = some(4) ? 1000 : some(40);
	for (size_t i = 0; i < all; i++)
		list[i] = (Sequence) { some(some(9) ? 4 : 90), some(some(3) ? 20 : 256), some(DISTANCES), 0 };
	/* A part of the bytes in front, or all of them, are a copy with this distance. */
	for (size_t i = at - some(3500); i < at; i++)
		d->window[i] = d->window[i - distance];
	Joined best = { .literals = run };
	size_t more = 0, between = 0, behind = run;
	int freed = 0, most = LEAST_SAVED;
	for (size_t k = 1; k <= count && k <= JOINED; k++) {
		const Sequence s = list[all - k];
		more += SHORTEST + s.length + behind;
		between += behind;
		if (behind > MOST_BETWEEN || between > room || at - more < from || at - more < oldest + distance || plain_same(d->window + at - more, distance, more) < more)
			break;
		behind = s.literals;
		freed += costs[s.distance / 2] + LENGTH_COST;
		const int now = (length + LONGEST - 1) / LONGEST, then = (length + more + LONGEST - 1) / LONGEST;
		const int saved = freed + LITERAL_COST * (int) between - (then - now) * (cost_of(costs, distance) + LENGTH_COST);
		if (saved > most) {
			most = saved;
			best = (Joined) { k, more, between, behind };
		}
	}
	const Joined j = joined(list, all, count, run, room, d->window, from, oldest, at, distance, length, costs);
	if (memcmp(&j, &best, sizeof(j)))
		fail("joined: %zu matches with %zu bytes instead of %zu with %zu", j.count, j.more, best.count, best.more);
	joins += j.count;
}

/* What this list of matches and literals stands for, compared with the window */
static void
check_list(const Deflater *d, size_t start, const char *when)
{
	const Block *const b = &d->block;
	size_t at = start, literal = 0;
	for (size_t i = 0; i <= b->count; i++) {
		const size_t run = i < b->count ? b->list[i].literals : b->run;
		if (memcmp(d->window + at, b->literals + literal, run))
			fail("%s: other literals", when);
		literal += run;
		at += run;
		if (i == b->count)
			break;
		const size_t length = SHORTEST + b->list[i].length, distance = distance_of(b->list[i]);
		if (distance > at - start || plain_same(d->window + at, distance, length) < length)
			fail("%s: match %zu isn't a copy", when, i);
		at += length;
	}
	if (at != d->at || literal != b->literal_count)
		fail("%s: %zu bytes instead of %zu", when, at - start, d->at - start);
}

/* Which bytes does a match take from the one before? Try each number of them. Then do so for a whole
 * list, and take it back or not. The bytes have to stay the same. */
static void
check_moves(Deflater *d)
{
	uint32_t uses[LITERALS], others[LITERALS];
	const int rare = some(3), values = 1 + some(3);
	for (int i = 0; i < LITERALS; i++)
		uses[i] = some(1 + rare) ? 0 : some(50), others[i] = some(2) ? 0 : some(500);
	price_lengths(d->costs.by_length, uses, others);
	const uint8_t *const costs = d->costs.by_length + VECTOR;
	uint8_t *const w = d->window;
	Block *const b = &d->block;
	clear_block(b);
	d->oldest = BEGIN;
	const int many = 2 + some(60);
	size_t at = BEGIN;
	for (int k = 0; k < many; k++) {
		const int run = k && some(3) ? 0 : 1 + some(6);
		for (int i = 0; i < run; i++)
			b->literals[b->literal_count++] = w[at++] = some(values);
		const size_t distance = 1 + some(some(2) && at - BEGIN > 8 ? 8 : at - BEGIN), length = SHORTEST + some(some(3) ? 12 : LONGEST - SHORTEST + 1);
		for (size_t i = 0; i < length; i++)
			w[at + i] = w[at + i - distance];
		b->count = add_match(b->list, b->count, run, length, distance);
		at += length;
	}
	for (int i = 0; i < 2 * VECTOR; i++)
		w[at + i] = some(values);
	d->at = at;
	check_list(d, BEGIN, "a list");
	size_t end = at;
	for (size_t i = b->count; i > 1; i--) {
		const Sequence s = b->list[i - 1];
		const size_t start = end - s.length - SHORTEST, distance = distance_of(s);
		if (!s.literals) {
			const int first = b->list[i - 2].length, second = s.length;
			int least = costs[first] + costs[second], best = 0;
			for (int k = 1; k <= first && second + k <= LONGEST - SHORTEST && start - k >= BEGIN + distance && w[start - k] == w[start - k - distance]; k++)
				if (costs[first - k] + costs[second + k] < least) {
					least = costs[first - k] + costs[second + k];
					best = k;
				}
			const int taken = bytes_to_take(d->costs.by_length, first, second, w, BEGIN, start, distance);
			if (taken != best)
				fail("bytes_to_take: %d instead of %d", taken, best);
			moved_ends += taken != 0;
		}
		end = start - s.literals;
	}
	b->listed = some(4) ? 0 : some(b->count);
	const size_t listed = b->listed;
	b->listed = 0;
	const size_t all = b->count;
	b->count = listed;
	count_uses(b);
	b->count = all;
	uint8_t lengths[200];
	for (size_t i = 0; i < b->count; i++)
		lengths[i] = b->list[i].length;
	move_ends(d);
	check_list(d, BEGIN, "move_ends");
	check_ends(b);
	check_list(d, BEGIN, "check_ends");
	count_uses(b);
	Uses right = { 0 };
	int same = 1;
	for (size_t i = 0; i < b->count; i++) {
		right.lengths[b->list[i].length]++;
		same &= lengths[i] == b->list[i].length;
		if (b->list[i].more & TAKEN)
			fail("check_ends: a mark is still there");
	}
	new_lists += !same;
	if (memcmp(right.lengths, b->uses.lengths, sizeof(right.lengths)))
		fail("check_ends: wrong uses");
	clear_block(b);
}

/* ---- Paths and parts ---- */

static uint32_t
step_price(const Prices *p, const Step *s, uint8_t literal)
{
	return s->distance ? p->distances[s->symbol] + p->lengths[s->length + SHORTEST] : p->literals[literal];
}

/* The cheapest way with these options, one by one */
static uint32_t
plain_way(const Paths *p, const uint8_t *data, size_t n, size_t options, const Prices *prices)
{
	uint32_t *const best = malloc(4 * (n + 1));
	best[n] = 0;
	for (size_t i = n; i--;) {
		if (p->counts[i] == JUMP) {
			const Step s = p->options[--options];
			const size_t length = s.length + SHORTEST, start = i + 1 - length;
			for (size_t k = i; k + 1 > start; k--) {
				const size_t left = i + 1 - k;
				const Step rest = { s.distance, left - SHORTEST, s.symbol }, none = { 0 };
				best[k] = left < SHORTEST ? best[k + 1] + step_price(prices, &none, data[k]) : best[i + 1] + step_price(prices, &rest, 0);
				if (!k)
					break;
			}
			i = start;
			continue;
		}
		best[i] = best[i + 1] + prices->literals[data[i]];
		options -= p->counts[i];
		for (int k = 0; k < p->counts[i]; k++) {
			Step s = p->options[options + k];
			for (int length = s.length + SHORTEST, most = length; length >= SHORTEST; length--)
				if (length > most - 4 || length < 7) {
					s.length = length - SHORTEST;
					const uint32_t price = best[i + length] + step_price(prices, &s, 0);
					best[i] = price < best[i] ? price : best[i];
				}
		}
	}
	const uint32_t all = best[0];
	free(best);
	return all;
}

/* The longest copy of the places that had the last bytes of a match and the one behind it. The
 * tables may know places from anywhere in the data, but no copy begins before `oldest`. */
static void
check_longer(const uint8_t *data, const Paths *p, size_t oldest, size_t n)
{
	const size_t places = n > oldest + 8 ? n - oldest - 7 : 0;
	for (int k = 0; k < 200 && places; k++) {
		const size_t i = n - 8 - some(some(2) ? (places < 40 ? places : 40) : places), most = n - i < LONGEST ? n - i : LONGEST, reach = i - oldest < 1 << 15 ? i - oldest : 1 << 15;
		const unsigned length = SHORTEST + some(some(3) && most > 12 ? 10 : most - SHORTEST + 1), nothing = some(256);
		size_t longest = length, from = 0;
		if (length + 4 <= most)
			for (unsigned tries = 0, place = p->seen->four[slot_of_4(load32(data + i + length - 1))]; tries < DEPTH && longest < most; tries++) {
				const size_t distance = (i + length - place) & 0xffff;
				if (!distance || distance > reach)
					break;
				const size_t same = plain_same(data + i, distance, most);
				if (same > longest) {
					longest = same;
					from = distance;
				}
				place = p->seen->earlier[(place - 1) & 0xffff];
			}
		Step s = { nothing, 0, 0 };
		const Step best = from ? match_step(from, longest) : s;
		const unsigned found = longer_option(p, data, i, oldest, most, length, &s);
		if (found != (from != 0) || s.distance != best.distance || s.length != best.length || s.symbol != best.symbol)
			fail("longer_option: %u, %d bytes from %d instead of %zu from %zu", found, s.length + SHORTEST, s.distance, longest, from);
		tails += found;
	}
}

/* All options are copies, and the steps are the cheapest way. This can be a part behind another one, with copies from there or not. */
static void
check_paths(const uint8_t *window, Paths *p)
{
	const size_t n = 1 + some(some(4) ? 3000 : 30000), from = some(2) ? 1 + some(20000) : 0, oldest = some(2) ? some(from + 1) : 0, before = from - oldest;
	const uint8_t *const data = window + from;
	size_t searched;
	const unsigned unit = 1 + some(4), row = some(5) ? 1 + unit * (1 + some(400)) : 1 + some(40000);
	p->quick = some(2);
	forget_places(p);
	if (from)
		find_options(p, window, 0, from, 0, unit, row, &searched);
	const size_t options = find_options(p, window, from, from + n, oldest, unit, row, &searched);
	if (searched > n)
		fail("find_options: it searched at %zu of %zu places", searched, n);
	size_t left = options;
	for (size_t i = n; i--;) {
		const int jump = p->counts[i] == JUMP, count = jump ? 1 : p->counts[i];
		left -= count;
		size_t at = i;
		for (int k = 0; k < count; k++) {
			const Step s = p->options[left + k];
			at = jump ? i + 1 - (s.length + SHORTEST) : i;
			if (s.distance > before + at || s.distance > 1 << 15 || at + s.length + SHORTEST > n || plain_same(data + at, s.distance, n - at) < (size_t) s.length + SHORTEST)
				fail("find_options: this is not a copy");
		}
		i = at;
	}
	if (left)
		fail("find_options: %zu options too many", left);
	check_longer(window, p, oldest, from + n);
	Uses u = { 0 };
	const int rare = some(3);
	for (int i = 0; i < LITERALS; i++)
		u.literals[i] = some(rare ? 20 : 2000), u.lengths[i] = some(4) ? 0 : some(300);
	for (int i = 0; i < DISTANCES; i++)
		u.distances[i] = some(100);
	Prices prices;
	find_prices(&prices, &u);
	/* What was there before doesn't matter: zeros, or prices of another round */
	for (size_t i = 0; i < n; i++)
		p->best[i] = some(3) ? some(MOST_PRICE / CHOICES + 1) * CHOICES : some(2) * MOST_PRICE;
	choose_steps(p, data, n, options, &prices);
	const uint32_t cheapest = plain_way(p, data, n, options, &prices);
	uint32_t sum = 0;
	size_t i = 0;
	while (i < n) {
		const Step s = p->steps[i];
		if (s.distance && (s.distance > before + i || plain_same(data + i, s.distance, n - i) < (size_t) s.length + SHORTEST))
			fail("choose_steps: this is not a copy");
		sum += step_price(&prices, &s, data[i]);
		i += step_length(&s);
		steps_seen++;
	}
	if (i != n || p->best[0] != cheapest || sum != cheapest)
		fail("choose_steps: %u and %u instead of %u for %zu bytes", p->best[0], sum, cheapest, n);
}

/* n * log2(n), exactly */
static double
plain_product(double n)
{
	return n ? n * log2(n) : 0;
}

static void
check_bits(void)
{
	Uses a, b;
	double bits = 80, all[2] = { 0 }, kinds = 0;
	const int most = some(2) ? 3 : 3000;
	for (size_t i = 0; i < sizeof(Uses) / 4; i++) {
		const uint32_t x = some(2) ? some(most) : 0, y = some(2) ? some(most) : 0;
		((uint32_t *) &a)[i] = x;
		((uint32_t *) &b)[i] = y;
		bits -= plain_product(x + y);
		all[i >= 2 * LITERALS] += x + y;
		kinds += x + y > 0;
	}
	bits += plain_product(all[0]) + plain_product(all[1]) + 4.25 * kinds;
	/* The parabola is wrong by up to 0.009 for each use, on both sides. */
	if (fabs(bits_for(&a, &b) - bits) > 1 + .018 * (all[0] + all[1]))
		fail("bits_for: %f instead of %f", bits_for(&a, &b), bits);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	Deflater *const d = deflate_new();
	Tables *const tables = malloc(sizeof(Tables));
	uint32_t *const marks = malloc(4 << MARK_BITS);
	check_pixel(d);
	check_ramps();
	Paths paths;
	if (!make_paths(&paths))
		return 1;
	d->oldest = VECTOR;
	for (int i = 0; i < n; i++) {
		draw_bytes(d->window, WINDOW + BEHIND);
		check_lengths(d->window);
		check_multiplier();
		check_expected(d->window);
		check_costs(d->window);
		check_tables(d, tables);
		check_scan(d, marks);
		check_paths(d->window, &paths);
		for (int k = 0; k < 10; k++) {
			check_beyond(d);
			check_joined(d);
			check_moves(d);
		}
		check_bits();
		for (int k = 0; k < 10; k++) {
			check_colors();
			check_rows();
		}
		check_pairs();
	}
	printf("png-models: %ld costs, %ld matches in tables, %ld places from the fast search, %ld steps, %ld longer and %ld joined matches, %ld longer options, %ld moved ends in %ld lists\n", costs, hits, copies, steps_seen,
		longer, joins, tails, moved_ends, new_lists);
	if (!longer || !joins || !tails || !moved_ends || !new_lists)
		fail("the rare matches never came");
	deflate_free(d);
	free(tables);
	free(marks);
	free_paths(&paths);
	return finish();
}

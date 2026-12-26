import { readFileSync, writeFileSync } from "node:fs";
let c = readFileSync("try-resize/base/resize.c", "utf8");
const put = (s, a, b) => { if (s.split(a).length !== 2) throw new Error("not once: " + a.slice(0, 60)); return s.replace(a, () => b); };
c = put(c, "STEP void\nadd_one_row(", `/* Up to eight rows whose weights have 7 bits. With products of bytes, each instruction has 16 of them. This
 * needs signed samples, so all of them are 128 less. Returns the bits which all pixels have. */
INLINE vec
dot_rows(const uint8_t *const *rows, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	const uint8_t *a = rows[0], *b = rows[1], *c = n > 2 ? rows[2] : a, *d = n > 2 ? rows[3] : a, *e = n > 4 ? rows[4] : a, *f = n > 4 ? rows[5] : a, *g = n > 6 ? rows[6] : a, *h = n > 6 ? rows[7] : a;
	int sum = 0;
	for (int i = 0; i < n; i++)
		sum += weights[i];
#define TWO(i) wasm_i16x8_splat((int16_t) (weights[i] | weights[i + 1] << 8))
	const vec w0 = TWO(0), w1 = n > 2 ? TWO(2) : w0, w2 = n > 4 ? TWO(4) : w0, w3 = n > 6 ? TWO(6) : w0;
#undef TWO
	const vec bias = wasm_i16x8_splat(128 * sum - (start ? 32768 : 0)), flip = SPLAT8(-128);
	vec all = wasm_i32x4_const_splat(-1);
	for (int at = 0; at < 4 * w; at += 16, sums += 16) {
		vec low = bias, high = bias;
		if (!start) {
			low = wasm_i16x8_add(low, wasm_v128_load(sums));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 8));
		}
#define PAIR(p, q, weight) do { \\
			const vec p_ = wasm_v128_load(p + at), q_ = wasm_v128_load(q + at), s_ = wasm_v128_xor(p_, flip), t_ = wasm_v128_xor(q_, flip); \\
			all = wasm_v128_and(all, wasm_v128_and(p_, q_)); \\
			low = wasm_i16x8_add(low, wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_low8(s_, t_), weight)); \\
			high = wasm_i16x8_add(high, wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_high8(s_, t_), weight)); \\
		} while (0)
		PAIR(a, b, w0);
		if (n > 2)
			PAIR(c, d, w1);
		if (n > 4)
			PAIR(e, f, w2);
		if (n > 6)
			PAIR(g, h, w3);
#undef PAIR
		wasm_v128_store(sums, low);
		wasm_v128_store(sums + 8, high);
	}
	return all;
}
#define DOT_ROWS(n) STEP int \\
dot_rows_##n(const uint8_t *const *rows, const int16_t *weights, int16_t *sums, int w, int start) \\
{ \\
	const vec all = start ? dot_rows(rows, weights, n, sums, w, 1) : dot_rows(rows, weights, n, sums, w, 0); \\
	return wasm_i32x4_all_true(wasm_u32x4_ge(all, SPLAT32(0xff000000))); \\
}
DOT_ROWS(2)
DOT_ROWS(4)
DOT_ROWS(6)
DOT_ROWS(8)

STEP void
add_one_row(`);
c = put(c, "/* Add n rows from `first` on, all of which belong to the next new one. */", `/* Add up to 8 rows. Returns if all of their pixels are opaque. */
static int
add_dots(Filter *f, const uint8_t *const *rows, const int16_t *weights, int n, int sum)
{
	const uint8_t *row[8], *tail[8];
	int16_t weight[8] = { 0 };
	uint32_t tails[8][4] = { 0 };
	const int whole = f->w & ~3, rest = f->w & 3, start = !f->total;
	for (int i = 0; i < 8; i++) {
		row[i] = rows[i < n ? i : n - 1], weight[i] = i < n ? weights[i] : 0;
		if (rest) {
			memset(tails[i], 0xff, 16);
			memcpy(tails[i], row[i] + 4 * whole, 4 * rest);
			tail[i] = (const uint8_t *) tails[i];
		}
	}
	int opaque = 1;
	for (int part = 0; part < 1 + !!rest; part++) {
		const uint8_t *const *const from = part ? tail : row;
		int16_t *const sums = f->sums + (part ? 4 * whole : 0);
		const int w = part ? 4 : whole;
		opaque &= n > 6 ? dot_rows_8(from, weight, sums, w, start) : n > 4 ? dot_rows_6(from, weight, sums, w, start) : n > 2 ? dot_rows_4(from, weight, sums, w, start) : dot_rows_2(from, weight, sums, w, start);
	}
	f->total += sum;
	return opaque;
}

/* The same for all rows from \`first\` on, if their weights are small enough and all of them are opaque. */
static int
add_opaque_window(Filter *f, const uint8_t *rows, size_t stride, int first, int n)
{
	if (f->y.whole > 127 || f->wary > 0) {
		f->wary--;
		return 0;
	}
	for (int i = 0; i < n; i += 8) {
		const uint8_t *row[8];
		int16_t weight[8];
		int sum = 0, count = 0;
		for (int k = i; k < n && k < i + 8; k++, count++) {
			row[count] = rows + (first + k) * stride;
			sum += weight[count] = areas_weight(&f->y, f->done, f->next + k, f->total + sum);
		}
		if (add_dots(f, row, weight, count, sum) || !f->alpha)
			continue;
		/* Take all of them back. */
		f->wary = f->patience = f->patience ? f->patience < 256 ? 2 * f->patience : 256 : 8;
		f->total -= sum;
		for (int k = 0; f->total && k < count; k++) {
			const uint32_t at[4] = { 0 };
			const int16_t less[4] = { -weight[k] };
			uint32_t tail[4] = { 0 };
			add_one_row(row[k], at, less, f->sums, f->w & ~3, 0);
			memcpy(tail, row[k] + 4 * (f->w & ~3), 4 * (f->w & 3));
			add_one_row((const uint8_t *) tail, at, less, f->sums + 4 * (f->w & ~3), f->w & 3 ? 4 : 0, 0);
		}
		return i ? -1 : 0;
	}
	return 1;
}

/* Add n rows from \`first\` on, all of which belong to the next new one. */`);
c = put(c, "	Group group = { .row = { first, first, first, first } };", "	if (n <= 8 && add_opaque_window(f, rows, stride, first, n) == 1)\n		return;\n	Group group = { .row = { first, first, first, first } };");
let h = readFileSync("try-resize/base/resize.h", "utf8"); h = put(h, "	int fed;                   /* source rows */", "	int wary, patience;\n	int fed;                   /* source rows */");

// The samples of a new pixel follow each other, so only the first place is loaded.
c = put(c, "INLINE vec\nfinished_pixel(", `INLINE vec
next_column(const int16_t *row, const Pair **at, int pairs, vec total)
{
	const Pair *const p = *at;
	const char *const from = (const char *) row + p->offset;
	for (int i = pairs - 1; i >= 0; i--) {
		const vec both = wasm_v128_load(from + 16 * i);
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(zip_low16(both, high_halves(both, both)), wasm_v128_load32_splat(p[i].weight)));
	}
	*at = p + pairs;
	return total;
}

INLINE vec
finished_pixel(`);
c = put(c, "#define NEXT_PIXEL finished_pixel(column(sums, f->w, table, all, &at, pairs, start), &k, clear)", "#define NEXT_PIXEL finished_pixel(apart || clear ? column(sums, f->w, table, all, &at, pairs, start) : next_column(sums, &at, pairs, start), &k, clear)");
c = put(c, "INLINE void\nfinish_columns(const Filter *f, int clear, int pairs)", "/* apart: the samples of a new pixel don't follow each other. */\nINLINE void\nfinish_columns(const Filter *f, int clear, int pairs, int apart)");
for (const n of [1, 2, 3]) c = put(c, "finish_columns(f, clear, " + n + ")", "finish_columns(f, clear, " + n + ", 0)");
c = put(c, "default: finish_columns(f, clear, f->column_pairs);", "default: finish_columns(f, clear, f->column_pairs, 0);");
c = put(c, "	switch (f->column_pairs) {\n	case 1:", "	if (f->x.points) {\n		finish_columns(f, clear, f->column_pairs, 1);\n		return;\n	}\n	switch (f->column_pairs) {\n	case 1:");
c = put(c, "f->sums = calloc(PADDED(w) + 2, 4 * sizeof(*f->sums));", "f->sums = calloc(PADDED(w) + 2 + 2 * f->column_pairs, 4 * sizeof(*f->sums));");
let a = readFileSync("try-resize/base/areas.c", "utf8");
a = put(a, "	const int from = start > 0 ? start : 0,", "	if (!a->points && start >= 0 && end <= a->src)\n		return between(0, a->whole, a->most - sum);\n	const int from = start > 0 ? start : 0,");
// Only the first and the last sample can have no weight.
a = put(a, "		const int n = area_pairs(a, i, NULL, 0);", `		int n;
		if (a->points)
			n = area_pairs(a, i, NULL, 0);
		else {
			Window window = areas_window(a, i);
			window.start += !areas_weight(a, i, window.start, 0);
			window.end -= window.end > window.start && !areas_weight(a, i, window.end - 1, 0);
			n = (window.end - window.start + 1) / 2;
		}`);
writeFileSync(import.meta.dirname + "/areas.c", a);
writeFileSync(import.meta.dirname + "/resize.c", c); writeFileSync(import.meta.dirname + "/resize.h", h);

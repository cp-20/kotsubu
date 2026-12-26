// Make src/fine (more functions of their own, for the profile) and src/stat (counts of what happens) from src/second
import { cpSync, readFileSync, rmSync, writeFileSync } from "node:fs";
const at = import.meta.dirname + "/src/", make = (name, files) => { rmSync(at + name, { recursive: true, force: true }); cpSync(at + "second", at + name, { recursive: true });
    for (const [file, edits] of Object.entries(files)) { const f = `${at}${name}/native/vp8/${file}`; let s = readFileSync(f, "utf8"); for (const [a, b] of edits) { if (s.split(a).length !== 2) throw new Error(`${name}: ${s.split(a).length - 1} times: ${a}`); s = s.replace(a, () => b); } writeFileSync(f, s); } };
const own = (type, name) => [`INLINE ${type}\n${name}(`, `STEP ${type}\n${name}(`];
make("fine", { "encoder.c": [own("void", "score_submodes"), own("unsigned", "next_score"), own("unsigned", "try_block"), own("void", "code_block"), own("void", "surround"), own("void", "code_averages"), own("void", "put_submodes")], "block.h": [own("unsigned", "put_block")] });
const C = (k, n = 1) => `stat[${k}] += ${n};`;
make("stat", { "encoder.c": [
    ["	const Settings *const v = m->settings;\n	Work *const w = &m->work;\n	Large *const e", `	${C(0)}\n	const Settings *const v = m->settings;\n	Work *const w = &m->work;\n	Large *const e`],
    ["		Split s;\n", `		Split s;\n		${C(1, "quiet")} ${C(2, "!quiet && limit > 0")}\n`],
    ["		if (!quiet && !certain)\n			transform_large(m, mode);", `		${C(3, "divided")} ${C(4, "certain")}\n		if (!quiet && !certain)\n			transform_large(m, mode);\n		if (!quiet && limit > 0 && !divided) ${C(5)}`],
    ["		if (s->score >= limit)\n			return 0;", `		stat[16 + k]++;\n		if (s->score >= limit)\n			return 0;`],
    ["	chroma = code_chroma(m, chroma, quiet_chroma) & 3;", `	if (!quiet_chroma) for (int p = 1; p < 3; p++) { int inside = 1; for (int y = 0; y < 2; y++) for (int x = 0; x < 4; x++) { const vec q = wasm_i16x8_add(e[p].column[x], wasm_i16x8_sub(e[p].row[y], e[p].corner)); inside &= !wasm_v128_any_true(wasm_v128_xor(q, clamp_pixels(q))); } stat[45] += inside; stat[46]++; }
	const int first = chroma; chroma = code_chroma(m, chroma, quiet_chroma) & 3; ${C(6, "quiet_chroma")} ${C(7, "!quiet_chroma && first == chroma")}\n	if (light) { ${C(8, "divided")} if (divided) { ${C(9, "!w->some[0]")} for (int i = 0; i < 16; i++) ${C(10, "!wasm_v128_any_true(wasm_v128_or(w->levels[i][0], w->levels[i][1]))")} } else if (!quiet) { ${C(11, "!w->some[0]")} ${C(12, "!w->some[0] && limit_of > 0")} } }`],
    ["	int score, mode = MODE_DC, divided = 0, quiet = 1;", "	int score, mode = MODE_DC, divided = 0, quiet = 1, limit_of = 0;"],
    ["		divided = !quiet && limit > 0 && code_split(m, &s, 2u * limit);", "		limit_of = limit;\n		divided = !quiet && limit > 0 && code_split(m, &s, 2u * limit);"],
    ["	const int skip = !(w->some[0]", `	${C(13, "w->some[1] != 0")} ${C(13, "w->some[2] != 0")}\n	const int skip = !(w->some[0]`],
    ["	*m->modes++ = fixed_symbol(ROW_SKIP + skip);", `	${C(14, "skip")}\n	*m->modes++ = fixed_symbol(ROW_SKIP + skip);`],
    ["	if (least != ~0u)\n		s->cost += least;", `	{ unsigned f = 0, g = 0; vec again[3]; vec none[16]; score_submodes(e, m->source.luma[i], bits, none, again); f = least_score(again); g = next_score(again, f); stat[best == (f & 15) ? 32 : best == (g & 15) ? 33 : 34]++;
	if (!(m->unseen >> i & 1)) { /* Could a bound from the squared error have ruled out the second and the third mode? */
		const unsigned h = next_score(again, g), order[3] = { f, g, h }; unsigned lowest = ~0u;
		for (int n = 0; n < 3; n++) { const int k = order[n] & 15; const unsigned price = (unsigned) (bits[k] >> 4) * COST_UNIT; const float energy = (float) ((order[n] - (unsigned) bits[k]) >> 4) * COST_UNIT * 0.95f;
			const float strong = 5.f * m->small.price + m->small.slope * sqrtf(energy), bound = price + (energy < strong ? energy : strong);
			if (n) { stat[40 + n] += price >= lowest; stat[42 + n] += bound >= (float) lowest; }
			vec c[2]; const unsigned cost = try_block(m, i, none[k], c) + price; if (cost < lowest) lowest = cost; } } }\n	if (least != ~0u)\n		s->cost += least;`],
    ["	r->tokens.symbols += symbols;", `	r->tokens.symbols += symbols; ${C(15, "symbols")} ${C(35, "mode_symbols")}`],
    // Would the large mode leave no level, and is it still not chosen?
    ["		if (divided)\n			keep_split(m, &s, split);", `		if (divided) { transform_large(m, mode); vec any = wasm_i32x4_splat(0); for (int i = 0; i < 16; i++) { vec l[2]; any = wasm_v128_or(any, put_strong_levels(l, w->large[i], &m->large)); } ${C(36, "!wasm_v128_any_true(any)")} }\n		if (divided)\n			keep_split(m, &s, split);`],
] });

// The four modes of the colors from two transforms; what is cut off or not seen takes the old way
const colors = readFileSync(import.meta.dirname + "/colors.c", "utf8"), chroma = "/* The colors with the mode that costs the least.", choice = `	for (int i = 0; i < 4 && !quiet; i++) {
		const unsigned cost = try_colors(m, i, tried[now]);
		if (cost < least) {
			least = cost;
			mode = i;
			now = !now;
		}
	}
	const vec (*const waves)[2] = (const vec (*)[2]) tried[!now];`;
const fast = check => `	ColorWaves c;
	const vec (*waves)[2] = (const vec (*)[2]) tried[0];
	if (!quiet && !(m->unseen & UNSEEN_COLORS) && !(cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]))) {
		unsigned cost[4];
		transform_colors(m, &c, cost);
		for (int i = 0; i < 4; i++)
			if (cost[i] < least) {
				least = cost[i];
				mode = i;
			}
		for (int i = 0; i < 8; i++)
			color_waves(&c, mode, i, tried[0][i]);
${check}	}
	else {
${choice.replace("	const vec (*const waves)[2] =", "	waves =").replace(/^/gm, "	")}
	}`;
make("colors", { "encoder.c": [[chroma, colors + chroma], [choice, fast("")]] });
make("check", { "encoder.c": [[chroma, colors + chroma], [choice, fast(`		for (int i = 0; i < 4; i++) {
			stat[50]++;
			if (try_colors(m, i, tried[1]) != cost[i]) stat[51 + i]++;
			for (int k = 0; k < 8; k++) {
				vec w[2];
				color_waves(&c, i, k, w);
				if (wasm_v128_any_true(wasm_v128_or(wasm_v128_xor(w[0], tried[1][k][0]), wasm_v128_xor(w[1], tried[1][k][1])))) stat[55 + i]++;
			}
		}
`)]] });

// Whole symbols by tables: the vector of a symbol moves next to its row
const symbolsEdits = (extra, padded = "", file = "tables.c") => ({
    "symbols.h": [["	return bits | row << 8 | vector << 24;", "	return bits | row << 8 | vector << 16;"]],
    "block.h": [["zip_low8(zero, at), b1 = zip_high8(zero, at);", "zip_low8(at, zero), b1 = zip_high8(at, zero);"], ["VEC_BITS + 6);\n		}", "VEC_BITS + 6);\n		}"], ["ROW_TAIL + 2 * ending + (row & 1), prefix >> 24);", "ROW_TAIL + 2 * ending + (row & 1), prefix >> 16 & 255);"]],
    "encoder.c": [["	counts[symbol >> 24][symbol >> 9 & 31]++;", "	counts[symbol >> 16 & 255][symbol >> 9 & 31]++;"],
        ['#include "../unseen.h"\n', '#include "../unseen.h"\n' + padded + `#include "../../../../${file}"\n`],
        ["	const int step = 1 + (int) (v->symbols / SAMPLES);\n", "	const int step = 1 + (int) (v->symbols / SAMPLES);\n	forget_tables();\n"],
        ["	if (!code_partitions(v->list, 1 << part_bits(v, 0), v->symbols, v->vectors))", "	if (!code_with_tables(v->list, 1 << part_bits(v, 0), v->vectors))"],
        ["	return code_partitions(v->list, parts, symbols, v->vectors) && parts_fit(v, parts);", "	return code_with_tables(v->list, parts, v->vectors) && parts_fit(v, parts);"], ...extra] });
make("symbols", symbolsEdits([]));
make("fast", symbolsEdits([[chroma, colors + chroma], [choice, fast("")]]));
make("padded", symbolsEdits([], "#define PADDED\n"));

// The same by pairs: the pair of the mode with the least error first, the other one only if that costs more than LIMIT levels
const pairs = readFileSync(import.meta.dirname + "/pairs.c", "utf8"), byPairs = limit => `	const vec (*waves)[2] = (const vec (*)[2]) tried[0];
	if (!quiet && !(m->unseen & UNSEEN_COLORS) && !(cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]))) {
		Shared c;
		share_colors(m, &c);
		const int first = mode == MODE_V || mode == MODE_TM;
		mode = try_pair(m, &c, first, mode, &least, tried[0]);
		if (least > ${limit}u * 8 * m->chroma.price) {
			const unsigned was = least;
			mode = try_pair(m, &c, !first, mode, &least, tried[1]);
			if (least != was)
				waves = (const vec (*)[2]) tried[1];
		}
		finish_pair(&c, mode, (vec (*)[2]) waves);
	}
	else {
${choice.replace("	const vec (*const waves)[2] =", "	waves =").replace(/^/gm, "	")}
	}`;
for (const limit of [0, 4, 8, 12]) make("pairs" + limit, { "encoder.c": [[chroma, pairs + chroma], [choice, byPairs(limit)]] });
for (const n of [9, 11, 13]) make("watch" + n, symbolsEdits([], "#define WATCH\n#define MOST " + n + "\n"));

// The same with two look-ups for each symbol
make("halves", symbolsEdits([], "", "halves.c")); make("halvespadded", symbolsEdits([], "#define PADDED\n", "halves.c")); make("halveswatch", symbolsEdits([], "#define WATCH\n", "halves.c"));

// The final form: always both pairs, one way for all macroblocks. TM isn't offered where it would be cut off.
const masks = readFileSync(import.meta.dirname + "/masks.c", "utf8"), oneWay = `	const vec (*waves)[2] = (const vec (*)[2]) tried[0];
	if (!quiet) {
		Shared c;
		share_colors(m, &c);
		mode = try_pair(m, &c, 0, mode, &least, tried[0]);
		const unsigned was = least;
		mode = try_pair(m, &c, 1, mode, &least, tried[1]);
		if (least != was)
			waves = (const vec (*)[2]) tried[1];
		finish_pair(&c, mode, (vec (*)[2]) waves);
	}`;
make("masks", { "encoder.c": [[chroma, masks + chroma], [choice, oneWay], ["	int now = 0;\n", ""]] });

// The errors of the large modes from sums of columns and rows
const source2 = readFileSync(at + "second/native/vp8/encoder.c", "utf8"), from = source2.indexOf("/* Squared errors of the four modes. */"), to = source2.indexOf("INLINE void\nlarge_prediction("), oldErrors = source2.slice(from, to), sums = readFileSync(import.meta.dirname + "/sums.c", "utf8");
make("sums", { "encoder.c": [[oldErrors, sums]] });
make("both", { "encoder.c": [[oldErrors, sums], [chroma, masks + chroma], [choice, oneWay], ["	int now = 0;\n", ""]] });

// All four modes in one function: the vertical pair from the first pass of the other one, and sums over all blocks before the prices
const once = readFileSync(import.meta.dirname + "/once.c", "utf8"), useOnce = check => `	const vec (*const waves)[2] = (const vec (*)[2]) tried[0];
	if (!quiet) {
		ColorWaves c;
		mode = transform_colors(m, &c);
		for (int i = 0; i < 8; i++)
			color_waves(&c, mode, i, tried[0][i]);
${check}	}`;
make("once", { "encoder.c": [[chroma, once + chroma], [choice, useOnce("")], ["	int now = 0;\n", ""], ["	unsigned least = ~0u;\n	vec tried", "	vec tried"]].slice(0, 3) });
make("checkonce", { "encoder.c": [[chroma, once + chroma], [choice, useOnce(`		int first = -1;
		for (int i = 0; i < 4; i++) {
			if (i == MODE_TM && (cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]))) continue;
			stat[50]++;
			const unsigned cost = try_colors(m, i, tried[1]);
			if (cost < least) { least = cost; first = i; }
			for (int k = 0; k < 8; k++) {
				vec w[2];
				color_waves(&c, i, k, w);
				if (wasm_v128_any_true(wasm_v128_or(wasm_v128_xor(w[0], tried[1][k][0]), wasm_v128_xor(w[1], tried[1][k][1])))) stat[55 + i]++;
			}
		}
		if (first != mode) stat[51]++;
`)], ["	int now = 0;\n", ""]] });

// The final colors, and edges without unrolled loops, or from one load
const colorsFinal = [[chroma, masks + chroma], [choice, oneWay], ["	int now = 0;\n", ""]];
const loopX = "	for (int x = 0; x < n; x++)\n	COUNTS(x, n, whole(p))\n", loopY = "	for (int y = 0; y < n; y++)\n	COUNTS(y, n, whole(p))\n		p->row[y] = pick8(wasm_v128_load32_zero(left + 4 * (n - 1 - y)), 3, -1, 2, -1, 1, -1, 0, -1, 3, -1, 2, -1, 1, -1, 0, -1);";
const loopXBody = `	{
		const vec four = wasm_v128_load32_zero(above + 4 * x);
		p->column[2 * x] = pick8(four, 0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1);
		p->column[2 * x + 1] = pick8(four, 2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1);
	}`, keepLoop = '	_Pragma("clang loop unroll(disable)")\n';
make("edges", { "encoder.c": [...colorsFinal, [loopX, keepLoop + loopX], [loopY, keepLoop + loopY]] });
make("edges2", { "encoder.c": [...colorsFinal, [loopX + loopXBody, keepLoop + loopX + `	{
		const vec at = wasm_i8x16_splat(4 * x);
		p->column[2 * x] = pick(top, wasm_i8x16_add(at, KEPT8(0, -128, 0, -128, 0, -128, 0, -128, 1, -128, 1, -128, 1, -128, 1, -128)));
		p->column[2 * x + 1] = pick(top, wasm_i8x16_add(at, KEPT8(2, -128, 2, -128, 2, -128, 2, -128, 3, -128, 3, -128, 3, -128, 3, -128)));
	}`], [loopY, keepLoop + `	for (int y = 0; y < n; y++)
		p->row[y] = pick(side, wasm_i8x16_add(wasm_i8x16_splat(4 * (n - 1 - y)), KEPT8(3, -128, 2, -128, 1, -128, 0, -128, 3, -128, 2, -128, 1, -128, 0, -128)));`]] });

// Small arrays at constant addresses, where V8 needs no check: those of the small blocks, then those of the colors, too
const fixedSmall = [["	vec predictions[16], scores[3];", "	static vec predictions[16], scores[3];"], ["		vec waves[2], waves2[2];", "		static vec waves[2], waves2[2];"], ["		Split s;\n", "		static Split s;\n"]];
make("fixed", { "encoder.c": [...colorsFinal, ...fixedSmall] });
make("fixedall", { "encoder.c": [...colorsFinal.map(([a, b]) => [a, b.replace("		Shared c;", "		static Shared c;")]), ...fixedSmall, ["	vec tried[2][8][2];", "	static vec tried[2][8][2];"]] });

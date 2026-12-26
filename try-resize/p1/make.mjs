import { readFileSync, writeFileSync } from "node:fs";
let c = readFileSync("native/planes.c", "utf8");
const put = (s, a, b) => { if (s.split(a).length !== 2) throw new Error("not once: " + a.slice(0, 60)); return s.replace(a, () => b); };
c = put(c, "/* The sums of rows with weights, for two new rows.", `/* Two rows for only one of the new ones */
#define ADD_ONE(sum, s, t, weight) { \\
	const vec s_ = wasm_v128_load(s), t_ = wasm_v128_load(t), low_ = zip_low8(s_, t_), high_ = zip_high8(s_, t_), by_ = weight; \\
	sum##0 = wasm_i32x4_add(sum##0, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(low_), by_)); \\
	sum##1 = wasm_i32x4_add(sum##1, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(low_), by_)); \\
	sum##2 = wasm_i32x4_add(sum##2, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(high_), by_)); \\
	sum##3 = wasm_i32x4_add(sum##3, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(high_), by_)); \\
}

/* The sums of rows with weights, for two new rows.`);
c = put(c, `	const vec half = SPLAT32(1 << 7);
	(void) product(0, stride);`, `	const vec half = SPLAT32(1 << 7);
	/* The window of one new row begins and ends later than that of the other one. Which is the first, and how many
	 * pairs count for only one of them? */
#define NONE(k, which) (!weights[k].weight[which][0] && !weights[k].weight[which][1])
	const int late = NONE(0, 0) ? 0 : 1, early = !late;
	int lead = 0, tail = 0;
	while (lead < pairs && NONE(lead, late))
		lead++;
	while (tail < pairs - lead && NONE(pairs - 1 - tail, early))
		tail++;
	const int both = pairs - lead - tail;
	(void) product(0, stride);`);
const from = c.indexOf("		vec a0 = half, a1 = half, a2 = half"), to = c.indexOf("#define NARROW(p, q)");
c = c.slice(0, from) + `		vec a0 = half, a1 = half, a2 = half, a3 = half, b0 = half, b1 = half, b2 = half, b3 = half;
		const Two *p = weights;
		const uint8_t *row = rows;
		for (int left = lead; left; left--, p++, row += 2 * stride)
			ADD_ONE(a, row, row + stride, wasm_v128_load32_splat(p->weight[early]))
		int left = both;
		for (; left >= 2; left -= 2, p += 2, row += 4 * stride) {
			const vec four = early ? wasm_i32x4_shuffle(wasm_v128_load(p), wasm_v128_load(p), 1, 0, 3, 2) : wasm_v128_load(p);
			const uint8_t *const second = row + stride, *const third = second + stride, *const last = third + stride;
			ADD_ROWS(row, second, four, 0)
			ADD_ROWS(third, last, four, 2)
		}
		if (left) {
			const vec two = early ? wasm_i32x4_shuffle(wasm_v128_load64_zero(p), wasm_v128_load64_zero(p), 1, 0, 3, 2) : wasm_v128_load64_zero(p);
			ADD_ROWS(row, row + stride, two, 0)
			p++;
			row += 2 * stride;
		}
		for (int left = tail; left; left--, p++, row += 2 * stride)
			ADD_ONE(b, row, row + stride, wasm_v128_load32_splat(p->weight[late]))
` + c.slice(to);
c = put(c, "		const vec c = NARROW(a0, a1), d = NARROW(b0, b1), e = NARROW(a2, a3), f = NARROW(b2, b3);", "		vec c = NARROW(a0, a1), d = NARROW(b0, b1), e = NARROW(a2, a3), f = NARROW(b2, b3);\n		if (early) {\n			const vec c0 = c, e0 = e;\n			c = d, d = c0, e = f, f = e0;\n		}");
writeFileSync(import.meta.dirname + "/planes.c", c);

import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.c",
[`#define wasm_v128_store32_lane(...) PNG_PUT_PIXEL(__VA_ARGS__)
#define predicts_above(...) PNG_SEE_AHEAD(__VA_ARGS__)
#define memmove(...) PNG_COPY_FOUR(__VA_ARGS__)
#define PUT_FOURS PNG_PUT_FOURS
#else
#define PUT_FOURS STORE_FOURS
#endif`, `#define wasm_v128_store(...) PNG_PUT_FOURS(__VA_ARGS__)
#define wasm_v128_store32_lane(...) PNG_PUT_PIXEL(__VA_ARGS__)
#define predicts_above(...) PNG_SEE_AHEAD(__VA_ARGS__)
#endif`],
[`		if (step == 4 && x + 64 <= bytes && predicts_above(s.left, s.corner, above + x, filter, 1) &&
			predicts_above(s.lower_left, s.lower_corner, above + x, filter, 1) &&
			!wasm_v128_any_true(wasm_v128_or(wasm_v128_or(any_raw(in), any_raw(in + down)),
				wasm_v128_or(any_raw(in + 2 * down), any_raw(in + 3 * down))))) {
			/* The ring can reuse the upper row for one of the others. */
			memmove(a + x, above + x, 64);
			memmove(b + x - 4, a + x - 4, 64);
			memmove(c + x - 8, b + x - 8, 64);
			memmove(d + x - 12, c + x - 12, 64);
			in += 64;
			x += 64;
			s.left = s.corner = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_lane(b + x - 8, load_pixel(a + x - 4), 1));
			s.lower_left = s.lower_corner = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_lane(d + x - 16, load_pixel(c + x - 12), 1));
			continue;
		}
		const int end = step == 4 && x + 64 < bytes ? x + 64 : bytes;
`, `		if (x + 64 <= bytes && predicts_above(s.left, s.corner, above + x, filter, 1) &&
			predicts_above(s.lower_left, s.lower_corner, above + x, filter, 1) &&
			!wasm_v128_any_true(wasm_v128_or(wasm_v128_or(any_raw(in, step), any_raw(in + down, step)),
				wasm_v128_or(any_raw(in + 2 * down, step), any_raw(in + 3 * down, step))))) {
			/* The last pixel of each row, and that of the first row at the end. The first three
			 * are the same as above them, so they are also the next ones of the rows below. */
			const vec last = wasm_v128_or(wasm_u8x16_narrow_i16x8(s.left, s.lower_left), opaque);
			const vec before = wasm_i32x4_shuffle(last, last, 3, 2, 1, 0);
#define COPY_FOURS(i, from, to) \\
			const vec to = wasm_v128_or(wasm_v128_load(above + x + 16 * (i)), opaque); \\
			wasm_v128_store(a + x + 16 * (i), to); \\
			wasm_v128_store(b + x + 16 * (i) - 4, wasm_i32x4_shuffle(from, to, 3, 4, 5, 6)); \\
			wasm_v128_store(c + x + 16 * (i) - 8, wasm_i32x4_shuffle(from, to, 2, 3, 4, 5)); \\
			wasm_v128_store(d + x + 16 * (i) - 12, wasm_i32x4_shuffle(from, to, 1, 2, 3, 4))
			COPY_FOURS(0, before, first);
			COPY_FOURS(1, first, second);
			COPY_FOURS(2, second, third);
			COPY_FOURS(3, third, end);
#undef COPY_FOURS
			in += 16 * step;
			x += 64;
			s.left = s.corner = wasm_u16x8_extend_low_u8x16(wasm_i32x4_shuffle(end, end, 3, 2, 3, 2));
			s.lower_left = s.lower_corner = wasm_u16x8_extend_low_u8x16(wasm_i32x4_shuffle(end, end, 1, 0, 1, 0));
			continue;
		}
		const int end = x + 64 < bytes ? x + 64 : bytes;
`],
[`			PUT_FOURS(a + x, b`, `			STORE_FOURS(a + x, b`], [`			PUT_FOURS(c + x - 8`, `			STORE_FOURS(c + x - 8`],
[`#undef wasm_v128_load
#undef wasm_v128_store32_lane
#undef predicts_above
#undef memmove
#define undo_four_rows`, `#undef wasm_v128_load
#undef wasm_v128_store
#undef wasm_v128_store32_lane
#undef predicts_above
#define undo_four_rows`], [`#undef PUT_FOURS\n`, ""]);
let f = "native/proofs/memory/png-rows.h", t = readFileSync(f, "utf8");
const cut = (from, to, by) => { const i = t.indexOf(from), j = t.indexOf(to, i); if (i < 0 || j < 0) throw new Error(from); t = t.slice(0, i) + by + t.slice(j); };
cut("#define PNG_PUT_FOURS(", "#define PNG_UNDO_FOUR(", `/* Four pixels for each row, one row after the other */
#define PNG_PUT_FOURS(dest, v) do { \\
	uint8_t *const dest_ = (dest); \\
	PNG_PUT_NEXT(stairs.next, dest_, 16); \\
	stairs.next = (stairs.next + 1) % 4; \\
	wasm_v128_store(dest_, (v)); \\
} while (0)
`);
t = t.replace("#define PNG_PUT(k, dest, n) do { \\\n\t__CPROVER_assert((dest) == PNG_STAIR", "#define PNG_PUT_NEXT(k, dest, n) do { \\\n\t__CPROVER_assert((dest) == PNG_STAIR").replace("\tPNG_PUT(lane, dest_, 4);", "\tPNG_PUT_NEXT(lane, dest_, 4);");
writeFileSync(f, t);

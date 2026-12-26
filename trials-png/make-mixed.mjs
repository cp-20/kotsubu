// make-mixed.mjs: trials-png/mixed.h with a kernel for four rows that each have Paeth or the average, made from undo_four_rows()
import { readFileSync, writeFileSync } from "node:fs";
const t = readFileSync("native/png-reader.c", "utf8"), cut = (a, b) => { const i = t.indexOf(a), j = t.indexOf(b, i); if (i < 0 || j < 0) throw new Error(a); return t.slice(i, j); };
let step = cut("INLINE void\nstep_down(", "/* Store the pixels of two rows"), four = cut("INLINE void\nundo_four_rows(", "#ifdef CBMC\n#undef load_pixel\n#undef wasm_v128_load\n");
const all = (s, a, b) => { if (!s.includes(a)) throw new Error(a); return s.replaceAll(a, b); };
step = all(all(step, "step_down", "mixed_down"), "const int filter)", "const vec average, const vec lower_average)");
step = all(step, "guess_from(filter, s->left, up, s->corner)", "either(average, s->left, up, s->corner)");
step = all(step, "guess_from(filter, s->lower_left, lower_up, s->lower_corner)", "either(lower_average, s->lower_left, lower_up, s->lower_corner)");
four = all(all(four, "undo_four_rows", "undo_mixed_rows"), "step_down(", "mixed_down(");
four = all(all(four, ", filter);\n", ", average, lower_average);\n"), "const int filter)", "const vec average, const vec lower_average)");
// Without the way for equal blocks
const i = four.indexOf("\t\tif (x + 64 <= bytes && predicts_above"), j = four.indexOf("\t\tconst int end = x + 64 < bytes"); if (i < 0 || j < 0) throw new Error("equal blocks");
four = four.slice(0, i) + four.slice(j).replace("const int end = x + 64 < bytes ? x + 64 : bytes;", "const int end = bytes;");
writeFileSync("trials-png/mixed.h", `INLINE vec
either(vec average, vec left, vec up, vec corner)
{
	return wasm_i16x8_relaxed_laneselect(wasm_u16x8_shr(wasm_i16x8_add(left, up), 1), paeth(left, up, corner), average);
}
${cut("#define STORE_FOURS", "#define FOUR_ROWS(")}
${step}
${four}
STEP void
four_mixed_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
{
#define IS(k) (row[(k) * r->stride - 1] == AVERAGE ? -1 : 0)
	undo_mixed_rows(r, row, above, a, b, c, d, wasm_i64x2_make(IS(0), IS(1)), wasm_i64x2_make(IS(2), IS(3)));
#undef IS
}
`);

import { readFileSync, writeFileSync } from "node:fs";
const f = "native/jpeg-steps.h"; let t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
const c = "/* n entries like those in `from`, but behind another step with a value and the\n * coefficients that it passes. Where that gets too much, take only this step. Proof: values */\n";
r(c, ""); r("INLINE void\ncopy_steps(", "\n" + c + "INLINE void\ncopy_steps("); r("#define MOST_COPIED", "/* In promises: what an entry gets, and if `most` is right for the one that it comes from */\n#define MOST_COPIED");
r("		COUNTS(i, 16, whole(order))\n", "		LOOP(writes(i, whole(order)) keeps(i >= 0 && i <= 16 && every(k, 16, k >= i || order[k] == ORDER_IS(k))) lessens(16 - i))\n");
r("			order[i] = i >= SHOWN ? i : i + passed < SHOWN ? i + passed : -1;", "			order[i] = ORDER_IS(i);");
r("		int8_t order[16];\n", "		int8_t order[16];\n#define ORDER_IS(i) ((i) >= SHOWN ? (i) : (i) + passed < SHOWN ? (i) + passed : -1)\n");
r("					wasm_i32x4_add(pick(v, moved), add));\n			}\n", "					wasm_i32x4_add(pick(v, moved), add));\n			}\n#undef ORDER_IS\n");
writeFileSync(f, t);

import { readFileSync, writeFileSync } from "node:fs";
const f = "native/proofs/memory/planted.mjs"; let t = readFileSync(f, "utf8"); const mark = "];\n// The same with the module of Lean that has to refuse it"; if (t.split(mark).length !== 2) throw 1;
const steps = "jpeg-steps.h", list = [
    ["a value of the JPEG lanes is one place too far", steps, "copy_steps", "(i) + passed : -1)\n", "(i) + passed + 1 : -1)\n"],
    ["a lookup passes one coefficient too many", steps, "copy_steps", "passed_by(e, wide) + passed > MOST_PASSED ||", "passed_by(e, wide) + passed > MOST_PASSED + 1 ||"],
    ["values which have no room are lost", steps, "copy_steps", "wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :", "0 ? add :"],
    ["a value with 8 bits is taken for one with 7", steps, "code_entries", "size > 7 || run >= SHOWN", "size > 8 || run >= SHOWN"],
    ["a block goes on behind its end", steps, "code_entries", "NEXT_BLOCK - KIND, wide), wide);\n		return (Most) { 0, 0 };", "-KIND, wide), wide);\n		return (Most) { 0, 0 };"],
    ["the bits of a value aren't inverted", steps, "code_entries", "extend(~j & ((1 << size) - 1), size) << 8", "extend(j, size) << 8"],
    ["long codes are looked up with one bit too few", steps, "code_steps", "new_step(63, ones, 0, KIND, wide) : 0;", "new_step(63, ones - 1, 0, KIND, wide) : 0;"],
    ["a first coefficient changes the wrong way around", steps, "first_entries", "first_change(extend(~j & ((1 << size) - 1), size), wide)", "first_change(-extend(~j & ((1 << size) - 1), size), wide)"],
    ["a first coefficient can have 12 bits", steps, "first_entries", "if (size > MOST_DC)", "if (size > MOST_DC + 1)"],
    ["the rest of a long code goes on as a new code", steps, "rest_entries", "new_step(used, used, passed, -KIND, wide)", "new_step(used, used, passed, 0, wide)"],
    ["the long codes begin one too late", steps, "rest_steps", "(k - ac->offset[n]) & ((1 << bits) - 1)", "(k + 1 - ac->offset[n]) & ((1 << bits) - 1)"],
    ["the last bits of a value are one less", steps, "later_steps", "new_step(LATER, LATER, 0, -2 * KIND, wide)", "new_step(LATER, LATER - 1, 0, -2 * KIND, wide)"],
    ["a first coefficient at the end of the window counts as missing", steps, "first_changes", "size > MOST_DC || rest < 0 ?", "size > MOST_DC || rest <= 0 ?"],
    ["16 zeros count as the end of a block", "jpeg-lanes.h", "single_codes", "if (!size && run < 15)", "if (!size && run <= 15)"],
];
for (const [, file, , from] of list) { const n = readFileSync("native/" + file, "utf8").split(from).length - 1; if (n !== 1) console.log(n, "times", from); }
const line = l => "    [" + l.map((x, i) => i === 1 && x === steps ? "steps" : JSON.stringify(x).replaceAll("\\n", "\\n").replaceAll("\\t", "\\t")).join(", ") + "],\n";
t = t.replace(mark, () => list.map(line).join("") + mark).replace('const levels = "vp8/levels.c", inReader', 'const levels = "vp8/levels.c", steps = "jpeg-steps.h", inReader'); writeFileSync(f, t);

// Would the proofs notice a wrong reader, or a wrong program that follows it? Each mistake here is planted in a copy of the
// sources. In a reader, prove.mjs has to refuse this function because a promise isn't kept. In the program that says what is
// right (vp8.h, vp8-modes.h and vp8-header.h), Lean has to refuse that it is the one of the definition.
// That only means something if the same check accepts everything without a mistake. So each run begins with that.
//     node native/proofs/memory/planted.mjs [--lean] [--shard 1/4] [WORDS...]
// --lean takes the mistakes in the program, and WORDS only those with any of these words in their description.
import { execFileSync, spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";

const native = resolve(import.meta.dirname, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native"));
const { values: { shard, lean }, positionals: words } = parseArgs({ allowPositionals: true, options: { shard: { type: "string", default: "1/1" }, lean: { type: "boolean" } } });

// What is wrong, the file, the function, and the code before and after
const steps = "jpeg-steps.h", inReader = [
    ["no part of a macroblock gets changes", "vp8/tokens.h", "read_quickly", "*parts = parts_of(*found, spread);", "*parts = 0;"],
    ["a macroblock isn't read", "vp8/decoder.c", "read_levels", "	const Bools start = *b;\n", "	const Bools start = *b;\n	if (x >= 0)\n		return 0;\n"],
    ["changes stay when a macroblock is read again", "vp8/decoder.c", "read_levels", "			memset(&d->changes, 0, sizeof(d->changes));\n", ""],
    ["the range stays when a macroblock is read again", "vp8/decoder.c", "read_levels", "			b->range = start.range;\n", ""],
    ["the bits stay when a macroblock is read again", "vp8/decoder.c", "read_levels", "			b->value = start.value;\n", ""],
    ["the place in the data stays when a macroblock is read again", "vp8/decoder.c", "read_levels", "			b->at = start.at;\n", ""],
    ["a skipped macroblock forgets the last block of first levels", "vp8/decoder.c", "next_macroblock", "above->full &= small;", "above->full = 0;"],
    ["a skipped macroblock keeps its neighbour on the left", "vp8/decoder.c", "next_macroblock", "		d->left.full &= small;\n", ""],
    ["blocks of colors keep their changes", "vp8/decoder.c", "draw", "draw_colors(b, c, parts >> 1,", "draw_colors(b, c, parts & 1,"],
    ["the row begins with the neighbour of the last one", "vp8/decoder.c", "set_outside", "	memset(&d->left, 0, sizeof(d->left));\n", ""],
    ["no row can be read", "vp8/decoder.c", "vp8_more", "	*part = b;\n", "	return 0;\n	*part = b;\n"],
    ["a partition begins again in each row", "vp8/decoder.c", "vp8_more", "	*part = b;\n", ""],
    ["the first partition has all rows", "vp8/decoder.c", "vp8_more", "&d->parts[d->next & d->last_part], b", "&d->parts[0], b"],
    ["a block has the steps of another kind", "vp8/tokens.h", "read_quickly", "wasm_i16x8_splat(steps[kind][1])", "wasm_i16x8_splat(steps[WITHOUT_FIRST][1])"],
    ["a block stays if only its first level is there", "vp8/tokens.h", "read_quickly", "(kept || (first && *block))", "kept"],
    ["colors have the steps of brightness", "vp8/decoder.c", "transform", "colors, steps[COLOR]", "colors, steps[COMPLETE]"],
    ["all segments have the same steps", "vp8/decoder.c", "read_levels", "*const steps = d->steps[KNOWN_SEGMENT(segment)];", "*const steps = d->steps[0];"],
    ["the modes are those of the first macroblock", "vp8/decoder.c", "next_macroblock", "const Modes m = above->next;", "const Modes m = d->above[0].next;"],
    ["the segment is ignored", "vp8/decoder.c", "next_macroblock", "segment = m.segment & 3;", "segment = 0;"],
    ["the last macroblock of a row is missing", "vp8/decoder.c", "vp8_more", "		if (!next_macroblock(d, &b, x))", "		if (x < d->across - 1 && !next_macroblock(d, &b, x))"],
    ["a value of the JPEG lanes is one place too far", steps, "copy_steps", "(i) + passed : -1)\n", "(i) + passed + 1 : -1)\n"],
    ["a lookup passes one coefficient too many", steps, "copy_steps", "passed_by(e, wide) + passed > MOST_PASSED ||", "passed_by(e, wide) + passed > MOST_PASSED + 1 ||"],
    ["values which have no room are lost", steps, "copy_steps", "wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :", "0 ? add :"],
    ["a value with 8 bits is taken for one with 7", steps, "code_entries", "size > 7 || run >= SHOWN", "size > 8 || run >= SHOWN"],
    ["a block goes on behind its end", steps, "code_entries", "NEXT_BLOCK - KIND, wide), wide);\n\t\treturn (Most) { 0, 0 };", "-KIND, wide), wide);\n\t\treturn (Most) { 0, 0 };"],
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
// The same with the module of Lean that has to refuse it
const program = "proofs/memory/vp8.h", modes = "proofs/memory/vp8-modes.h", header = "proofs/memory/vp8-header.h", inProgram = [
    ["two places have each other's probabilities", program, "Spec.Vp8Same", "vp8_says_bands[16] = { 0, 1, 2, 3, 6, 4, 5,", "vp8_says_bands[16] = { 0, 1, 2, 3, 6, 5, 4,"],
    ["a level of 2 counts like 1 for the next one", program, "Spec.Vp8Same", "said_size.least > 1 ? 2 : 1", "said_size.least > 2 ? 2 : 1"],
    ["a block can end behind a zero", program, "Spec.Vp8Same", "said.status = context ? VP8_COMPLETE : VP8_WRONG;", "said.status = VP8_COMPLETE;"],
    ["the sign is the wrong way around", program, "Spec.Vp8Same", "one ? -said_size.least : said_size.least", "one ? said_size.least : -said_size.least"],
    ["one probability of large levels is wrong", program, "Spec.Vp8Same", "254, 254, 243, 230, 196, 177, 153", "254, 254, 243, 230, 196, 177, 154"],
    ["the blocks above are the wrong ones", program, "Spec.Vp8SameRows", "((full) >> 24 & 0x154)", "((full) >> 22 & 0x154)"],
    ["the macroblock on the left has no block of first levels", program, "Spec.Vp8SameRows", "#define VP8_LEFT(full) (((full) & 1) + ", "#define VP8_LEFT(full) ("],
    ["the last block of first levels is forgotten", program, "Spec.Vp8SameRows", "((large) ? (full) : ((before) & 1) | ((full) & ~1ull))", "(full)"],
    ["the levels above are those of the column before", program, "Spec.Vp8SameRows", "	if (x == any_column)\n		said_rows.above", "	if (x == any_column + 1)\n		said_rows.above"],
    ["the contexts ignore the left side", program, "Spec.Vp8SameRows", "	said_rows.outside = above + left;", "	said_rows.outside = above;"],
    ["the fourth bool of a small mode is the wrong way around", modes, "Spec.Vp8SameSmall", ".question = one ? 6 : 4", ".question = one ? 4 : 6"],
    ["the modes above and on the left are exchanged", modes, "Spec.Vp8SameModes", "[vp8_square_above()][vp8_square_left()]", "[vp8_square_left()][vp8_square_above()]"],
    ["a large mode has the wrong next bool", modes, "Spec.Vp8SameModes", "one ? VP8_H_OR_TM : VP8_DC_OR_V", "one ? VP8_DC_OR_V : VP8_H_OR_TM"],
    ["the modes below a macroblock are those on its right", modes, "Spec.Vp8SameModeRows", "VP8_COPY_EDGE(said_row.top, said_squares.up)", "VP8_COPY_EDGE(said_row.top, said_squares.side)"],
    ["a macroblock begins with the modes of the one before", modes, "Spec.Vp8SameModeRows", "	said_squares.count = 0;\n", "	said_squares.count = 1;\n"],
    ["a map without a number has the probability 0", header, "Spec.Vp8SameSegments", "said_probs.segment[2] = 255;", "said_probs.segment[2] = 0;"],
    ["the levels of segments have 7 bits", header, "Spec.Vp8SameSegments", "q == SEG_LEVEL ? 6 :", "q == SEG_LEVEL ? 7 :"],
    ["the level of a segment is always added to that of the picture", header, "Spec.Vp8SameSettings", "said_segments.level[VP8_FILTER_INDEX / 2] + (said_segments.absolute ? 0 : level)", "said_segments.level[VP8_FILTER_INDEX / 2] + level"],
    ["an edge is rough from 16", header, "Spec.Vp8SameSettings", "(level) >= 15 ? 2", "(level) >= 16 ? 2"],
    ["the mean color has steps up to 127", header, "Spec.Vp8SameSettings", "said_quant.changes[3], 117)", "said_quant.changes[3], 127)"],
    ["the usual probabilities are those of the next context", header, "Spec.Vp8SameChances", "said_chances.row / 3 % 8][said_chances.row % 3]", "said_chances.row / 3 % 8][(said_chances.row + 1) % 3]"],
    ["the size of a partition begins with its highest byte", header, "Spec.Vp8SameHeader", "data[at] + 256 * data[at + 1] + 65536 * data[at + 2]", "data[at + 2] + 256 * data[at + 1] + 65536 * data[at]"],
    ["the last partition can be empty", header, "Spec.Vp8SameHeader", "if (i == said_parts.last && !n)", "if (i == said_parts.last + 1 && !n)"],
    ["a hidden frame is accepted", header, "Spec.Vp8SameHeader", "((p)[0] & 25) != 16", "((p)[0] & 9) != 0"],
];
const mistakes = (lean ? inProgram : inReader).filter(([what]) => !words.length || words.some(w => what.includes(w)));

/** Whether prove.mjs accepts all of these functions, or refuses the first one and why, or else everything that it says. A program that doesn't
    compile, a crash or too little time say nothing about the promise. */
function promises(folder, names, ...more) {
    const [name] = names;
    const { stdout, stderr, status } = spawnSync("node", [join(folder, "native/proofs/memory/prove.mjs"), "--lines", "8", "--limit", "900", ...more, ...names],
        { encoding: "utf8", env: { ...process.env, BUILD_DIR: build } }), all = stdout + stderr;
    const [, reasons] = all.match(new RegExp(`FAILED ${name} \\([^)]*\\)[^\\n]*\\n((?:    .*\\n)*)`)) ?? [];
    return { accepted: !status && names.every(n => all.includes(`proven ${n} (`)), refused: status && reasons && / this gives\(\)|this needs\(\)|this (?:keeps|promise)|Check ensures clause of contract|:\d+: /.test(reasons) && !/error:|takes more than|Invariant check failed/.test(reasons), reasons: reasons ?? all.slice(-1500) };
}

/** The same with Lean. The mistake has to be in a proof, and not in the translation. */
function definitions(folder, names) {
    const [name] = names;
    execFileSync("node", [join(folder, "native/proofs/memory/lean.mjs"), "--write"]);
    const { stdout, stderr, status } = spawnSync("lake", ["build", ...names], { cwd: join(folder, "native/proofs"), encoding: "utf8" }), all = stdout + stderr;
    const errors = all.split("\n").filter(l => l.startsWith("error: Spec/"));
    return { accepted: !status, refused: status && errors.length && errors.every(l => l.startsWith(`error: ${name.replace(".", "/")}.lean`)), reasons: errors.length ? errors.slice(0, 3).join("\n") : all.slice(-1500) };
}

/** What the check says about a copy of the sources, maybe with a mistake */
function checked(names, [what, file, , from, to] = ["no mistake"]) {
    const folder = mkdtempSync(join(build, "planted-")), begin = Date.now();
    try {
        cpSync(native, join(folder, "native"), { recursive: true, filter: f => !f.includes("node_modules") });
        if (file) {
            const code = readFileSync(join(native, file), "utf8");
            if (code.split(from).length !== 2) throw new Error(`${file} has to have this once: ${from}`);
            writeFileSync(join(folder, "native", file), code.replace(from, () => to));
        }
        // What Lean has proven already stays valid in the copy.
        const lake = join(build, "lake");
        if (lean && existsSync(lake)) cpSync(lake, join(folder, "build/native/lake"), { recursive: true, preserveTimestamps: true });
        const { accepted, refused, reasons } = lean ? definitions(folder, names) : promises(folder, names, ...file ? [] : ["--again"]);
        const right = file ? refused : accepted, answer = file ? "refused" : "accepted";
        console.log(`${right ? answer : `NOT ${answer.toUpperCase()}`}: ${what} (${names.join(", ")}, ${Math.round((Date.now() - begin) / 1000)} s)${accepted && right ? "" : `\n${reasons.trimEnd()}`}`);
        return right;
    } finally {
        rmSync(folder, { recursive: true, force: true });
    }
}

const [part, parts] = shard.split("/").map(Number), chosen = mistakes.filter((_, i) => i % parts === part - 1);
if (!chosen.length) throw new Error("There is no such mistake.");
mkdirSync(build, { recursive: true });
const right = checked([...new Set(chosen.map(([, , name]) => name))]);
process.exitCode = right && chosen.map(mistake => checked([mistake[2]], mistake)).every(Boolean) ? 0 : 1;

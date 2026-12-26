// Exercise the functional promises against deliberately wrong writers.
// Only edit a private copy. A timeout, a failing compiler, or a memory
// check does not count as detecting the wrong symbol or bit.
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";

const native = resolve(import.meta.dirname, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native"));
const wrongValue = /keeps\(\) isn't true after a pass|gives\(\) isn't true at the end/;
const wrongCall = name => new RegExp(`${name}\\(\\) is called, but this needs\\(\\) isn't true then`);
const tests = [
    ["make_byte_codes", "vp8l-writer.c", "number_codes(symbols, n, lengths, WIDEST, counts, codes, LITERALS",
        "number_codes(symbols, n, (const uint8_t *) symbols, WIDEST, counts, codes, LITERALS", /number the table of the caller/],
    ["make_length_codes", "vp8l-writer.c", "number_codes(symbols, n, lengths, 7, counts, codes, 32",
        "number_codes(symbols, n - 1, lengths, 7, counts, codes, 32", /number the table of the caller/],
    ["codes_from", "deflate-blocks.c", "next[lengths[i] % (LIMIT + 1) + 1]++",
        "next[lengths[0] % (LIMIT + 1) + 1]++", wrongValue],
    ["number_codes", "jpeg-writer.c", "entries[c->symbol[at++]] = code++ << 8 | length",
        "entries[c->symbol[at++]] = code++ << 9 | length", wrongValue],
    ["order_codes", "alpha-mask.c", "code[i] = turned", "code[0] = turned", wrongValue],
    ["deflate_adds", "deflate-blocks.c", "b->size = to - b->packed;",
        "b->size = (to - b->packed) & ~1u;", wrongValue],
    ["deflate_appends", "deflate-blocks.c", "ADD_CODE(*bits, *count, code);",
        "ADD_CODE(*bits, *count, code ^ (1ull << 63));", wrongValue],
    ["make_pairs", "deflate-blocks.c", "(codes[first] >> (code & 63) | code) + lengths[first]",
        "(codes[first ^ 1] >> (code & 63) | code) + lengths[first]", wrongValue],
    ["write_pairs", "deflate-blocks.c", "wasm_i16x8_shl(wasm_v128_and(v, low), 3)",
        "wasm_i16x8_shl(wasm_v128_and(v, low), 4)", /use the four pairs of the original eight literals in order/],
    // the code of the third literal is missing
    ["deflate_four", "deflate-blocks.c", "all = all >> (code3 & 63) | code3;", "all = all >> (code3 & 63);", wrongValue],
    ["deflate_few", "deflate-blocks.c", "case 2: to = append_code(to, LITERAL(literals, *from++), bits, count);",
        "case 2: to = append_code(to, LITERAL(literals, *from++) ^ (1ull << 63), bits, count);", wrongValue],
    // the last two pairs come first
    ["deflate_pairs", "deflate-blocks.c", "first >> (length2 & 63) | second", "second >> (length1 & 63) | first", wrongValue],
    // a code of nine bits with room for eight
    ["deflate_pixel", "deflate-blocks.c", "used += b < 144 ? 8 : 9;", "used += 8;", wrongValue],
    ["deflate_match", "deflate-blocks.c", "c->lengths[s->length]);\n", "c->lengths[s->length ^ 1]);\n", wrongValue],
    ["jpeg_four", "jpeg-writer.c", "rotate_left(a, size_b) | b, size_a + size_b", "rotate_left(b, size_a) | a, size_a + size_b", wrongValue],
    // values with bits above their length, or without room
    ["write_token_code", "vp8l-writer.h", "#define PUT_ZERO(b) put(b, 1, 4)", "#define PUT_ZERO(b) put(b, 2, 1); put(b, 0, 7)", /put\(\) gets clean bits/],
    ["put_lengths", "alpha-mask.c", "append_bits(b, last - 3, 4)", "append_bits(b, last - 3, 3)", wrongCall("append_bits")],
    ["mask_fits", "alpha-mask.h", "(160 + ", "(128 + ", wrongValue],
    ["write_trees", "deflate-blocks.c", "(h->listed - 4) << 10, 14)", "(h->listed - 4) << 10, 13)", wrongCall("add_bits")],
    // a part of a block that starts with another match, has a distance without a code, or one that is too large
    ["write_sequences", "deflate-blocks.c", "Progress p = { b->first_literal, b->first,", "Progress p = { b->first_literal, 0,", wrongCall("write_some")],
    ["write_part", "deflate-parts.c", "b->first = start->sequence;", "b->first = 0;", wrongCall("write_block")],
    ["add_piece", "deflate-parts.c", "p->start = p->end;", "", wrongValue],
    ["next_piece", "deflate-parts.c", "u->distances[s.distance % (DISTANCES + 2)]++;", "u->distances[s.length % (DISTANCES + 2)]++;", wrongValue],
    ["sum_of_uses", "deflate-parts.c", "sum.distances[i] = a->distances[i] + b->distances[i];", "sum.distances[i] = a->distances[i];", wrongValue],
    ["put_step", "deflate.c", "(s.distance - 1) % HISTORY + 1", "s.distance", wrongCall("add_match")],
    ["add_match", "deflate.c", "x < 2 ? 0 : top << 2 }", "x < 2 ? 0 : top << 1 }", wrongValue],
    ["mask_appends", "alpha-mask.c", "b->out[b->size++] = b->bits;",
        "b->out[b->size++] = b->bits >> 1;", wrongValue],
    ["jpeg_appends", "jpeg-writer.c", "return p - (all >> 3);", "return p - (all >> 4);", wrongValue],
    ["webp_puts", "vp8l-writer.h", "b->bits |= x << b->used;",
        "b->bits |= x << ((b->used + 1) & 63);", wrongValue],
    ["webp_spills", "vp8l-writer.h", "b->out += b->used / 8;", "b->out += b->used / 16;", wrongValue],
    ["add_reversed", "jpeg-writer.c", "if (found)\n\t\t\tp[to++] = 0;",
        "if (found)\n\t\t\tp[to++] = 1;", wrongValue],
    ["add_bytes", "jpeg-writer.c", "ESCAPE_MORE(out, bytes, n)", "ESCAPE_MORE(out, bytes, n - 1)",
        /use the rest of the original bytes/],
    ["end_bits", "jpeg-writer.c", "w->bits >> 56 | 255 >> w->count",
        "w->bits >> 56 | 127 >> w->count", /fill the last byte with ones/],
    ["write_mask", "alpha-mask.c", "FINISH_MASK(b, 0, 7, 0)", "FINISH_MASK(b, 0, 6, 0)",
        /seven zero bits end the mask/],
    ["deflate_end", "deflate.c", "FINISH_ALIGN(&d->block.bits, 0,", "FINISH_ALIGN(&d->block.bits, 1,",
        /align the final deflate block with zeros/],
];
// Mutate the witness as well. The postcondition at the boundary must
// detect the omission even after the numbered loops have finished.
const coverage = [
    ["block_runs", "deflate-blocks.c", "return r->bad == b->count && r->sum[b->count] + b->run == b->literal_count;",
        "return r->sum[b->count] + b->run <= b->literal_count;", wrongValue],
    ["webp_lengths", "vp8l-writer.c", "if (r->histogram[j] != counts[j])",
        "if (counts[j] && r->histogram[j] != counts[j])", wrongValue],
    ["make_token_codes", "vp8l-writer.c", "codes, SYMBOLS NUMBER_FROM(WIDEST, SYMBOLS));",
        "codes, SYMBOLS NUMBER_FROM(WIDEST, SYMBOLS)); watch->seen = 0;", wrongValue],
    ["number_codes", "jpeg-writer.c", "number_next_row(watch);\n\t\t)\n\t}",
        "number_next_row(watch);\n\t\t)\n\t}\n\twatch->seen = 0;", wrongValue],
    ["codes_from", "deflate-blocks.c", "watch->index++;\n\t\t)\n\t}",
        "watch->index++;\n\t\t)\n\t}\n\tif (writer_symbol >= 0 && writer_symbol < count) codes[writer_symbol] = watch->word = 0;", wrongValue],
];
const names = process.argv.slice(2);
const checkCoverage = names[0] === "--coverage";
if (checkCoverage) names.shift();
const cases = checkCoverage ? coverage : tests;
const chosen = cases.filter(([name]) => !names.length || names.includes(name));
if (!chosen.length || names.some(n => !chosen.some(([name]) => name === n))) throw new Error("unknown proof");

mkdirSync(build, { recursive: true });
const temp = mkdtempSync(join(build, "check-writers-")), copy = join(temp, "native");
function prove() {
    const command = [join(copy, "proofs/memory/prove.mjs"), "--jobs", process.env.JOBS ?? "1",
        "--again", "--limit", "360", "--memory", process.env.MEMORY ?? "5", ...chosen.map(([name]) => name)];
    const result = spawnSync(process.execPath, command, {
        encoding: "utf8", cwd: temp, env: { ...process.env, BUILD_DIR: build, GITHUB_ACTIONS: "" },
    });
    if (result.error) throw result.error;
    return { status: result.status, log: result.stdout + result.stderr };
}
try {
    cpSync(native, copy, { recursive: true, filter: f => !["test", ".lake"].includes(basename(f)) });
    const before = prove();
    if (before.status !== 0) throw new Error("original writer failed\n" + before.log.slice(-3000));
    for (const [, file, from, to] of chosen) {
        const path = join(copy, file), source = readFileSync(path, "utf8");
        if (source.split(from).length !== 2) throw new Error(`expected one occurrence of ${from} in ${file}`);
        writeFileSync(path, source.replace(from, to));
    }
    const after = prove();
    for (const [name, file, , , expected] of chosen) {
        const unit = file.replace(/\.h$/, ".c");
        const problem = after.log.split(/^(?=FAILED |proven )/m).find(p => p.startsWith(`FAILED ${name} (${unit})`));
        if (after.status !== 1 || !problem || !expected.test(problem) || !problem.includes("--trace"))
            throw new Error(`the proof did not reject the change in ${name}\n` + (problem ?? after.log).slice(-3000));
        console.log(`rejected the change in ${name}: ${problem.match(expected)[0]}`);
    }
} finally {
    rmSync(temp, { recursive: true, force: true });
}
if (!checkCoverage && !names.length) {
    const extra = spawnSync(process.execPath, [import.meta.filename, "--coverage"], { stdio: "inherit" });
    if (extra.error) throw extra.error;
    if (extra.status !== 0) process.exitCode = 1;
}

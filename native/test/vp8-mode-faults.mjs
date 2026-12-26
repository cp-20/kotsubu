// Show that the VP8 promises refuse wrong arguments, decoder states and answers.
// Run this like proofs/memory/prove.mjs, with --jobs, --memory, --limit or --shard 1/4. With --places, it
// only looks whether each mistake is in its function, which takes no time.
// Each change is in a temporary copy and has to fail at the promised result, an
// invariant, an argument of a call, or a particular check of the second program.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({ allowPositionals: true, options: {
    jobs: { type: "string" }, memory: { type: "string", default: "6" }, limit: { type: "string", default: "900" },
    shard: { type: "string", default: "1/1" }, places: { type: "boolean" },
} });
const [part, count] = values.shard.split("/").map(Number);
assert.match(values.shard, /^[1-9]\d*\/[1-9]\d*$/);
assert.ok(part <= count);
const gives = "this gives() isn't true", keeps = "keeps() isn't true", number = "the right kind and size of number";
const needs = name => name + "() is called, but this needs() isn't true";
const faults = [
    ["vp8_start_partition", "*b = start_bools(data, at, end);", "*b = start_bools(data, at, end); b->missing = 0;", gives, "modes.c"],
    ["vp8_checked_decision", "b->missing |= !(b->value << 8);\n\treturn any_bool(b, chance);",
        "b->missing |= !(b->value << 8);\n\treturn any_bool(b, chance ^ 1);", "one fill and one decision with this probability", "bools.h", "checked_bool"],
    ["next_bool", "return VP8_CHECKED(b, chance);", "return VP8_CHECKED(b, chance ^ 1);", gives, "bools.h"],
    ["next_bits", "2 * value + next_bool(b, 128)", "2 * value + next_bool(b, 129)", number, "bools.h"],
    ["next_signed", "return negative ? -value : value;", "return negative ? value : -value;", gives, "bools.h"],
    ["next_small_mode", "!NEXT(7) ? DOWN_LEFT", "!NEXT(6) ? DOWN_LEFT", number],
    ["read_small_modes", "vp8_mode_probs[up[x] & 15][side[y] & 15]", "vp8_mode_probs[side[y] & 15][up[x] & 15]", needs("next_small_mode")],
    ["small_modes_surely", "ZERO(CHANCE_OF(7), DONE(7))", "ZERO(CHANCE_OF(6), DONE(7))", number],
    ["next_modes", "NEXT(d->segment_chances[2])", "NEXT(d->segment_chances[1])", number],
    ["mode_column", "next_modes(d, b, n->modes, side,", "next_modes(d, b, side, n->modes,", needs("next_modes")],
    ["read_modes", "d->modes.missing = b.missing;", "d->modes.missing = 1;", gives],
    ["first_part", "version > 3 || !shown", "version > 4 || !shown", gives],
    ["read_segments", "VP8_SEG_ITEM(next_signed(b, 7))", "VP8_SEG_ITEM(next_signed(b, 6))", number],
    ["smoothing_of", "2 * level + interior + 4", "2 * level + interior + 3", gives, "smooth.h"],
    ["read_smoothing", "base + changes[4], most", "base + changes[5], most", gives],
    ["read_steps", "at + changes[3], 117", "at + changes[3], 118", gives],
    ["read_changes", "next_bits(b, 8) : usual[i]", "next_bits(b, 8) : usual[0]", keeps],
    ["keep_usual", "b->value >> 56 > last)", "b->value >> 56 > last + 1)", "this probability stays"],
    ["keep_usual", "if (last < 127 ||", "if (last < 126 ||", "the reader is behind all of these decisions"],
    ["keep_usual", "memcpy(chances, usual, 11);", "memcpy(chances, usual, 10);", gives],
    ["read_chances", "vp8_update_probs[kind][band][context]", "vp8_update_probs[kind][band][0]", needs("read_changes")],
    ["open_parts", "start_bools(data, at, at + part)", "start_bools(data, at, at)", keeps],
    ["read_header", "d->has_skips ? next_bits(b, 8)", "d->has_skips ? next_bits(b, 7)", number],
    ["open_picture", "first_part(data, size, w, h)", "first_part(size <= sizeof(*d) ? (const uint8_t *) d : data, size, w, h)", needs("first_part")],
    ["open_picture", "first_part(data, size, w, h)", "first_part(data, size - (size != 0), w, h)", needs("first_part")],
    ["open_picture", "first_part(data, size, w, h)", "first_part(data, size, h, w)", needs("first_part")],
    ["open_picture", "start_bools(data, 10, 10 + first)", "start_bools(data, 9, 10 + first)", "the first partition starts after the tag"],
    ["open_picture", "MAKE(&d->tables[i], d->chances[i],", "MAKE(&d->tables[i], d->chances[0],", "one table for each kind"],
    ["read_chances", "vp8_token_probs[kind][band][context]", "vp8_token_probs[kind][0][context]", needs("read_changes")],
    ["read_modes", "d->modes.range = b.range;", "d->modes.range = 255;", gives],
    ["next_modes", "NEXT(d->skip_chance)", "NEXT(d->skip_chance ^ 1)", number],
    ["small_modes_surely", "ZERO(p[8], DONE(8))", "ZERO(p[8], DONE(9))", keeps],
    ["small_modes_surely", "add_bits(b);\n\t\t\t\tvalue = b->value;", "value = b->value;", needs("mode_zero")],
    ["next_modes", "NEXT(183) ? MODE_TM", "NEXT(182) ? MODE_TM", number],
    ["read_steps", "next_bits(b, 7);", "next_bits(b, 6);", number],
    ["mode_zero", "(*range - 1) * (uint32_t) chance >> 8", "(*range - 1) * (uint32_t) (chance ^ 1) >> 8", gives],
    ["next_modes", "b->end - b->at >= ENOUGH_FOR_MODES", "b->end - b->at >= ENOUGH_FOR_MODES - 1", needs("small_modes_surely")],
    ["get_memory", "if (d->bytes < FEW_BYTES)\n\t\treturn 1;", "if (d->bytes < FEW_BYTES)\n\t\treturn 0;", gives],
    ["read_header", "if (!open_parts(d))", "if (open_parts(d))", gives],
    ["open_parts", "const uint8_t *const s = data + sizes + 3 * i;", "const uint8_t *const s = data + sizes;", keeps],
    ["open_picture", "d->kept = ((kept < h ? kept : h) + 15) / 16;", "d->kept = (h + 15) / 16;", gives],
    ["start_border", "memset(&d->above[x].samples, 127, sizeof(d->above[x].samples));", "d->above[x].modes[1] = 1;", gives],
].map(([name, from, to, failure, file = "decoder.c", inside = name]) => ({ name, from, to, failure, file, inside }));

// If a function is divided, its mistakes have to move with the code. `inside` is one that it calls, if that has no promise.
for (const { from, file, inside } of faults) {
    const source = readFileSync(join(import.meta.dirname, "../vp8", file), "utf8"), start = source.search(new RegExp(`^${inside}\\(`, "m")), body = source.slice(start, source.indexOf("\n}\n", start));
    assert.ok(start >= 0 && body.includes(from), `${from.replace(/\s+/g, " ")} isn't in ${inside}() of ${file}`);
}
if (values.places) process.exit(0);

const selected = faults.filter(f => !positionals.length || positionals.includes(f.name)).filter((_, i) => i % count === part - 1);
for (const name of positionals) assert.ok(faults.some(f => f.name === name), "no mutation for " + name);
assert.ok(selected.length, "no mutations in this shard");
const native = resolve(import.meta.dirname, ".."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native"));
const temp = mkdtempSync(join(tmpdir(), "kotsubu-")), copy = join(temp, "native"), work = join(temp, "build");
const args = ["jobs", "memory", "limit"].flatMap(k => values[k] ? ["--" + k, values[k]] : []);

function prove(names, status, ...more) {
    const script = join(copy, "proofs/memory/prove.mjs");
    const result = spawnSync(process.execPath, [script, ...args, "--also", join(build, "memory"), ...more, ...names], {
        cwd: temp, env: { ...process.env, BUILD_DIR: work }, encoding: "utf8", maxBuffer: 1 << 24,
    });
    if (result.error) throw result.error;
    assert.equal(result.status, status, result.stdout + result.stderr);
    return result.stdout;
}

try {
    cpSync(native, copy, { recursive: true, filter: file => ![".lake", "node_modules"].includes(basename(file)) });
    mkdirSync(work);
    for (const name of ["avif", "font"]) symlinkSync(join(build, name), join(work, name), "dir");
    const names = [...new Set(selected.map(f => f.name))];
    // Without a mistake, the same run has to prove them. Otherwise it could refuse everything.
    const clean = prove(names, 0, "--again");
    const titles = new Map();
    for (const name of names) {
        // The memory prover checks a shared promise once, in the first proof unit with that promise.
        const title = ["modes", "levels"].map(unit => name + " (vp8/" + unit + ".c)").find(t => clean.includes("proven " + t + ":"));
        assert.ok(title, clean);
        titles.set(name, title);
    }

    // A promise replaces a callee in the caller's proof. Only change bodies, at most
    // once per function per run, and leave all promises and the second program alone.
    while (selected.length) {
        const changed = new Map(), pending = new Map();
        for (const fault of selected) {
            const { name, from, to, file } = fault;
            if (pending.has(name)) continue;
            const path = join(copy, "vp8", file), source = readFileSync(path, "utf8");
            assert.equal(source.split(from).length, 2, "not unique in " + file + " – " + from);
            assert.notEqual(from, to);
            if (!changed.has(path)) changed.set(path, source);
            writeFileSync(path, source.replace(from, to));
            pending.set(name, fault);
        }
        const output = prove([...pending.keys()], 1);
        for (const [path, source] of changed) writeFileSync(path, source);
        for (const { name, to, failure } of pending.values()) {
            const block = output.split("FAILED " + titles.get(name) + " (")[1]?.split(/\n(?=\S)/)[0];
            assert.ok(block?.includes(failure) && block.includes("--trace "), output);
            console.log(name + " refuses " + to.replace(/\s+/g, " "));
        }
        for (const fault of pending.values()) selected.splice(selected.indexOf(fault), 1);
    }
} finally {
    rmSync(temp, { force: true, recursive: true });
}

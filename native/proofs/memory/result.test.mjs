import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { layout, reader } from "./result.mjs";
import mistakes from "./planted/pieces.mjs";

const text = path => readFileSync(join(import.meta.dirname, "../../..", path), "utf8");
const core = text("src/engine/core.mjs"), codec = text("native/complete/codec.c"), output = text("native/output.h");

test("the word layout is that of the C structs in wasm32", () => {
    layout(codec, output);
    assert.throws(() => layout(codec.replace("int status;", "int unused, status;"), output), /fields of Result/);
    assert.throws(() => layout(codec, output.replace("*first, *last", "*last, *first")), /fields of Result/);
    assert.throws(() => layout(codec, output.replace("struct Piece *next;", "struct Piece *previous, *next;")), /fields of Result/);
});

test("the consumer reads the words, links and lengths that the proof uses", () => {
    const right = reader(core);
    assert.equal(right, text("native/proofs/Spec/OutputRead.lean"));
    // These are the very same faulty programs that PieceList has to reject.
    for (const [from, to] of [
        ["first, , size", ", first, size"],
        ["first, , size", "first, size, "],
        ["let offset = 0;", "let offset = 1;"],
        ["h[piece] >>> 2", "h[piece] >>> 3"],
        ["length = h[piece + 2]", "length = h[piece + 1]"],
    ]) {
        const wrong = reader(core.replace(from, to));
        assert.notEqual(wrong, right);
        assert(mistakes.some(([, file, , old, changed]) =>
            file.endsWith("/OutputRead.lean") && right.replace(old, changed) === wrong), to);
    }
});

test("the result metadata comes from the words before the file", () => {
    const right = reader(core);
    for (const [a, b] of [
        ["width", "originalWidth"],
        ["height", "width"],
        ["originalHeight", "frames"],
        ["frames", "general"],
    ]) {
        const names = "status, width, height, originalWidth, originalHeight, frames, general";
        const changed = names.split(", ").map(n => n === a ? b : n === b ? a : n).join(", ");
        const other = reader(core.replace(names, changed));
        assert.notEqual(other, right);
        assert(mistakes.some(([, , proof, old, after]) =>
            proof === "Spec.OutputReport" && right.includes(old) && other.includes(after)));
    }
    assert.throws(() => reader(core.replace("status, width,", "status, short,")), /Unknown fields/);
    assert.throws(() => reader(core.replace('general ? "general"', 'general ? "fast"')), /Unknown operation/);
});

test("an unrecognized byte operation needs a new translation", () => {
    for (const changed of ["offset -= length;", "offset += length; data.fill(0);", "break;"])
        assert.throws(() => reader(core.replace("offset += length;", changed)), /Unknown operation/);
});

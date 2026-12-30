// Prints weights.h from the text of the AV1 specification
// (https://github.com/AOMediaCodec/av1-spec, version 1.0.0 with errata 1):
// node native/av1/weights.mjs FOLDER > native/av1/weights.h
import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";

const text = readFileSync(`${process.argv[2]}/10.additional.tables.md`, "utf8");
const start = /^Quantizer_Matrix\s*\[[^=;]*\]\s*=\s*{/m.exec(text).index;
const all = text.slice(text.indexOf("{", start), text.indexOf("}\n~~~", start)).replace(/\/\*[^]*?\*\//g, "").match(/\d+/g).map(Number);
const SETS = 30, ALL = 3344;
assert.equal(all.length, SETS * ALL);

// Where the weights for each size start, by the logarithms of both sides in 4 pixels
const starts = new Map();
let place = 0;
for (const [w, h] of [[0, 0], [1, 1], [2, 2], [3, 3], [0, 1], [1, 0], [1, 2], [2, 1], [2, 3], [3, 2], [0, 2], [2, 0], [1, 3], [3, 1]]) {
    starts.set(`${w} ${h}`, place);
    place += 16 << (w + h);
}
assert.equal(place, ALL);

const halves = [], firsts = [];
function put(difference) {
    assert(difference >= -128 && difference < 128);
    if (difference > -8 && difference < 8) halves.push(difference & 15);
    else halves.push(8, (difference >> 4) & 15, difference & 15);
}
/** How much a value differs from what the ones on the left and above it make likely */
const change = (at, x, y) => at(x, y) - (x && y ? at(x - 1, y) + at(x, y - 1) - at(x - 1, y - 1) : x ? at(x - 1, y) : y ? at(x, y - 1) : 0);

for (let set = 0; set < SETS; set++) {
    firsts.push(halves.length);
    const weight = (lw, lh, x, y) => all[set * ALL + starts.get(`${lw} ${lh}`) + (y << (lw + 2)) + x];
    const square = (x, y) => weight(3, 3, x, y);
    for (let y = 0; y < 32; y++)
        for (let x = 0; x < 32; x++) {
            assert.equal(square(x, y), square(y, x));
            if (x <= y) put(change((i, j) => square(i, j) - 32, x, y));
        }
    // The smaller squares have some of the rows and columns of the largest one.
    for (const l of [0, 1, 2])
        for (let y = 0; y < 4 << l; y++)
            for (let x = 0; x < 4 << l; x++) {
                const first = [3, 1, 0][l];
                assert.equal(weight(l, l, x, y), square((x << (3 - l)) + first, (y << (3 - l)) + first));
            }
    for (const [lw, lh] of [[0, 1], [1, 2], [2, 3], [0, 2], [1, 3]]) {
        const near = (x, y) => square((x << (3 - lw)) + (4 >> lw), y << (3 - lh));
        for (let y = 0; y < 4 << lh; y++)
            for (let x = 0; x < 4 << lw; x++) {
                assert.equal(weight(lw, lh, x, y), weight(lh, lw, y, x));
                put(change((i, j) => weight(lw, lh, i, j) - near(i, j), x, y));
            }
    }
}
function show(values) {
    let line = "\t";
    for (const value of values) {
        if (line.length + ` ${value},`.length > 126) {
            console.log(line);
            line = "\t";
        }
        line += line === "\t" ? `${value},` : ` ${value},`;
    }
    console.log(`${line}\n};`);
}

const bytes = [];
for (let i = 0; i < halves.length; i += 2) bytes.push((halves[i] << 4) | (halves[i + 1] ?? 0));
console.log(`/* Weights of the steps between coefficients, from section 10 of the AV1 specification, https://aomediacodec.github.io/av1-spec/.
 * unpack_weights() in coefficients.c reads them, and weights.mjs has made this file. */
#pragma once
#include <stdint.h>

/* Numbers from -7 to 7 take half a byte. 8 stands before others, which take a byte. For 15 levels, and in each for luma
 * and chroma, there are:
 * the lower half of a symmetric matrix for 32x32, minus 32; and matrices for 4x8, 8x16, 16x32, 4x16 and 8x32 pixels, minus a
 * number of the first one that is close to it. All of these are differences from what the numbers on the left and above
 * make likely. */
static const uint8_t packed_weights[${bytes.length}] = {`);
show(bytes);
console.log("/* The first half bytes of them */\nstatic const uint16_t weights_start[30] = {");
show(firsts);

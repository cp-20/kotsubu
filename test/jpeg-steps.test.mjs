// Steps of 16 bits in JPEG quantization tables. The fast transforms must send blocks
// which use them to the exact way, at all four reductions, for gray and color, 8 and
// 12 bits, progressive and extended sequential files.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert } from "kotsubu";
import { fixedFile, zigzag } from "../native/test/readers/writers/jpeg.mjs";
import { readPng } from "../native/test/readers/sources.mjs";
import { plainSamples } from "./properties/jpegs.mjs";

const stepsOf = [256, 32767, 32768, 65535];

// Levels of a block in rows, from a few [row-major index, value] pairs.
function block(entries) {
    const levels = Array(64).fill(0);
    for (const [at, value] of entries) levels[at] += value;
    return levels;
}
const inFileOrder = levels => zigzag.map(at => levels[at]);

// One 8 x 8 block for each component of a gray or 4:4:4 color picture.
function singleBlock(bits, color, levels, steps) {
    const factors = color ? [[1, 1], [1, 1], [1, 1]] : [[1, 1]];
    const parts = factors.map(([across, down], i) => ({ name: i + 1, across, down, table: 0, levels: [inFileOrder(levels)] }));
    return { picture: { w: 8, h: 8, bits, parts }, steps: [steps] };
}

// 8 x 8 blocks, all the same except that `blocks[y][x]` can differ.
function manyBlocks(blocks, steps, side) {
    const levels = blocks.flatMap(row => row.map(inFileOrder));
    return { picture: { w: side * 8, h: side * 8, bits: 8, parts: [{ name: 1, across: 1, down: 1, table: 0, levels }] }, steps: [steps] };
}

const scansOf = (process, color) => process === 1 ? (color ? [[[0, 1, 2], 0, 63, 0, 0]] : [[[0], 0, 63, 0, 0]])
    : color ? [[[0, 1, 2], 0, 0, 0, 0], [[0], 1, 63, 0, 0], [[1], 1, 63, 0, 0], [[2], 1, 63, 0, 0]]
        : [[[0], 0, 0, 0, 0], [[0], 1, 63, 0, 0]];
const fileOf = (picture, process, color) => fixedFile(picture, process, scansOf(process, color));

// The pixels of a row-major canvas of component samples (T.81 A.3.3, A.3.4 and T.871).
function pixelsOf(samples, bits, color) {
    const middle = 2 ** (bits - 1), scale = bits === 8 ? 1 : 255 / 4095, most = 2 ** bits - 1;
    const clamp = value => Math.min(255, Math.max(0, value));
    const round = value => clamp(Math.floor(value + 0.5));
    const level = sample => bits === 8 ? sample : Math.floor((255 * sample + (most >> 1)) / most);
    return samples.map(([y, cb, cr]) => {
        if (!color) {
            const v = level(y);
            return [v, v, v];
        }
        const light = y * scale, blue = (cb - middle) * scale, red = (cr - middle) * scale;
        return [round(light + 1.402 * red), round(light - 0.344136 * blue - 0.714136 * red), round(light + 1.772 * blue)];
    });
}

async function read(file, width, height) {
    const result = await convert(Buffer.from(file), { format: "png", width, height });
    const [frame] = readPng(Buffer.from(result.data));
    assert.equal(frame.w, width);
    assert.equal(frame.h, height);
    return frame.pixels;
}

// Each pixel within `tolerance` of the plain calculation.
function close(name, got, want, tolerance, width) {
    assert.equal(want.length, got.length / 4, `${name}: number of pixels`);
    want.forEach(([r, g, b], i) => {
        const have = [got[4 * i], got[4 * i + 1], got[4 * i + 2]];
        for (let c = 0; c < 3; c++)
            assert(Math.abs(have[c] - [r, g, b][c]) <= tolerance,
                `${name}: pixel (${i % width}, ${Math.floor(i / width)}) color ${c} is ${have[c]}, expected ${[r, g, b][c]}`);
    });
}

test("16-bit steps at all four reductions, gray and color, 8 and 12 bits", async () => {
    for (const process of [1, 2]) for (const bits of [8, 12]) for (const color of [false, true])
        for (const step of stepsOf) for (const level of [-2, -1, 1, 2]) for (const at of [0, 1, 63]) {
            const levels = block([[at, level]]), steps = Array(64).fill(step);
            const picture = singleBlock(bits, color, levels, steps);
            const file = fileOf(picture, process, color);
            for (const n of [8, 4, 2, 1]) {
                const y = plainSamples(levels, steps, n, bits);
                // Every component of a color file has the same levels.
                const want = pixelsOf(Array.from(y, v => [v, v, v]), bits, color);
                const got = await read(file, n, n);
                close(`step ${step}, level ${level} at ${at}, ${bits} bits, ${color ? "color" : "gray"}, process ${process}, ${n}/8`,
                    got, want, color ? 2 : 1, n);
            }
        }
});

test("a wide step between ordinary steps, and a wide block between ordinary ones", async () => {
    // One block: ordinary steps except at `at`, with an ordinary mean level so that
    // the samples aren't all black or white.
    for (const process of [1, 2]) for (const bits of [8, 12]) for (const step of stepsOf)
        for (const at of [0, 1, 8, 63]) for (const level of [-1, 1]) {
            const steps = Array.from({ length: 64 }, (_, k) => 1 + (k * 3 + 2) % 7);
            steps[at] = step;
            const levels = block(at ? [[0, 10], [at, level]] : [[0, 10 + level]]);
            const picture = singleBlock(bits, false, levels, steps);
            const file = fileOf(picture, process, false);
            for (const n of [8, 4, 2, 1]) {
                const y = plainSamples(levels, steps, n, bits);
                const want = pixelsOf(Array.from(y, v => [v, v, v]), bits, false);
                const got = await read(file, n, n);
                close(`mixed steps ${step} at ${at}, level ${level}, ${bits} bits, process ${process}, ${n}/8`,
                    got, want, 1, n);
            }
        }
    // Eight blocks across: block (3, 1) has the wide step, the others only their mean.
    for (const process of [1, 2]) for (const step of stepsOf) for (const at of [0, 1, 8]) for (const level of [-1, 1]) {
        const steps = Array.from({ length: 64 }, (_, k) => 1 + (k * 5 + 3) % 7);
        steps[at] = step;
        const side = 8, blocks = [];
        for (let y = 0; y < side; y++) for (let x = 0; x < side; x++)
            blocks.push(block(x === 3 && y === 1 ? (at ? [[0, 2], [at, level]] : [[0, 2 + level]]) : [[0, 2]]));
        const rows = Array.from({ length: side }, (_, y) => blocks.slice(side * y, side * (y + 1)));
        const file = fileOf(manyBlocks(rows, steps, side), process, false);
        for (const n of [8, 4, 2, 1]) {
            const w = side * n, samples = new Array(w * w);
            for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
                const one = plainSamples(rows[y][x], steps, n, 8);
                for (let j = 0; j < n; j++) for (let i = 0; i < n; i++)
                    samples[(y * n + j) * w + x * n + i] = [one[n * j + i], one[n * j + i], one[n * j + i]];
            }
            const got = await read(file, w, w);
            close(`wide block ${step} at ${at}, level ${level}, process ${process}, ${n}/8`,
                got, pixelsOf(samples, 8, false), 1, w);
        }
    }
});

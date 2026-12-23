// Convert small pictures of all sizes, with a version of the common module
// that stops at a wrong access or at undefined behavior. See compact.sh.
//
//   node module.mjs RASTER_MJS [LARGEST_SIDE]
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { animation, convert } from "../../src/engine/core.mjs";
import { flat, png } from "../../test/inputs.mjs";

const [file, most = 20] = process.argv.slice(2);
const { default: create } = await import(pathToFileURL(file));
const wasm = new WebAssembly.Module(readFileSync(file.replace(/mjs$/, "wasm")));
let report = [];
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        receive(instance, wasm);
        return instance.exports;
    },
    print: line => report.push(line),
    printErr: line => report.push(line),
});

let count = 0;
function run(name, work) {
    count++;
    try {
        report = [];
        const result = work();
        assert.equal(result.status ?? 0, 0);
        assert.deepEqual(report, []);
        return result;
    } catch (error) {
        console.error([name, ...report.slice(0, 40), error.stack].join("\n"));
        process.exit(1);
    }
}

/* ---- Stills ---- */

const all = { width: 0, height: 0 };
// The third one says whether to use as little memory as possible.
const targets = [["webp", 60], ["webp", 90], ["webp", 100], ["webp", 90, true], ["webp", 100, true],
    ["jpeg", 60], ["jpeg", 95], ["baseline-jpeg", 75], ["png", 90]];
const readers = { interlaced: "png", jpeg: "jpeg", progressive: "jpeg", rare: "jpeg", gif: "gif", webp: "webp",
    tiff: "tiff", tiffJpeg: "tiff", tiffWebp: "tiff" };
for (let w = 1; w <= most; w++) for (let h = 1; h <= most; h++) {
    for (const noise of [false, true]) for (const [format, quality, careful] of targets) {
        const name = `${w} × ${h}, noise: ${noise}, to ${format} ${quality}, careful: ${!!careful}`;
        const out = run(name, () => convert(v, png(w, h, noise), "png", { ...all, format, quality, careful }));
        const again = run(name + ", read it", () => convert(v, out.data, out.kind, { ...all, format: "png", quality: 90 }));
        assert.deepEqual([out.width, out.height, again.width, again.height], [w, h, w, h], name);
    }
    for (const [name, kind] of Object.entries(readers)) {
        const p = { width: 1 + w * h % w, height: 0, format: "webp", quality: 90 };
        run(`${name}, ${w} × ${h} to ${p.width}`, () => convert(v, flat[name](w, h), kind, p));
    }
}

/* ---- Animations ---- */

// Smooth in one direction, except for a square with other pixels
function picture(w, h, direction, square = 0) {
    const data = new Uint8Array(4 * w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        const value = direction ? 255 * y / h : 255 * x / w, other = x < square && y < square;
        data.set(other ? [x * 199, y * 121, x * y * 57, 255] : [value, 255 - value, 128, 255], 4 * (y * w + x));
    }
    return data;
}

function read(data, w, h, frames) {
    const at = v._malloc(32 + data.length), result = [];
    v.HEAPU8.set(data, at + 32);
    const handle = v._wp_open(at + 32, data.length, 0, 0, at);
    assert(handle);
    assert.deepEqual([...v.HEAPU32.subarray(at >>> 2, (at >>> 2) + 3)], [w, h, frames]);
    for (let i = 0; i < frames; i++) {
        const start = v._wp_next(handle, i, at + 16);
        assert(start);
        result.push({ data: v.HEAPU8.slice(start, start + 4 * w * h), ms: v.HEAPU32[(at >>> 2) + 4] });
    }
    v._wp_close(handle);
    v._free(at);
    return result;
}

// The largest ones are not queued. One of them needs all the memory for symbols.
for (const [w, h] of [[1, 1], [2, 3], [7, 5], [16, 16], [17, 33], [64, 48], [200, 150], [900, 600]]) {
    const [a, b] = [0, 1].map(direction => picture(w, h, direction));
    // With pauses, repeated pictures and small changes
    const pictures = [a, a, b, a, picture(w, h, 0, 9), b, b, picture(w, h, 1, 40), a, ...Array(12).fill([b, a]).flat()];
    const frames = w * h > 1e5 ? pictures.slice(0, 9) : pictures;
    for (const quality of [60, 90, 100]) for (const careful of [false, true]) {
        const name = `${frames.length} frames of ${w} × ${h}, quality ${quality}, careful: ${careful}`;
        let next = 0;
        const reader = { width: w, height: h, frames: frames.length, loops: 3, next: () => ({ data: frames[next], ms: 20 + next++ }) };
        const out = run(name, () => animation(v, reader, { ...all, format: "webp", quality, careful }));
        // Lossy frames have less resolution for colors.
        const difference = quality === 100 ? 0 : w * h < 1000 ? 255 : 30;
        read(out.data, w, h, frames.length).forEach(({ data, ms }, i) => {
            assert.equal(ms, 20 + i, name);
            const wrong = data.reduce((sum, value, k) => sum + Math.abs(value - frames[i][k]), 0) / data.length;
            assert(wrong <= difference, `${name}: frame ${i} differs by ${wrong}`);
        });
    }
}
console.log(`module: ${count} conversions without a wrong access`);

// JPEG files that are read while they come, with a version of the common module that stops at a wrong access or at undefined behavior: the result
// is the same as from all bytes at once, whatever the pieces are. Also for damaged files, and a file never changes what comes out of the next one.
// For this, bytes go as soon as nobody needs them any more:
//
//   EMCC_CFLAGS="-DCOMING_LEAST=700 -DLANES_WAIT=1500" SANITIZE=1 OUT_DIR=DIR bash native/compact.sh
//   node coming.mjs DIR/raster.mjs [COUNT] [SEED]
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
const [file, count = 400, seed = 1] = process.argv.slice(2);
process.env.SEED = seed;
const { convert } = await import("../../src/engine/core.mjs"), { jpeg } = await import("../../src/engine/arriving-jpeg.mjs"), { choices } = await import("../../src/engine/options.mjs");
const { bytes, changed, exif, fixedFile, fixedPicture, random, randomFile, segment } = await import("./readers/writers/jpeg.mjs");

const { default: create } = await import(pathToFileURL(file));
const wasm = new WebAssembly.Module(readFileSync(file.replace(/mjs$/, "wasm")));
let report = [];
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        receive(instance, wasm);
        return instance.exports;
    },
    onWriting() {}, print: line => report.push(line), printErr: line => report.push(line),
});
const { some, one, between, often } = random, kinds = { whole: 0, again: 0, errors: 0, left: 0 };

// Places where a piece ends right in front of, inside of or behind something special
const edges = data => { const all = []; for (let i = 0; i < data.length; i++) if (data[i] === 0xff) all.push(i, i + 1, i + 2); return all; };
function pieces(data, small) {
    const way = small ? 2 : some(5), ends = way === 0 ? edges(data) : [], out = [];
    for (let at = 0; at < data.length;) {
        let n = way === 1 ? 1 + some(3) : way === 2 ? 1 + some(300) : way === 3 ? between(200, 5000) : 1 + some(20000);
        if (way === 0) { const k = ends.find(end => end > at); ends.splice(0, ends.indexOf(k)); n = Math.min(k ? k - at : data.length, often(20) ? 70000 : Infinity) || 1; }
        // So small ones take too long for a large file.
        if (data.length > 20000 && way < 2) n = Math.max(n, often(90) ? between(1000, 3000) : 1);
        out.push(data.slice(at, at += n));
    }
    return out;
}
const same = (a, b) => { assert.equal(a.status ?? 0, b.status ?? 0); if (!a.status) assert.deepEqual({ ...a, data: Buffer.from(a.data).toString("base64") }, { ...b, data: Buffer.from(b.data).toString("base64") }); else assert.equal(!!a.half, !!b.half); };

/** Everything comes, unless it breaks off in the middle. */
function comes(data, p, told, small) {
    const list = pieces(data, small), machine = jpeg.start({ core: v }, p, { size: told ? data.length : 0, head: list[0] ?? data });
    if (!machine) return { again: new Uint8Array(0) };
    let given = 0;
    try {
        for (const piece of [...list, undefined]) {
            const result = machine.take(piece ?? new Uint8Array(0), !piece);
            given += piece?.length ?? 0;
            if (result?.again) assert.deepEqual(Buffer.from(result.again), data.subarray(0, given), "all bytes until now");
            if (result) return result;
            if (!some(2000)) { kinds.left++; return; }
        }
        assert.fail("It waits for more than everything.");
    } finally { machine.end(); }
}

function check(data, name, small) {
    const quality = between(1, 100), p = { width: some(4) ? between(1, 200) : 0, height: some(4) ? 0 : between(1, 200), format: one(["webp", "webp", "jpeg", "png", "avif", "auto"]), quality, ways: one([0, 1 << 4, 1 << 6]) };
    if (p.width && p.height && some(2)) p.place = [some(65537), some(65537)];
    report = [];
    try {
        const right = convert(v, data, "jpeg", p), found = comes(data, p, often(50), small);
        assert.deepEqual(report, []);
        if (!found) return;
        kinds[found.again ? "again" : found.status ? "errors" : "whole"]++;
        if (!found.again) same(found, right);
    } catch (error) {
        console.error([`${name}, ${data.length} bytes, ${JSON.stringify(p)}`, ...report.slice(0, 30), error.stack].join("\n").slice(0, 6000));
        process.exit(1);
    }
}

// Large enough for the lanes, with and without restart markers
const large = Array.from({ length: 5 }, (_, i) => {
    const factors = one([[[2, 2], [1, 1], [1, 1]], [[1, 1], [1, 1], [1, 1]], [[1, 1]]]), made = fixedPicture(factors, { w: between(400, 800), h: between(200, 500) });
    return fixedFile(made, some(2), [[factors.map((_, i) => i), 0, 63, 0, 0]], [0, 0, 1, 50, one([7, 64, 1000])][i]);
});
// Files with several scans, or with more than 8 bits, wait for all of their bytes.
const usually = make => { for (;;) { const made = make(), { want } = made; if (often(10) || (want.scans === 1 && want.bits === 8 && !want.progressive)) return made; } };
for (let i = 0; i < +count; i++) {
    const kind = some(4), side = () => between(1, one([20, 100, 300])), data = kind ? usually(() => randomFile(side(), side(), often(70))).file : one(large);
    const more = often(15) ? bytes(data.subarray(0, 2), exif(between(1, 8)), data.subarray(2)) : data;
    check(more, `file ${i}`);
    for (let k = some(4); k; k--) check(changed(more), `file ${i} with changes`);
    if (some(2)) check(more.subarray(0, between(3, more.length)), `file ${i} that ends early`);
    // Something wrong behind the picture. A height only counts right behind the scan, where the first of these isn't.
    if (!some(4)) { const end = more.lastIndexOf(Buffer.from([0xff, 0xd9])); check(bytes(more.subarray(0, end), segment(0xfe, random.noise(between(0, 3000))), segment(0xdc, [some(2), some(256)]), segment(0xfe, random.noise(some(2000))), one([segment(0xc5, [1]), more.subarray(end)])), `file ${i} with something wrong behind it`, true); }
    // Something behind the picture, and another height behind the scan
    if (!some(4)) check(Buffer.concat([more, Buffer.alloc(some(3000), some(256))]), `file ${i} with more behind it`);
    if (!some(4)) { const end = more.lastIndexOf(Buffer.from([0xff, 0xd9])); check(Buffer.concat([changed(more.subarray(0, end)), segment(0xdc, [some(2), some(256)]), more.subarray(end)]), `file ${i} with a height behind it`); }
}
console.log(`${count} files: ${kinds.whole} results, ${kinds.errors} errors, ${kinds.left} that broke off, ${kinds.again} in another way. All are like those from the whole file.`);
assert(kinds.whole > count / 3 && kinds.errors > 0);

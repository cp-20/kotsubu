import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import sharp from "sharp";
import { movesOf, reduced } from "./versus.mjs";

test("the number of frames, also of an animated PNG file", () => {
    const chunk = (type, data) => { const b = Buffer.alloc(12 + data.length); b.writeUInt32BE(data.length); b.write(type, 4, "latin1"); data.copy(b, 8); return b; };
    const png = (...chunks) => Buffer.concat([Buffer.alloc(8), chunk("IHDR", Buffer.alloc(13)), ...chunks, chunk("IDAT", Buffer.alloc(20)), chunk("IEND", Buffer.alloc(0))]);
    assert.deepEqual(movesOf(png(chunk("acTL", Buffer.from([0, 0, 0, 7, 0, 0, 0, 0]))), { format: "png" }), [7]);
    assert.deepEqual(movesOf(png(), { format: "png" }), [1, 0, undefined]);
    assert.deepEqual(movesOf(Buffer.alloc(0), { format: "gif", pages: 2, delay: [100, 50], loop: 0 }), [2, 150, 0]);
});

test("the reduction that both results are compared with reads all pixels of a JPEG file", async () => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-versus-")), path = join(folder, "a.jpg"), width = 1201, height = 805;
    try {
        const pixels = Uint8Array.from({ length: width * height * 3 }, (_, i) => (i * i >> 7 ^ i) & 255);
        writeFileSync(path, await sharp(pixels, { raw: { width, height, channels: 3 } }).jpeg({ quality: 95 }).toBuffer());
        const first = await sharp(path).png().toBuffer(), right = await sharp(first).resize(200, 134, { fit: "fill" }).raw().toBuffer();
        assert.deepEqual(await (await reduced({ path, kind: "jpeg" }, 200, 134)).raw().toBuffer(), right);
        // What sharp does by itself is something else.
        assert.notDeepEqual(await sharp(path).resize(200, 134, { fit: "fill", fastShrinkOnLoad: false }).raw().toBuffer(), right);
    } finally { rmSync(folder, { recursive: true }); }
});

test("a drawing is reduced from 8 times its size, whatever unit it has", async () => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-versus-")), path = join(folder, "a.svg");
    // Without that, a drawing in centimeters is 64 times as large, and the one in inches is too large for librsvg.
    try {
        const made = {};
        for (const size of ['width="300" height="150"', 'width="12cm" height="6cm"', 'width="10in" height="5in"', ""]) {
            writeFileSync(path, `<svg xmlns="http://www.w3.org/2000/svg" ${size} viewBox="0 0 300 150"><path d="M10 10L290 140" stroke="red"/><circle cx="90" cy="90" r="40"/></svg>`);
            made[size] = await (await reduced({ path, kind: "svg" }, 900, 450)).raw().toBuffer();
        }
        const [first, ...others] = Object.values(made);
        for (const other of others) assert(other.every((v, i) => Math.abs(v - first[i]) <= 24));
    } finally { rmSync(folder, { recursive: true }); }
});

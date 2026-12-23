import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { convert, metadata, optimize } from "kotsubu";

const root = process.argv[2];
for (const item of JSON.parse(readFileSync(join(root, "cases.json")))) {
    const { file, format, width, height, frames, simple } = item;
    const bytes = readFileSync(join(root, file));
    const p = { width: 32, height: 32 };
    const dimensions = width >= height ? [32, 32 * height / width] : [32 * width / height, 32];
    try {
        const m = await metadata(bytes, p);
        assert.deepEqual([m.originalWidth, m.originalHeight, m.format], [width, height, format]);
        assert.deepEqual([m.width, m.height, m.frames], [...dimensions, frames]);
        for (const quality of [90, 95, 100]) {
            const encoded = await convert(bytes, { ...p, quality });
            assert.deepEqual([encoded.width, encoded.height, encoded.frames], [...dimensions, frames]);
            writeFileSync(join(root, file + "-" + quality + ".webp"), encoded.data);
            const best = await optimize(bytes, { ...p, quality });
            assert.equal(best.data.length, Math.min(encoded.data.length, bytes.length));
            const expected = encoded.data.length < bytes.length ? encoded.data : bytes;
            assert(Buffer.from(best.data).equals(expected));
        }
        const out = await convert(bytes, { ...p, format: "png" });
        writeFileSync(join(root, file + ".png"), out.data);
        if (simple) {
            const original = await convert(bytes, { quality: 100 });
            writeFileSync(join(root, file + "-full.webp"), original.data);
            const lossy = await convert(bytes, { quality: 80 });
            writeFileSync(join(root, file + "-lossy.webp"), lossy.data);
        }
        if (frames > 1 || file === "rgba.png") {
            const alt = await convert(bytes, { ...p, quality: 100, format: "avif" });
            writeFileSync(join(root, file + ".avif"), alt.data);
            assert.equal((await metadata(alt.data)).frames, frames);
        }
        if (file === "rgba.png") {
            for (const format of ["jpeg", "baseline-jpeg"]) {
                const alt = await convert(bytes, { format });
                writeFileSync(join(root, format + ".jpg"), alt.data);
            }
        }
    } catch (cause) {
        throw new Error("Conversion failed for " + file, { cause });
    }
}

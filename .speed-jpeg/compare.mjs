import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pictures, folder } from "../bench/pictures.mjs";
import { strict as assert } from "node:assert";

const engines = [];
for (const p of process.argv.slice(2)) {
    const m = await import(resolve(p, "node.mjs"));
    await m.warmUp();
    engines.push(m.convert);
}
const seen = {};
for (const img of pictures) {
    if (img.group !== "large" && img.group !== "photos") continue;
    const f = readFileSync(folder + img.file);
    for (const w of (process.env.WIDTHS ?? "360").split(",").map(Number)) {
        const opts = { format: "webp", quality: 80, width: w };
        const before = await engines[0](f, opts);
        for (const [i, convert] of engines.slice(1).entries()) {
            const after = await convert(f, opts);
            assert.equal(after.width, before.width, img.id);
            assert.equal(after.height, before.height, img.id);
            assert.equal(Buffer.compare(before.data, after.data), 0, img.id + " at width " + w + ", engine " + (i + 1));
        }
        const group = seen[img.group] ??= { count: 0, bytes: 0 };
        group.count++;
        group.bytes += before.data.length;
    }
}
console.log("Identical output", seen);
process.exit(0);

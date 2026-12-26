import { closeSync, openSync, readSync, writeFileSync } from "node:fs"; import { resolve } from "node:path";
const [pack, out, name] = process.argv.slice(2), m = await (await import(resolve("../work/ways.mjs"))).default(), f = openSync(pack), head = Buffer.alloc(128), rows = [];
while (readSync(f, head, 0, 128) === 128) {
    const w = head.readInt32LE(0), h = head.readInt32LE(4), id = head.toString("latin1", 8, head.indexOf(0, 8)), pixels = Buffer.alloc(4 * w * h);
    for (let at = 0; at < pixels.length;) at += readSync(f, pixels, at, Math.min(1 << 20, pixels.length - at));
    if (w > 8192 || h > 8192) continue;
    const p = m._malloc(pixels.length + 16); m.HEAPU8.set(pixels, p); const at = m._ways(p, w, h) >> 2, list = [...new Uint32Array(m.HEAPU8.buffer).subarray(at, at + 20)]; m._free(p);
    if (list[0]) rows.push([name, id, w, h, ...list].join("\t"));
}
closeSync(f); writeFileSync(out, rows.join("\n") + "\n");

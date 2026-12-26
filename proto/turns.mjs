// MS=25 node turns.mjs PACK OUT.tsv NAME...: bytes and the shortest time of each version, which take turns for each picture (MS=0: bytes only)
import { closeSync, openSync, readSync, writeFileSync } from "node:fs"; import { resolve } from "node:path";
const [pack, out, ...names] = process.argv.slice(2), limit = +(process.env.MS ?? 25), versions = [];
for (const n of names) versions.push(await (await import(resolve("../work", n + ".mjs") + (versions.length ? "?" + versions.length : ""))).default());
const f = openSync(pack), head = Buffer.alloc(128), rows = []; let warm = !limit, wrong = 0;
while (readSync(f, head, 0, 128) === 128) {
    const w = head.readInt32LE(0), h = head.readInt32LE(4), id = head.toString("latin1", 8, head.indexOf(0, 8)), pixels = Buffer.alloc(4 * w * h);
    for (let at = 0; at < pixels.length;) at += readSync(f, pixels, at, Math.min(1 << 20, pixels.length - at));
    const at = versions.map(m => { const p = m._malloc(pixels.length + 16); m.HEAPU8.set(pixels, p); return p; }), best = versions.map(() => Infinity), sizes = [];
    if (!warm) { warm = true; for (const end = performance.now() + 1500; performance.now() < end;) versions.forEach((m, i) => m._convert(at[i], w, h)); }
    let all = 0;
    for (let n = 0; n < (limit ? 3 : 1) || all < limit * versions.length && n < 80; n++) versions.forEach((m, i) => { const t = performance.now(), size = m._convert(at[i], w, h), d = performance.now() - t; all += d; best[i] = Math.min(best[i], d); if (!n) { sizes[i] = size; if (size < 0 || !m._check(at[i], w, h)) { wrong++; console.log("WRONG", id, names[i], size); } } else if (sizes[i] !== size) { wrong++; console.log("OTHER BYTES", id, names[i]); } });
    versions.forEach((m, i) => m._free(at[i])); rows.push([id, w, h, "right", "-", ...sizes.flatMap((s, i) => [s, best[i].toFixed(4)])].join("\t"));
}
closeSync(f); writeFileSync(out, rows.join("\n") + "\n"); if (wrong) { console.log(wrong, "wrong"); process.exit(1); }

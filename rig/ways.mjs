// node ways.mjs RAW MODULE: bytes of all ways to write each picture, and the way that would be chosen
import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const [folder, file] = process.argv.slice(2), e = await (await import(resolve(file))).default(), sums = {};
for (const l of readFileSync(folder + "/list.txt", "utf8").trim().split("\n")) {
    const [id, g, w, h, colors, m4] = l.split(" "); if (+colors <= 256) continue;
    const b = readFileSync(folder + "/" + id), at = e._malloc(b.length); e.HEAPU8.set(b, at);
    const r = [-1, 0, 1, 3, 4].map(way => { const s = e._size_of(at, +w, +h, way); return s < 0 ? Infinity : s + 20; }), best = Math.min(...r);
    e._free(at); const s = sums[g] ??= [0, 0, 0, 0]; s[0]++; s[1] += +m4; s[2] += r[0]; s[3] += best;
    if (g !== "photos" || r[0] > best * 1.01) console.log(id.padEnd(14), String(colors).padStart(6), "m4", String(m4).padStart(7), "| real", (100 * (r[0] / m4 - 1)).toFixed(1).padStart(6), "|", ["draw", "photo", "grad", "row"].map((n, i) => `${n} ${(100 * (r[i + 1] / m4 - 1)).toFixed(1).padStart(6)}`).join(" "), "| best", (100 * (best / m4 - 1)).toFixed(1));
}
for (const [g, s] of Object.entries(sums)) console.log("WAYS", g, s[0], "real", (100 * (s[2] / s[1] - 1)).toFixed(2), "best", (100 * (s[3] / s[1] - 1)).toFixed(2));

// node gap.mjs FOLDER PACK.tsv: where are the bytes? ours, our rows with zlib 9, oxipng, oxipng's rows with zlib 9; kinds and filters
import { execFileSync } from "node:child_process"; import { readFileSync, readdirSync } from "node:fs"; import { deflateSync, inflateSync, constants } from "node:zlib";
const [dir, tsv] = process.argv.slice(2), rows = readFileSync(tsv, "utf8").trim().split("\n").map(l => l.split("\t")), ox = process.env.HOME + "/kotsubu-lab/rate/oxipng";
const read = f => { const d = readFileSync(f), idat = []; let other = 0; for (let at = 8; at < d.length;) { const n = d.readUInt32BE(at), t = d.toString("latin1", at + 4, at + 8); if (t === "IDAT") idat.push(d.subarray(at + 8, at + 8 + n)); else if (t !== "IHDR" && t !== "IEND") other += n + 12; at += n + 12; }
    const w = d.readUInt32BE(16), h = d.readUInt32BE(20), depth = d[24], kind = d[25], raw = inflateSync(Buffer.concat(idat)), row = Math.ceil(w * depth * { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[kind] / 8) + 1, filters = [0, 0, 0, 0, 0]; for (let y = 0; y < h; y++) filters[raw[y * row]]++;
    const z = Math.min(...[constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED].map(strategy => deflateSync(raw, { level: 9, memLevel: 9, strategy }).length));
    return { size: d.length, idat: idat.reduce((s, x) => s + x.length, 0), z, other, kind: kind + "/" + depth, filters: filters.map(x => Math.round(100 * x / h)).join(",") }; };
const sums = {};
for (const [k, r] of rows.entries()) {
    const a = read(`${dir}/${k}.png`); execFileSync(ox, ["-o2", "-t1", "-q", "--strip", "all", "--force", "--out", `${dir}/o.png`, `${dir}/${k}.png`]); const b = read(`${dir}/o.png`), g = r[0].split("/")[0], s = sums[g] ??= [0, 0, 0, 0, 0, 0];
    [a.idat, a.z, b.idat, b.z, a.other, b.other].forEach((v, i) => s[i] += v);
    if (process.env.ALL) console.log(r[0].slice(0, 34).padEnd(34), r[1] + "x" + r[2], "ours", a.idat, "zlib", a.z, "|", a.kind, a.filters, "| ox", b.idat, "zlib", b.z, "|", b.kind, b.filters, "| other", a.other, b.other);
}
for (const g in sums) console.log(g.padEnd(13), "ours", sums[g][0], "same rows zlib9", (100 * (sums[g][1] / sums[g][0] - 1)).toFixed(1), "| ox", (100 * (sums[g][2] / sums[g][0] - 1)).toFixed(1), "ox rows zlib9", (100 * (sums[g][3] / sums[g][0] - 1)).toFixed(1), "| other", sums[g][4], sums[g][5]);

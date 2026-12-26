// speed.mjs reader|package EVERY: old, copy and new in turns, each time is the fastest of all rounds
import { readFileSync, readdirSync } from "node:fs";
import { resolve } from "node:path";
import { inflateSync } from "node:zlib";
const [what, every = 2] = process.argv.slice(2), names = ["old", "copy", "new"], root = "bench/local/pictures/";
const load = p => import(resolve(`build/p-${p}/node.mjs`));
const old = await load("old"), files = [];
for (const [group, count] of [["screens", 0], ["photos", 24]]) {
    const list = readdirSync(root + group).filter(f => /\.(png|jpe?g)$/.test(f)).sort().filter((f, i) => i % every === 0);
    for (const f of count ? list.slice(0, count) : list) {
        let data = readFileSync(root + group + "/" + f);
        if (group === "photos") data = Buffer.from((await old.convert(data, { format: "png" })).data); // a photo in a PNG file, as people save them
        files.push([group, f, data]);
    }
}
const streams = data => { const parts = []; let head; for (let at = 8; at < data.length;) { const n = data.readUInt32BE(at), type = data.toString("latin1", at + 4, at + 8); if (type === "IHDR") head = data.subarray(at + 8, at + 8 + n); if (type === "IDAT") parts.push(data.subarray(at + 8, at + 8 + n)); at += n + 12; } return [head, Buffer.concat(parts)]; };
const engines = await Promise.all(names.map(async p => {
    if (what === "package") { const m = await load(p); await m.warmUp?.(); return (f, i) => m.convert(files[i][2], { format: "webp", quality: 80, width: 360 }); }
    const m = await (await import(resolve(`build/r-${p}.mjs`))).default(), at = files.map(([, , data]) => { const s = streams(data)[1], size = inflateSync(s).length, a = m._malloc(s.length + 64); m.HEAPU8.set(s, a); return [a, s.length, size, Math.max(1, Math.ceil(size / 1000))]; });
    return (f, i) => m._inflate_it(...at[i], 0);
}));
const best = files.map(() => names.map(() => Infinity)), rounds = what === "package" ? 24 : 30, repeat = what === "package" ? 1 : 2;
for (let r = 0; r < rounds; r++) for (const [i, f] of files.entries()) {
    const order = [0, 1, 2].map(k => (k + r) % 3); if (r % 2) order.reverse();
    for (const e of order) for (let k = 0; k < repeat; k++) { const t = performance.now(); await engines[e](f, i); best[i][e] = Math.min(best[i][e], performance.now() - t); }
}
const middle = l => l.toSorted((a, b) => a - b)[l.length >> 1], percent = x => `${x < 0 ? "" : "+"}${(100 * x).toFixed(2)} %`;
for (const group of ["screens", "photos"]) {
    const mine = files.map((f, i) => i).filter(i => files[i][0] === group), sum = e => mine.reduce((s, i) => s + best[i][e], 0);
    for (const e of [1, 2]) { const ratio = mine.map(i => best[i][e] / best[i][0] - 1); console.log(`${what} ${group} (${mine.length}, ${sum(0).toFixed(1)} ms): ${names[e]} sum ${percent(sum(e) / sum(0) - 1)}, median ${percent(middle(ratio))}, from ${percent(Math.min(...ratio))} to ${percent(Math.max(...ratio))}`); }
    for (const i of mine.toSorted((a, b) => best[b][2] / best[b][0] - best[a][2] / best[a][0]).slice(0, 5)) console.log(`   ${files[i][1]}: ${best[i].map(t => t.toFixed(3)).join(" / ")} ms, ${percent(best[i][2] / best[i][0] - 1)}`);
}

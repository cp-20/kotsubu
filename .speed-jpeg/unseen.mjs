// unseen.mjs OUT FIRST ALL: the photos of the collection that are not ours, in the order of bytes-jpeg/proto/others.mjs. All of the first ones, and of the others those with long blocks.
import { readFileSync, writeFileSync, mkdirSync } from "node:fs"; import { createHash } from "node:crypto"; import { resolve } from "node:path";
const [out, first, count] = process.argv.slice(2), ours = new Set(JSON.parse(readFileSync("bench/pictures.json")).map(p => p.url.split("/").pop().split(".")[0]));
const again = async (url, options) => { for (let n = 0; ; n++) try { const r = await fetch(url, options); if (!r.ok) throw new Error(url + ": " + r.status); return r; } catch (e) { if (n > 5) throw e; await new Promise(r => setTimeout(r, 500 << n)); } };
const ids = (await (await again("https://storage.googleapis.com/openimages/2018_04/validation/validation-images-with-rotation.csv")).text()).split("\n").slice(1).map(l => l.split(",")[0]).filter(id => /^[0-9a-f]{16}$/.test(id) && !ours.has(id));
const key = id => createHash("sha256").update("held out " + id).digest("hex"), order = ids.map(id => [key(id), id]).sort((a, b) => a[0] < b[0] ? -1 : 1).slice(0, +count).map(a => a[1]);
// The bytes from the first scan on for each block, and the kind of file
function measure(d) {
    for (let at = 2, blocks = 0, kind = 0; at < d.length - 4;) { const m = d[at + 1], n = d.readUInt16BE(at + 2);
        if (m >= 0xc0 && m <= 0xc2) { const h = d.readUInt16BE(at + 5), w = d.readUInt16BE(at + 7), c = d[at + 9]; let H = 1, V = 1, each = 0; for (let i = 0; i < c; i++) { const s = d[at + 11 + 3 * i]; H = Math.max(H, s >> 4); V = Math.max(V, s & 15); each += (s >> 4) * (s & 15); } if (c === 1) H = V = each = 1; blocks = Math.ceil(w / 8 / H) * Math.ceil(h / 8 / V) * each; kind = { m, w, h, each }; }
        if (m === 0xda) return { ...kind, blocks, per: (d.length - at - 2 - n) / blocks }; at += 2 + n; }
}
const url = id => `https://open-images-dataset.s3.amazonaws.com/validation/${id}.jpg`, rows = [], folder = resolve("build/unseen"); mkdirSync(folder, { recursive: true }); let next = 0;
await Promise.all(Array.from({ length: 24 }, async () => { for (let i; (i = next++) < order.length;) { const id = order[i];
    if (i >= +first && +(await again(url(id), { method: "HEAD" })).headers.get("content-length") < 400000) continue;
    const d = Buffer.from(await (await again(url(id))).arrayBuffer()), m = measure(d); if (!m) { console.log("not read:", id); continue; }
    if (m.m === 0xc2) { rows.push({ i, id, ...m }); continue; } writeFileSync(`${folder}/${id}.jpg`, d); rows.push({ i, id, ...m, file: `${folder}/${id}.jpg`, bytes: d.length }); } }));
rows.sort((a, b) => a.i - b.i); writeFileSync(out, JSON.stringify(rows));
const tell = (name, l) => console.log(name, l.length, "| bytes of a block:", [[0, 12], [12, 20], [20, 28], [28, 36], [36, 40], [40, 44], [44, 999]].map(([a, b]) => `${a}-${b}: ${l.filter(r => r.file && r.per >= a && r.per < b).length}`).join(", "), "| progressive", l.filter(r => !r.file).length);
tell("the first ones", rows.filter(r => r.i < +first)); tell(`those from 400 kB on among ${count}, with all of the first ones`, rows);

// node bench/versus-pictures.mjs [--smoke | --every=N] [FILE.json] [--sheet=SHEET.png]: add small pictures to a file of versus-join.mjs
//
// pairs: what the scores mean. A rule chooses them, not somebody who likes them: for each kind below, the still picture whose
// file as a part of the other one with the same points is the closest to the median of its kind, among those with a result of at least
// 160 × 120 pixels, and without a person that somebody could recognize or an opinion that one can read. Only for that, somebody looks at them. All show the same 160 × 120 pixels of the careful reduction and of both results: those with the most detail,
// which is the largest sum of differences between neighbours in brightness, looked for in steps of 8 pixels.
// examples: one picture for each row of the page. --sheet shows the candidates: files that may be changed without conditions
// but the name of the author, with times close to the median of their row. Somebody chooses from them, and writes the ids below.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { pictures, scope } from "./pictures.mjs";
import { programs, save, source as small } from "./quality.mjs";
import { rows } from "./stats.mjs";

const run = promisify(execFile), pairs = ["screens", "scans", "photos"], cut = { width: 160, height: 120 }, side = 88;
// They show people. Look at new ones of the list that this script prints, and add them here.
const people = ["photos/044", "photos/045", "photos/069", "photos/080", "photos/095", "photos/117"];
// A page of a book that takes one side of a war. One can read it, and it has nothing to do with this package.
const others = ["scans/024"];
const chosen = {
    photos: "photos/019", camera: "large/050", "photos-webp": "photos-webp/040", "photos-avif": "photos-avif/116", papers: "comics/008", screens: "screens/084",
    "screens-webp": "screens-webp/034", graphics: "charts/013", drawings: "drawings/046", recordings: "recordings/022", small: "small/002",
};

const [file = join(scope().root, "results.json")] = process.argv.slice(2).filter(a => !a.startsWith("--")), sheet = process.argv.find(a => a.startsWith("--sheet="))?.slice(8);
const data = JSON.parse(readFileSync(file)), source = new Map(pictures.map(p => [p.id, p]));
const about = ({ id, kind, title, author, license, page }) => ({ id, kind, title, author, license, page });
const uri = (type, bytes) => `data:image/${type};base64,${Buffer.from(bytes).toString("base64")}`;
const free = p => /^(CC0|Public domain|CC BY \d|https?:\/\/creativecommons\.org\/(licenses\/by\/|publicdomain\/))/i.test(p.license);

const { convert } = await import("kotsubu"), { optimizeImage } = await import("wasm-image-optimization");

/** Where these pixels have the most detail */
async function busiest(picture) {
    const { data: v, info: { width: w, height: h } } = await sharp(picture).greyscale().raw().toBuffer({ resolveWithObject: true });
    const detail = (x, y) => { let sum = 0; for (let j = y; j < y + cut.height - 1; j++) for (let i = x; i < x + cut.width - 1; i++) sum += Math.abs(v[j * w + i] - v[j * w + i + 1]) + Math.abs(v[j * w + i] - v[(j + 1) * w + i]); return sum; };
    let most = -1, at;
    for (let y = 0; y + cut.height <= h; y += 8) for (let x = 0; x + cut.width <= w; x += 8) { const d = detail(x, y); if (d > most) most = d, at = { left: x, top: y }; }
    return { ...at, ...cut };
}

/** The file of the other package with the lowest quality whose points are at least `wanted` */
async function matching(flat, wanted, score) {
    let low = 1, high = 100, found;
    while (low < high) {
        const quality = low + high >> 1, data = Buffer.from((await optimizeImage({ image: flat, format: "webp", quality })).data), points = await score(data);
        if (points >= wanted) found = { data, points }, high = quality; else low = quality + 1;
    }
    return found;
}

async function pair(kind) {
    const list = [];
    for (const p of data.pictures) if (p.kind === kind && p.auto?.o[0]) {
        const scale = Math.min(1, 360 / Math.max(p.w, p.h));
        if (p.w * scale >= cut.width && p.h * scale >= cut.height) list.push([p.auto.usual[0] / p.auto.o[0], p]);
    }
    if (!list.length) return;
    const middle = list.sort((a, b) => a[0] - b[0])[list.length - 1 >> 1][0];
    list.sort((a, b) => Math.abs(a[0] - middle) - Math.abs(b[0] - middle) || (a[1].id < b[1].id ? -1 : 1));
    const p = list.find(([, p]) => ![...people, ...others].includes(p.id))[1], flat = await sharp(await small(source.get(p.id))).flatten({ background: "white" }).png().toBuffer();
    const tools = await programs(), temp = mkdtempSync(join(tmpdir(), "kotsubu-pair-")), right = join(temp, "right.png"), result = join(temp, "result.png");
    await save(sharp(flat), right);
    const score = async file => { await save(sharp(file), result); return Number((await run(join(tools, "ssimulacra2"), [right, result])).stdout); };
    const ours = Buffer.from((await convert(flat, { format: "webp" })).data), wanted = await score(ours), theirs = await matching(flat, wanted, score), place = await busiest(flat);
    rmSync(temp, { recursive: true });
    assert.equal(ours.length, p.auto.usual[0], `${p.id}: this isn't the measured result`);
    const part = async b => uri("webp", await sharp(b).extract(place).webp({ lossless: true, effort: 5 }).toBuffer());
    console.log(`${kind}: ${p.id}, ${ours.length} against ${theirs.data.length} bytes, the closest of ${list.length} to the median of ${middle.toFixed(2)}, cut at ${place.left},${place.top}. The order is ${list.slice(0, 5).map(([, p]) => p.id).join(", ")}`);
    return { ...about(p), scores: [wanted, theirs.points].map(v => +v.toFixed(2)), bytes: [ours.length, theirs.data.length], source: await part(flat), k: await part(ours), o: await part(theirs.data) };
}

/** The middle of a picture as a square, from the first frame of an animation */
const square = async (p, size) => sharp(readFileSync(source.get(p.id).path), { limitInputPixels: false, ...(p.format === "svg" ? { density: Math.min(2400, 72 * 2 * size / Math.min(p.w, p.h)) } : {}) }).autoOrient().flatten({ background: "white" }).resize(size, size, { fit: "cover" }).png().toBuffer();

const candidates = Object.fromEntries(rows.map(({ id: row, kinds }) => {
    const list = data.pictures.filter(p => kinds.includes(p.kind) && p.s360.k && (row !== "camera" || p.w * p.h >= 8e6)), times = list.map(p => p.s360.k[0]).sort((a, b) => a - b), middle = times[times.length >> 1];
    return [row, list.filter(free).sort((a, b) => Math.abs(Math.log(a.s360.k[0] / middle)) - Math.abs(Math.log(b.s360.k[0] / middle)))];
}));
if (sheet) {
    const all = [];
    for (const [y, [row, list]] of Object.entries(candidates).entries()) {
        console.log(row, list.slice(0, 14).map(p => p.id).join(" "));
        for (const [x, p] of list.slice(0, 14).entries()) all.push({ input: await square(p, side), left: x * (side + 6), top: y * (side + 6) });
    }
    await sharp({ create: { width: 14 * (side + 6), height: rows.length * (side + 6), channels: 3, background: "#888" } }).composite(all).png().toFile(sheet);
} else {
    data.pairs = [];
    for (const kind of pairs) { const one = await pair(kind); if (one) data.pairs.push(one); }
    data.examples = {};
    for (const [row, id] of Object.entries(chosen)) {
        const p = candidates[row].find(p => p.id === id);
        if (!p) { assert(!data.complete, `${id} isn't a candidate for ${row}`); continue; }
        const { data: image } = await convert(await square(p, side), { format: "webp", quality: 75 });
        data.examples[row] = { image: uri("webp", image), ...about(p) };
    }
    const lines = Object.entries(data).map(([k, v]) => `${JSON.stringify(k)}: ${["pictures", "table"].includes(k) ? "[\n" + v.map(x => JSON.stringify(x)).join(",\n") + "\n]" : JSON.stringify(v)}`);
    writeFileSync(file, `{ ${lines.join(",\n")} }\n`);
}
process.exit(0);

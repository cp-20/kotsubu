// taskset -c 0 node bench/heic.mjs OUT.json [ROUNDS]: how long photos of iPhones take as HEIC files, for one line on the page with all numbers
//
// The benchmark has no such files, because hardly any have a license that lets others show them. phones.json has 51 public ones, each with the commit
// that it comes from. They are only read here. The time is that of Kotsubu in Node.js, for a WebP file of at most 360 pixels, as in versus.mjs.
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { optimizeImage } from "wasm-image-optimization";
import { convert, metadata } from "../dist/node.mjs";
import { median } from "./stats.mjs";

const [out, rounds = 7] = process.argv.slice(2), root = "bench/local/phones", digest = data => createHash("sha256").update(data).digest("hex"), round = n => +n.toFixed(2);
mkdirSync(root, { recursive: true });
const files = await Promise.all(JSON.parse(readFileSync(new URL("phones.json", import.meta.url))).map(async ({ url, sha256 }) => {
    const path = `${root}/${sha256.slice(0, 16)}.heic`;
    if (!existsSync(path)) { const answer = await fetch(url); if (!answer.ok) throw new Error(`${answer.status} ${url}`); writeFileSync(path, Buffer.from(await answer.arrayBuffer())); }
    const data = new Uint8Array(readFileSync(path));
    if (digest(data) !== sha256) throw new Error(`This is another file now: ${url}`);
    return data;
}));
const make = data => convert(data, { width: 360, height: 360, format: "webp" });
for (const data of files.slice(0, 12)) await make(data);
await new Promise(done => setTimeout(done, 2500));
const rows = files.map(() => []);
for (let i = 0; i < rounds; i++) for (const [k, data] of files.entries()) { const began = performance.now(); await make(data); rows[k].push(performance.now() - began); }
let others = 0;
for (const data of files) if ((await Promise.resolve(optimizeImage({ image: data, width: 360, format: "webp" })).catch(() => null))?.data?.length) others++;
const sides = await Promise.all(files.map(data => metadata(data))), times = rows.map(median);
const result = {
    date: new Date().toISOString().slice(0, 10), version: JSON.parse(readFileSync("package.json")).version, cpu: cpus()[0].model, count: files.length, others, rounds: +rounds,
    megapixels: round(median(sides.map(s => s.width * s.height / 1e6))), bytes: median(files.map(data => data.length)), k: round(median(times)), least: round(Math.min(...times)), most: round(Math.max(...times)),
};
console.log(result);
if (out) writeFileSync(out, JSON.stringify(result) + "\n");

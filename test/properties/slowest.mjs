// Which ordinary pictures take much longer than others of their size? It begins with random ones, and then changes the slowest ones a little, again and again:
//     node --no-liftoff test/properties/slowest.mjs DIST [--seconds 60] [--seed 1] [--format webp] [--out FILE.jsonl]
// The score is the time compared with what is usual for so many pixels: `usual` has ms for each million pixels of the source, and for each one of the result.
import { appendFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { changed, ordinary } from "./ordinary.mjs";
import { formFor, kindOfFile, ordinaryFile, wishFor } from "./sources.mjs";
import { wide } from "../../native/test/wide.mjs";

const { values, positionals: [dist] } = parseArgs({ allowPositionals: true, options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, format: { type: "string", default: "webp" }, moving: { type: "boolean" }, effort: { type: "string" }, out: { type: "string" } } });
const { convert: given } = await import(pathToFileURL(resolve(dist, "node.mjs"))), convert = wide(given), random = ownChance(+values.seed + 9e6, 0), end = Date.now() + 1000 * values.seconds, { often, one } = random;
// Medians of ordinary pictures on the lab server, for a source with a million pixels and a result with a million pixels
const usual = { webp: [8, 45], jpeg: [8, 25], png: [8, 45] }, most = values.moving ? 2e5 : 1.5e6;

async function score({ numbers, form, wish }) {
    const { file, movie } = await ordinaryFile(numbers, form);
    if (file.length > 8388608) return 0;
    let best = Infinity, r;
    for (let i = 0, all = 0; i < 3 || i < 6 && all < 300; i++) { const begin = performance.now(); try { r = await convert(file, { ...wish, ...values.effort && { effort: values.effort } }); } catch { return 0; } const t = performance.now() - begin; best = Math.min(best, t), all += t; }
    const [a, b] = usual[values.format], count = movie.frames.length;
    return { score: best / (0.3 + count * (a * movie.w * movie.h + b * r.width * r.height) / 1e6), ms: best, bytes: r.data.length, sort: kindOfFile(r.data), w: r.width, h: r.height };
}
const fresh = () => { const numbers = ordinary(random, { most, moving: values.moving }), form = formFor(random, numbers); return { numbers, form, wish: { ...wishFor(random, numbers), format: values.format } }; };
// Ordinary sizes: the longer side of the result has 360 to 1000 pixels, and the other one at least 200
const fits = ({ numbers: { w, h }, wish: { width = w } }) => { const other = h * width / w; return Math.max(width, other) >= 360 && Math.max(width, other) <= 1000 && Math.min(width, other) >= 200; };
let made = 0, best = [];
while (Date.now() < end) {
    let next = made < 60 || often(10) ? fresh() : (({ numbers, form, wish }) => ({ numbers: changed(random, numbers, most), form: often(15) ? formFor(random, numbers) : form, wish: often(25) ? { ...wishFor(random, numbers), format: values.format } : wish }))(one(best));
    if (next.wish.width >= next.numbers.w) { const { width, ...rest } = next.wish; next.wish = rest; }
    if (next.wish.format !== "png") next.wish.quality ??= 80; else delete next.wish.quality;
    if (!fits(next)) continue;
    const found = await score(next).catch(() => 0);
    made++;
    if (!found) continue;
    if (values.out) appendFileSync(values.out, JSON.stringify({ n: made, ...found, ...next }) + "\n");
    best.push({ ...next, ...found });
    // Only two of a kind, so that the search doesn't end at the first slow one
    const kinds = {};
    best = best.sort((a, b) => b.score - a.score).filter(({ numbers: { kind } }) => (kinds[kind] = (kinds[kind] ?? 0) + 1) <= 2).slice(0, 10);
}
for (const b of best) console.log(b.score.toFixed(2), b.ms.toFixed(1) + " ms", `${b.w} × ${b.h}`, b.bytes, b.sort, JSON.stringify({ numbers: b.numbers, form: b.form, wish: b.wish }));
console.log(`${made} examples`);
process.exit(0);

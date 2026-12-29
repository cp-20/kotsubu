// Is a new version slower than an old one for some ordinary picture, or are its files larger or worse? This searches with random pictures of ordinary.mjs:
//     node --no-liftoff test/properties/versions.mjs OLD NEW [--seconds 60] [--seed 1] [--out FILE.jsonl] [--bytes 1.3] [--time 2] [--example '{...}']
// OLD and NEW are copies of dist/. Mark their modules first (V8 shares the code of equal ones). Without Liftoff, V8 optimizes each function at once, so the
// best time of a few turns is steady. Every example becomes a line of FILE.jsonl, and a line with its numbers repeats it.
import { appendFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { ordinary } from "./ordinary.mjs";
import { formFor, kindOfFile, likeness, ordinaryFile, wishFor } from "./sources.mjs";

const { values, positionals } = parseArgs({ allowPositionals: true, options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, out: { type: "string" }, bytes: { type: "string", default: "1.3" }, time: { type: "string", default: "2" }, example: { type: "string" }, moving: { type: "string", default: "18" } } });
export const packages = await Promise.all(positionals.map(async folder => (await import(pathToFileURL(resolve(folder, "node.mjs")))).convert));

/** Sizes, best times in ms, and likeness to the exact picture for each version */
export async function measure(file, wish, { turns = 3, look = true, moving, engines = packages } = {}) {
    const best = engines.map(() => Infinity), results = [], refused = [];
    for (const o of ["width", "height"]) if (!wish[o]) { const { [o]: _, ...rest } = wish; wish = rest; }
    const go = async n => { for (let k = 0; k < n; k++) for (const i of engines.keys()) { const begin = performance.now(); try { results[i] = await engines[i](file, wish); } catch (error) { refused[i] = error.code ?? error.message; } best[i] = Math.min(best[i], performance.now() - begin); } };
    await go(turns);
    // Another program may have taken the CPU for a moment.
    if (engines.length > 1 && Math.max(...best) > 1.4 * Math.min(...best)) await go(best[0] > 50 ? 4 : 12);
    const lossy = wish.format !== "png" && !(wish.format === "webp" && wish.quality === 100), like = [];
    if (look && lossy && !refused.some(Boolean)) for (const [i, r] of results.entries()) like[i] = +(await likeness(r.data, (await engines[i](file, { width: wish.width, height: wish.height, ...moving ? { quality: 100 } : { format: "png" } })).data)).toFixed(2);
    return { bytes: results.map(r => r?.data.length ?? 0), ms: best.map(t => +t.toFixed(3)), like, sort: results.map(r => r ? kindOfFile(r.data) : ""), refused, w: results[0]?.width, h: results[0]?.height };
}

if (process.argv[1] === import.meta.filename) {
    const end = Date.now() + 1000 * values.seconds, seen = { larger: 0, slower: 0, worse: 0, refused: 0 }, sums = [0, 0, 0, 0];
    let made = 0;
    for (; Date.now() < end && !(values.example && made); made++) {
        const random = ownChance(+values.seed, made), given = values.example && JSON.parse(values.example), numbers = given?.numbers ?? ordinary(random, random.often(+values.moving) ? { most: 3e5, moving: true } : { most: random.often(10) ? 16e6 : 2.5e6 });
        const form = given?.form ?? formFor(random, numbers), wish = given?.wish ?? wishFor(random, numbers), { file } = await ordinaryFile(numbers, form).catch(() => ({}));
        if (!file || file.length > 8388608) continue;
        const r = await measure(file, wish, { moving: numbers.move }), why = [];
        if (r.refused.some(Boolean)) { if (r.refused[1] !== r.refused[0]) why.push("refused"); } else {
            if (r.bytes[1] > values.bytes * r.bytes[0]) why.push("larger");
            if (r.ms[1] > values.time * r.ms[0]) why.push("slower");
            if (r.like[1] < r.like[0] - 3) why.push("worse");
            sums[0] += r.bytes[0], sums[1] += r.bytes[1], sums[2] += r.ms[0], sums[3] += r.ms[1];
        }
        why.forEach(name => seen[name]++);
        const line = JSON.stringify({ n: made, why, numbers, form, wish, source: file.length, ...r });
        if (values.out) appendFileSync(values.out, line + "\n");
        if (why.length || values.example) console.log(line);
    }
    console.log(`${made} examples of seed ${values.seed}: ${JSON.stringify(seen)}; bytes ${(100 * sums[1] / sums[0] - 100).toFixed(1)} %, time ${(100 * sums[3] / sums[2] - 100).toFixed(1)} %`);
    process.exit(0);
}

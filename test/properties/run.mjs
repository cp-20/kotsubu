// Look for an example that breaks a property: node test/properties/run.mjs [--seconds 60] [--seed 1] [--count N] [--only NAME] [--dist FOLDER] [--first] [--fresh]
// Each example has a number of its own, so `--seed S --from N --count 1` repeats it. With --first, it stops at the first one that fails, and doesn't make it smaller.
// With --fresh, a new instance also does each conversion, and has to give the same bytes. This takes about twice as long.
import { parseArgs } from "node:util";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { engineOf } from "./engine.mjs";
import { properties } from "./properties.mjs";
import { relations } from "./relations.mjs";
import examples from "./examples.mjs";
import { exampleOf, kindOf, lineOf, shrink } from "./shrink.mjs";

// With losses, two neighbors that change places can look the same, and a film may leave that out: so films don't ask for them.
// If memory nearly runs out, the module works in another way (careful). Then hidden colors can change a result, and fewer colors come from other pixels.
const evenCarefully = new Set(["exact", "moving", "photos", "rare", "samples", "unwaved", "squares", "film", "touched", "leftover"]);
/** What a caller can choose besides format, quality and size. Everything has to stay true with these, so all properties get them, except for those that compare options. Half of the examples have none. */
export function withWays(name, example, { one, often }) {
    if (!example.options || name in relations || often(50)) return example;
    const { format = "webp", quality = 90 } = example.options, exact = format === "png" || format === "webp" && quality === 100;
    return { ...example, options: { ...often(65) && { effort: one(["fast", "small"]) }, ...often(25) && { colors: one(["simple", "fine"]) }, ...!exact && format === "webp" && name !== "film" && often(20) && { lossless: false },
        ...evenCarefully.has(name) && often(12) && { careful: 1 }, ...example.options } };
}

/** Examples until the time is over: { made, failed: [{ name, number, why, line }], times } */
export async function search({ seconds = 60, seed = 1, from = 0, count = Infinity, only, dist, first, fresh } = {}) {
    const engine = await engineOf(dist), names = Object.entries(properties).filter(([name]) => !only || name === only).flatMap(([name, { weight }]) => Array(Math.max(1, Math.round(weight * (only ? 1 : 50)))).fill(name));
    const end = Date.now() + 1000 * seconds, failed = [], times = {}, tried = new Set();
    let number = from;
    for (const [name, example] of from || only && !examples.some(([n]) => n === only) ? [] : examples) {
        try { await properties[name].holds(exampleOf(example), engine); } catch (error) { failed.push({ name, number: "in examples.mjs", why: error.message }); }
    }
    if (failed.length) return { made: 0, failed, times, engine };
    for (; number < from + count && Date.now() < end; number++) {
        const random = ownChance(seed, number), name = random.one(names), begin = performance.now(), { make, holds } = properties[name];
        const fails = async example => { try { await holds(example, engine); } catch (error) { await engine.again(); return error.message || String(error); } };
        const example = withWays(name, make(random), random), why = await fails(example), time = times[name] ??= { count: 0, ms: 0 };
        time.count++, time.ms += performance.now() - begin;
        if (!why) try {
            if (number % 8 === 0) engine.repeat(random.some(1000));
            if (fresh) await engine.fresh();
        } catch (error) {
            // This needs the examples before, so nothing can make it smaller.
            if (failed.filter(({ name }) => name === "again").length < 3) failed.push({ name: "again", number, why: error.message });
            if (first || failed.length > 7) return { made: number - from + 1, failed, times, engine };
        }
        if (!why) continue;
        // One example for each kind of failure is enough.
        const kind = name + kindOf(why);
        if (tried.has(kind)) continue;
        tried.add(kind);
        if (first) return { made: number - from + 1, failed: [{ name, number, why }], times, engine };
        const small = await shrink(example, fails);
        failed.push({ name, number, why: small.why, before: why, line: lineOf(name, small.example) });
        if (failed.length > 7) break;
    }
    return { made: number - from, failed, times, engine };
}

if (import.meta.main ?? process.argv[1] === import.meta.filename) {
    const { values } = parseArgs({ options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, from: { type: "string", default: "0" }, count: { type: "string" }, only: { type: "string" },
        dist: { type: "string" }, first: { type: "boolean" }, fresh: { type: "boolean" } } });
    const begin = Date.now(), { made, failed, times, engine } = await search({ ...values, seconds: +values.seconds, from: +values.from, count: values.count ? +values.count : Infinity });
    for (const { name, number, why, before, line } of failed) console.log(`${name}, example ${number} of seed ${values.seed}: ${why}${before && before !== why ? ` (at first: ${before})` : ""}${line ? `\n    ${line}` : ""}`);
    console.log(`${made} examples and ${engine.count} conversions in ${((Date.now() - begin) / 1000).toFixed(1)} s, ${failed.length} failed. ${Object.entries(times).map(([name, { count, ms }]) => `${name}: ${count}, ${(ms / count).toFixed(2)} ms`).join("; ")}`);
    process.exitCode = failed.length ? 1 : 0;
}

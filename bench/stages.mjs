// node bench/stages.mjs [--smoke | --every=N]: which part of a conversion takes the time
//
// V8's profiler looks 10,000 times a second which function runs. The build writes their names into
// raster.mjs.symbols, and a function belongs to the file in native/ that defines it. Writes
// stages.json next to the other results, with the share of each stage.
import { existsSync, globSync, readFileSync, writeFileSync } from "node:fs";
import { Session } from "node:inspector/promises";
import { join } from "node:path";
import { convert } from "kotsubu";
import { folder, groups, pictures } from "./pictures.mjs";
import { scope, settings } from "./settings.mjs";

const stages = [
    ["read", /^(svg\/|vp8\/(decoder|pixels|bools|draw|smooth|state|tokens)|vp8l-(codes|colors|picture|predict|reader|rows|symbols)|alpha-reader|webp-(reader|file)|png-(reader|chunks|pixels)|apng|tiff-|zlib-reader|jpeg-(?!writer)|gif(?!-planes)|lzw|bmp|exif|complete\/)/],
    ["reduce", /^(resize|areas|lanczos|shrink|planes|gif-planes|marks|lines)/],
    ["write", /^(vp8|webp|alpha-mask|png-writer|jpeg-writer|deflate|checksums|output|over|unseen)/],
    ["rest", /^(animation|bytes|careful|codecs?|contracts|geometry|lines|memory|profile|rect|simd)\./],
];

/** The stage of every function: a definition has its name at the start of a line. */
export function stageOf(root = "native") {
    const found = new Map();
    for (const file of globSync("**/*.{c,h}", { cwd: root, exclude: ["test/**", "proofs/**"] })) {
        const stage = stages.find(([, files]) => files.test(file))?.[0];
        if (!stage) throw new Error(`bench/stages.mjs doesn't know which stage native/${file} belongs to.`);
        for (const [, name] of readFileSync(join(root, file), "utf8").matchAll(/^(\w+)\(/gm)) found.set(name, [...found.get(name) ?? [], stage]);
    }
    // The compiler adds a number to a name that several files use. Those only count if all of them are for the same.
    return name => {
        const all = new Set(found.get(name.replace(/[.\d]+$/, "")) ?? found.get(name));
        return all.size === 1 ? [...all][0] : "rest";
    };
}

if (import.meta.main) {
    const { takes, root } = scope(), stage = stageOf(), result = {}, unknown = new Map(), { format, quality, width } = settings[0], session = new Session();
    const names = readFileSync("build/wasm/raster.mjs.symbols", "utf8").trim().split("\n").map(line => line.replace(/^\d+:/, ""));
    let ours;
    session.connect();
    await session.post("Profiler.enable");
    await session.post("Profiler.setSamplingInterval", { interval: 100 });
    for (const { id, name } of groups) {
        const files = pictures.filter(p => p.group === id).filter((_, i) => takes(i)).map(p => join(folder, p.file)).filter(existsSync).map(f => new Uint8Array(readFileSync(f)));
        const run = data => convert(data, { format, quality, width, height: width }).catch(() => {}), time = { read: 0, reduce: 0, write: 0, rest: 0 };
        for (const data of files) {
            // The compiler of V8 only knows a loop after some time.
            const start = performance.now();
            do await run(data); while (performance.now() - start < 30);
            await session.post("Profiler.start");
            const from = performance.now();
            let rounds = 0;
            do { await run(data); rounds++; } while (performance.now() - from < 60);
            const { profile } = await session.post("Profiler.stop"), nodes = new Map(profile.nodes.map(n => [n.id, n.callFrame]));
            // Every picture counts as much as it takes.
            profile.samples.forEach((id, i) => {
                const { functionName: f, url } = nodes.get(id), wasm = url.startsWith("wasm:"), micros = Math.max(0, profile.timeDeltas[i]) / rounds;
                if (url === "node:inspector" || f === "(idle)") return;
                // The names are those of the main module, which is the only one for the first pictures. The others read AVIF and HEIC files.
                if (wasm) ours ??= url;
                const own = names[f.match(/^wasm-function\[(\d+)\]$/)?.[1]] ?? f, s = !wasm ? "rest" : url === ours ? stage(own) : "read";
                time[s] += micros;
                if (wasm && s === "rest") unknown.set(own, (unknown.get(own) ?? 0) + micros);
            });
        }
        const all = Object.values(time).reduce((a, b) => a + b, 0);
        result[id] = Object.fromEntries(Object.entries(time).map(([s, t]) => [s, +(t / all).toFixed(3)]));
        console.log(name.padEnd(22), Object.entries(result[id]).map(([s, share]) => `${s} ${(100 * share).toFixed(0)}%`).join("  "));
    }
    writeFileSync(join(root, "stages.json"), JSON.stringify(result, null, 1) + "\n");
    console.log("Most time without a stage:", [...unknown].sort((a, b) => b[1] - a[1]).slice(0, 12).map(([f, t]) => `${f} ${(t / 1000).toFixed(1)} ms`).join(", "));
}

// node bench/stages.mjs [--smoke | --every=N]: which part of a conversion takes the time
//
// V8's profiler looks 10,000 times a second which function runs. The build writes their names into
// raster.mjs.symbols, and a function belongs to the file in native/ that defines it. Writes
// stages.json next to the other results, with the share of each stage.
import { globSync, readFileSync, writeFileSync } from "node:fs";
import { Session } from "node:inspector/promises";
import { join } from "node:path";
import { convert } from "kotsubu";
import { folder, groups } from "./pictures.mjs";
import { scope, settings } from "./settings.mjs";

const stages = [
    ["read", /^(svg\/|vp8\/(decoder|pixels|bools|draw|smooth|state|tokens)|vp8l-(codes|colors|picture|predict|reader|rows|symbols)|alpha-reader|webp-(reader|file)|png-(reader|chunks|pixels)|apng|tiff-|zlib-reader|jpeg-(?!writer)|gif(?!-planes)|frame-sum|lzw|bmp|exif|complete\/)/],
    ["reduce", /^(resize|areas|lanczos|strips|finish|shrink|planes|gif-planes|marks|lines|slack)/],
    ["write", /^(vp8|webp|alpha-mask|png-writer|jpeg-writer|deflate|checksums|output|over|unseen)/],
    ["rest", /^(animation|bytes|careful|codecs?|contracts|geometry|lines|memory|profile|rect|simd)\./],
];

/**
 * The stage of every function, or nothing if it isn't known. A definition has its name at the start of a line, or it comes
 * from a macro like LOOPS(whole_colors, WHOLE_COLORS), which can add something to the name.
 */
export function stageOf(root = "native") {
    const found = new Map(), words = new Map(), add = (map, name, stage) => map.set(name, (map.get(name) ?? new Set()).add(stage));
    for (const file of globSync("**/*.{c,h}", { cwd: root, exclude: ["test/**", "proofs/**"] })) {
        const stage = stages.find(([, files]) => files.test(file))?.[0];
        if (!stage) throw new Error(`bench/stages.mjs doesn't know which stage native/${file} belongs to.`);
        const text = readFileSync(join(root, file), "utf8");
        for (const [, name] of text.matchAll(/^(?:[A-Z]\w*\()?([a-z]\w*)[(,]/gm)) add(found, name, stage);
        for (const [word] of text.matchAll(/\b[a-z]\w*/g)) add(words, word, stage);
    }
    // The compiler adds a number to a name that several files use. Those only count if all of them are for the same.
    const only = all => all?.size === 1 ? [...all][0] : undefined;
    return name => {
        const parts = name.replace(/\.\d+$/, "").split("_"), starts = parts.map((_, i) => parts.slice(0, parts.length - i).join("_"));
        for (const start of [...starts, name.replace(/[.\d]+$/, "")]) if (found.has(start)) return only(found.get(start));
        return only(words.get(starts.find(start => words.has(start))));
    };
}

if (import.meta.main) {
    const { chosen, root } = scope(), stage = stageOf(), result = {}, unknown = new Map(), missed = [], { format, quality, width } = settings[0], session = new Session();
    const names = readFileSync("build/wasm/raster.mjs.symbols", "utf8").trim().split("\n").map(line => line.replace(/^\d+:/, ""));
    let ours;
    session.connect();
    await session.post("Profiler.enable");
    await session.post("Profiler.setSamplingInterval", { interval: 100 });
    for (const { id, name } of groups) {
        const files = chosen.filter(p => p.group === id).map(p => new Uint8Array(readFileSync(join(folder, p.file))));
        const run = data => convert(data, { format, quality, width, height: width }).catch(() => {}), time = { read: 0, reduce: 0, write: 0, rest: 0 };
        let lost = 0;
        for (const data of files) {
            // The compiler of V8 only knows a loop after some time.
            const start = performance.now();
            do await run(data); while (performance.now() - start < 30);
            await session.post("Profiler.start");
            const from = performance.now();
            let rounds = 0;
            do { await run(data); rounds++; } while (performance.now() - from < 60);
            const { profile } = await session.post("Profiler.stop"), nodes = new Map(profile.nodes.map(n => [n.id, { ...n.callFrame }]));
            for (const { id, children = [] } of profile.nodes) for (const child of children) nodes.get(child).caller = nodes.get(id);
            // The names are those of the main module, which is the only one for the first pictures. The others read AVIF and HEIC files.
            const nameOf = ({ functionName: f }) => names[f.match(/^wasm-function\[(\d+)\]$/)?.[1]] ?? f, inWasm = node => node?.url.startsWith("wasm:");
            ours ??= [...nodes.values()].find(inWasm)?.url;
            // Some names belong to several stages, like malloc. Then the caller says which one it is.
            const stageAt = node => node.stage ??= !inWasm(node) ? "rest" : node.url !== ours ? "read" : stage(nameOf(node)) ?? (inWasm(node.caller) ? stageAt(node.caller) : "unknown");
            // Every picture counts as much as it takes.
            profile.samples.forEach((id, i) => {
                const node = nodes.get(id), micros = Math.max(0, profile.timeDeltas[i]) / rounds;
                if (node.url === "node:inspector" || node.functionName === "(idle)") return;
                const s = stageAt(node);
                time[s === "unknown" ? "rest" : s] += micros;
                if (s !== "unknown") return;
                lost += micros;
                unknown.set(nameOf(node), (unknown.get(nameOf(node)) ?? 0) + micros);
            });
        }
        const all = Object.values(time).reduce((a, b) => a + b, 0);
        if (lost > all * 0.05) missed.push(name);
        result[id] = Object.fromEntries(Object.entries(time).map(([s, t]) => [s, +(t / all).toFixed(3)]));
        console.log(name.padEnd(22), Object.entries(result[id]).map(([s, share]) => `${s} ${(100 * share).toFixed(0)}%`).join("  "));
    }
    writeFileSync(join(root, "stages.json"), JSON.stringify(result, null, 1) + "\n");
    console.log("Functions whose stage isn't known:", [...unknown].sort((a, b) => b[1] - a[1]).slice(0, 12).map(([f, t]) => `${f} ${(t / 1000).toFixed(1)} ms`).join(", "));
    if (missed.length) throw new Error(`Such functions take more than 5% of the time: ${missed.join(", ")}`);
}

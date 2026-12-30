import { CLEAN, DRAW, belowAvif, convert, convertSvg } from "./core.mjs";
import { readAvif, writeAvif, readHeic } from "./render.mjs";
import { choose } from "./choose.mjs";
import { qualityFor } from "./pick.mjs";
import { bounded, fitHeight, fitWidth } from "./geometry.mjs";
import { jpegStart } from "./policy.mjs";
import { shorterVector } from "./vector.mjs";
import { nativeMovie } from "./sequence.mjs";

export function createOptimizer(m, writes) {
    // What measure() writes: the first of these takes the least time, and knows animations.
    const quickest = ["webp", "png", "jpeg", "avif"].find(format => writes.has(format));

    // `needed` says what an SVG file becomes.
    async function candidate(run, bytes, kind, p, needed) {
        // With `moving`, an animation gets other options than a still picture. Then the status is 409.
        const movie = p.format === "avif" && (p.moving?.format ?? "avif") === "avif";
        let output;
        if (kind === "svg") {
            output = await run(["core"], ({ core }) => convertSvg(core, bytes, p, needed));
            if (output.vector) output.vector = shorterVector(output.vector) ?? output.vector;
        } else if (kind === "avif") {
            output = await run(["core", "avifRead"], ({ core, avifRead }) => readAvif(core, avifRead, bytes, p));
            if (output.status === 409 && movie)
                output = await run(["core", "avifRead", "avif"], ({ core, avifRead, avif }) => readAvif(core, avifRead, bytes, p, avif));
        } else if (kind === "heic") {
            output = await run(["core", "heic"], ({ core, heic }) => readHeic(core, heic, bytes, p));
        } else {
            // The readers of JPEG files want the start marker at once.
            const file = kind === "jpeg" ? bytes.subarray(jpegStart(bytes)) : bytes;
            output = await run(["core"], ({ core }) => convert(core, file, kind, p));
            if (output.status === 409 && movie)
                output = await run(["core", "avif"], ({ core, avif }) => nativeMovie(core, bytes, kind, p, avif));
        }
        if (output.kind === "rgba") {
            const raw = output, quality = p.format === "auto" ? qualityFor("avif", p) : p.quality;
            output = { ...await run(["avif"], ({ avif }) => writeAvif(avif, raw, { ...p, quality })), vector: raw.vector, safe: raw.safe };
            const size = output.data?.length;
            if (p.format === "auto" && raw.most && size > raw.most) {
                const { data, kind } = await run(["core"], ({ core }) => belowAvif(core, raw, p, size));
                if (data?.length) output = { ...output, data, kind };
            }
        }
        return output;
    }

    // The size of a result follows from that of the source. Convert to a tiny
    // one only to check the file and to count its frames.
    async function measure(run, bytes, kind, p) {
        if (kind === "svg") return run(["core"], ({ core }) => convertSvg(core, bytes, p, 0));
        const result = await candidate(run, bytes, kind, { ...p, format: quickest, quality: 1, width: 32, height: 32 });
        if (result.status) return result;
        const { originalWidth: w, originalHeight: h } = result;
        const x = bounded(w, p.width), y = bounded(h, p.height);
        return { ...result, width: fitWidth(w, h, x, y), height: fitHeight(w, h, x, y) };
    }

    async function attempt(work, p) {
        const refused = new Set();
        const use = (names, work) => m.use(names, work, refused);
        let result;
        try {
            result = await work(use, p);
        } catch (cause) {
            result = { status: 500, cause };
        }
        m.done();
        if (!refused.size || ![413, 422, 500].includes(result.status)) return result;
        // The common module can work with less memory. This is slower.
        if (refused.has("core") && !p.careful) return attempt(work, { ...p, careful: true });
        return { ...result, status: 413 };
    }

    return async function run(bytes, kind, p, operation) {
        if (operation === "metadata") return attempt((use, p) => measure(use, bytes, kind, p), p);
        const minimize = operation === "optimize";
        const needed = !minimize ? DRAW : p.format === "svg" ? CLEAN : DRAW | CLEAN;
        // Without `formats`, all of them are fine.
        const shown = format => p.formats?.includes(format) ?? true;
        let result = await attempt((use, p) => candidate(use, bytes, kind, p, needed), p);
        if (p.moving && result.status === 409) result = await attempt((use, p) => candidate(use, bytes, kind, p, needed), p.moving);
        if (!minimize) return result;

        const original = { data: bytes, kind, path: "source" };
        if (kind !== "svg") {
            // Also keep a picture that is too large to convert.
            if ([409, 413].includes(result.status) && shown(kind)) return original;
            return result.status || !shown(kind) ? result : choose(original, result);
        }
        // A drawing that needs too much memory can still become a shorter one.
        if (result.status === 413 && !result.vector && shown("svg"))
            result = await attempt((use, p) => candidate(use, bytes, kind, p, CLEAN), p);
        const files = result.vector && shown("svg") ? [{ data: result.vector, kind: "svg", path: "vector" }] : [];
        if (result.data?.length) files.push(result);
        // The source may hold scripts or links to other files.
        if (result.safe && shown("svg")) files.unshift(original);
        return files.length ? files.reduce(choose) : result;
    };
}

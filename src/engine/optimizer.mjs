import { CLEAN, DRAW, convert, convertSvg } from "./core.mjs";
import { readAvif, writeAvif, readHeic } from "./render.mjs";
import { choose } from "./choose.mjs";
import { bounded, fitHeight, fitWidth } from "./geometry.mjs";
import { jpegStart } from "./policy.mjs";
import { shorterVector } from "./vector.mjs";
import { nativeMovie } from "./sequence.mjs";

export function createOptimizer(m) {
    // `needed` says what an SVG file becomes.
    async function candidate(run, bytes, kind, p, budget, needed) {
        const common = p.format === "avif" ? ["core", "avif"] : ["core"];
        const use = (more, work) => run([...common, ...more], work);
        let output;
        if (kind === "svg") {
            output = await use([], ({ core }) => convertSvg(core, bytes, p, needed));
            if (output.vector) output.vector = shorterVector(output.vector) ?? output.vector;
        } else if (kind === "avif") {
            output = await use(["avif"], ({ core, avif }) => readAvif(core, avif, bytes, p, budget));
        } else if (kind === "heic") {
            output = await use(["heic"], ({ core, heic }) => readHeic(core, heic, bytes, p, budget));
        } else {
            // The readers of JPEG files want the start marker at once.
            const file = kind === "jpeg" ? bytes.subarray(jpegStart(bytes)) : bytes;
            output = await use([], ({ core }) => convert(core, file, kind, p, budget));
            if (output.status === 409 && p.format === "avif")
                output = await use([], ({ core, avif }) => nativeMovie(core, bytes, kind, p, avif));
        }
        if (output.kind === "rgba") {
            // The encoder can need a lot of memory, and this module had enough.
            m.trim("core");
            const encoded = await run(["avif"], ({ avif }) => writeAvif(avif, output, p.quality));
            output = { ...encoded, vector: output.vector, safe: output.safe };
        }
        return output;
    }

    // The size of a result follows from that of the source. Convert to a tiny
    // one only to check the file and to count its frames.
    async function measure(run, bytes, kind, p) {
        if (kind === "svg") return run(["core"], ({ core }) => convertSvg(core, bytes, p, 0));
        const result = await candidate(run, bytes, kind, { ...p, format: "webp", quality: 1, width: 32, height: 32 }, 0);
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
        // Only the WebP animation writer may stop when the original wins.
        const budget = minimize && kind === "gif" && p.format === "webp" ? bytes.length : 0;
        const needed = !minimize ? DRAW : p.format === "svg" ? CLEAN : DRAW | CLEAN;
        let result = await attempt((use, p) => candidate(use, bytes, kind, p, budget, needed), p);
        if (!minimize) return result;

        const original = { data: bytes, kind, path: "source" };
        if (kind !== "svg") {
            // Also keep a picture that is too large to convert.
            if ([204, 409, 413].includes(result.status)) return original;
            return result.status ? result : choose(original, result);
        }
        // A drawing that needs too much memory can still become a shorter one.
        if (result.status === 413 && !result.vector)
            result = await attempt((use, p) => candidate(use, bytes, kind, p, 0, CLEAN), p);
        const files = result.vector ? [{ data: result.vector, kind: "svg", path: "vector" }] : [];
        if (result.data?.length) files.push(result);
        // The source may hold scripts or links to other files.
        if (result.safe) files.unshift(original);
        return files.length ? files.reduce(choose) : result;
    };
}

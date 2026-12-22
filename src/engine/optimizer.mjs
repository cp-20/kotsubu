import { convert } from "./core.mjs";
import { auxiliary, readAvif, writeAvif, readHeic } from "./render.mjs";
import { choose } from "./choose.mjs";
import { simpleVector } from "./vector.mjs";
import { nativeMovie } from "./sequence.mjs";

export function createOptimizer(m) {
    async function candidate(bytes, kind, p, budget, vectorOnly) {
        const v = vectorOnly ? undefined : await m.core.get();
        const av = p.format === "avif" ? await m.avif.get() : undefined;
        let output;
        if (kind === "svg") {
            if (!vectorOnly && p.width === p.height && p.width > 0 && p.width <= 128 &&
                bytes.length <= 32768 && bytes[0] === 60 && bytes[1] === 115) {
                // Keep a valid fast-render result even if it will not be
                // selected; success also proves membership of the static subset.
                output = convert(v, bytes, kind, p);
                if (output.data) {
                    output.safe = true;
                    output.vector = simpleVector(bytes);
                }
            }
            if (!output?.data) {
                output = auxiliary(v, await m.rare.get(), bytes, kind, p, budget, vectorOnly);
                if (output.vector) {
                    const shorter = simpleVector(output.vector, true);
                    if (shorter) output.vector = shorter;
                    if (vectorOnly) output = { data: output.vector, kind: "svg", path: "vector", safe: output.safe };
                }
            }
        } else if (kind === "bmp") {
            output = auxiliary(v, await m.rare.get(), bytes, kind, p, budget);
        } else if (kind === "avif") {
            output = readAvif(v, await m.avif.get(), bytes, p, budget);
        } else if (kind === "heic") {
            output = readHeic(v, await m.heic.get(), bytes, p, budget);
        } else {
            output = convert(v, bytes, kind, p, budget);
            // An acTL before IDAT must not silently become a still.
            if (kind === "png" && output.status === 416 && !m.rare) return { status: 415 };
            if (kind === "png" && output.status === 416)
                output = auxiliary(v, await m.rare.get(), bytes, kind, p, budget, false, av, output.orientation);
            else if (output.status === 409 && (kind === "gif" || kind === "webp") &&
                (av || p.format === "png"))
                output = nativeMovie(v, bytes, kind, p, av);
        }
        if (output.kind === "rgba") {
            const encoded = writeAvif(av, output, p.quality);
            if (!encoded.data && output.vector) return { ...encoded, vector: output.vector, safe: output.safe };
            output = encoded;
        }
        return output;
    }

    return async function run(bytes, kind, p, operation) {
        const metadata = operation === "metadata";
        const minimize = operation === "optimize";
        const original = { data: bytes, kind, path: "source" };
        let failed = false;
        try {
            // Only the WebP animation writer may stop when the original wins.
            const budget = minimize && kind === "gif" && p.format === "webp" ? bytes.length : 0;
            const result = metadata && kind === "svg"
                ? auxiliary(undefined, await m.rare.get(), bytes, kind, { ...p, format: "json" }, 0)
                : await candidate(bytes, kind, p, budget, p.format === "svg");

            if (!minimize) return result;
            if (kind !== "svg" && (result.status === 409 || result.status === 204)) return original;
            if (result.status && !result.vector) return result;

            let best = original;
            if (result.vector) best = choose(best, { data: result.vector, kind: "svg", path: "vector" });
            if (result.data) best = choose(best, result);
            // XML accepted for rasterization isn't necessarily safe to return.
            if (best === original && kind === "svg" && !result.safe)
                return { status: result.status === 413 ? 413 : 415 };
            return best;
        } catch (cause) {
            failed = true;
            return { status: 500, cause };
        } finally {
            m.done(failed);
        }
    };
}

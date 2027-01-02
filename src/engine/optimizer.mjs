import { MAX_INPUT_BYTES, SURE_BYTES } from "../errors.mjs";
import { CLEAN, DRAW, belowAvif, convert, convertLarge, convertSvg, repack } from "./core.mjs";
import { readAvif, still, writeAvif } from "./render.mjs";
import { choose } from "./choose.mjs";
import { choices, optionIn, room } from "./options.mjs";
import { qualityFor, staysWebp } from "./pick.mjs";
import { bounded, fitHeight, fitWidth, partSide } from "./geometry.mjs";
import { jpegStart } from "./policy.mjs";
import { shorterVector } from "./vector.mjs";
import { placeholder, smallBounds } from "./placeholder.mjs";
import { measureMovie, nativeFrame, nativeMovie } from "./sequence.mjs";
import { upTo } from "./frame.mjs";
import { Arriving, LARGE, LEAST, follow } from "./arriving.mjs";
import { several } from "./input.mjs";
import { inParts } from "./share.mjs";
import { steps } from "./steps.mjs";

// With the usual time, a JPEG source with more bytes isn't repacked, however many pixels it has. On an EPYC 9V74, up to
// `quickly` takes 1.5 ms and at most 2.6, and up to `alone`, where nothing else happens, at most 5.
const quickly = 70_000, alone = 90_000;
// These can be animations, which the common module reads.
const moves = new Set(["gif", "webp", "png"]);
const [, fast, small] = choices.effort.keys(), always = choices.lossless.indexOf(true);

export function createOptimizer(m, writes, share) {
    // What measure() writes: the first of these takes the least time, and knows animations.
    const quickest = ["webp", "png", "jpeg", "avif"].find(format => writes.has(format));

    // `needed` says what an SVG file becomes.
    async function candidate(run, bytes, kind, p, needed) {
        // With `moving`, an animation gets other options than a still picture. Then the status is 409.
        const movie = p.format === "avif" && (!p.moving || (p.moving.format === "avif" && !p.moving.instead));
        let output;
        if (kind === "svg") {
            output = await run(["core"], ({ core }) => convertSvg(core, bytes, p, needed));
            if (output.vector) output.vector = shorterVector(output.vector) ?? output.vector;
        } else if (kind === "avif") {
            output = await run(["core", "avifRead"], ({ core, avifRead }) => readAvif(core, avifRead, bytes, p));
            if (output.status === 409 && movie)
                output = await run(["core", "avifRead", "avif"], ({ core, avifRead, avif }) => readAvif(core, avifRead, bytes, p, avif));
        } else if (kind === "heic") {
            // Other threads can help if this is one of several.
            const shared = p.careful ? undefined : await share?.(bytes, p, (heic, at) => run(["core"], ({ core }) => still(core, heic, at, p)));
            output = shared ?? await run(["core", "heic"], ({ core, heic }) => {
                const got = bytes.length >= LEAST && !p.careful && inParts(heic, bytes, p);
                if (!got) return readAvif(core, heic, bytes, p);
                try { return got.make(core, p); } finally { got.end(); }
            });
        } else if (p.part && !p.part.still) {
            output = await run(["core"], ({ core }) => nativeFrame(core, bytes, kind, p, p.part.index));
        } else {
            // The readers of JPEG files want the start marker at once.
            const file = kind === "jpeg" ? bytes.subarray(jpegStart(bytes)) : bytes;
            output = await run(["core"], ({ core }) => (kind === "jpeg" && file.length >= LARGE && !p.careful && convertLarge(core, file, p)) || convert(core, file, kind, p));
            if (output.status === 409 && movie)
                output = await run(["core", "avif"], ({ core, avif }) => nativeMovie(core, bytes, kind, p, avif));
        }
        return written(run, output, p);
    }

    // The module for AVIF files writes what the reader has made for it. Everything else is a file already.
    async function written(run, output, p) {
        if (output.kind === "rgba" && !p.pixels) {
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

    // The size of a result follows from that of the source.
    function sizeOf(w, h, p) {
        if (p.place) return { width: bounded(partSide(w, h, p.width, p.height), p.width), height: bounded(partSide(h, w, p.height, p.width), p.height) };
        const x = bounded(w, p.width), y = bounded(h, p.height);
        return { width: fitWidth(w, h, x, y), height: fitHeight(w, h, x, y) };
    }

    // Convert a still picture to a tiny
    // one only to check the file.
    async function measure(run, bytes, kind, p) {
        if (kind === "svg") return run(["core"], ({ core }) => convertSvg(core, bytes, p, 0));
        const tiny = { ...p, format: quickest, quality: 1, width: 32, height: 32, place: undefined, measures: true };
        // To draw all frames of an animation could take seconds. The common module doesn't write AVIF files, so its status is 409 for them.
        let result = moves.has(kind) ? await run(["core"], ({ core }) => convert(core, bytes, kind, { ...tiny, format: "avif" })) : await candidate(run, bytes, kind, tiny);
        if (result.status === 409) result = await run(["core"], ({ core }) => measureMovie(core, bytes, kind, tiny));
        if (result.status) return result;
        const { originalWidth: w, originalHeight: h } = result;
        return { ...result, ...sizeOf(w, h, p) };
    }

    // `again.first` is the common module of the first attempt, if the careful one can still use it.
    async function attempt(work, p, again = { keeps: !p.careful, large: p.large }) {
        const refused = new Set();
        const use = (names, work) => m.use(names, work, refused, again);
        let result;
        try {
            result = await work(use, p);
        } catch (cause) {
            result = { status: 500, cause };
        }
        const failed = [413, 422, 500].includes(result.status), less = failed && refused.has("core");
        // The common module can work with less memory. This is slower.
        if (less && !p.careful) return attempt(work, { ...p, careful: true }, { first: again.first });
        m.done(again.first, p.large);
        // Only a new instance surely has all of its memory in one piece. Nothing stays for a fourth attempt.
        if (less && again.first) return attempt(work, p, {});
        return failed && refused.size ? { ...result, status: 413 } : result;
    }

    // A JPEG source with other scans and codes, but the same pixels: the smaller one of it and `best`, which is the
    // source or a new encoding
    async function repacked(bytes, best, p, effort, most) {
        if (effort === fast || bytes.length > most * room(p.ways)) return best;
        // This is new code for the same file, so nothing is lost if it fails.
        const packed = await attempt((use, p) => p.careful ? { status: 413 } : use(["core"], ({ core }) => repack(core, bytes.subarray(jpegStart(bytes)), p.ways)), p);
        return packed.status ? best : choose(best, packed);
    }

    // A source that is still coming, or nothing if only all of its bytes together are enough
    async function arriving(source, kind, p) {
        const { needs, start, alone } = steps[kind], { size } = source, other = { again: new Uint8Array(0) }, output = await m.hold(needs(p), async (found, moves) => {
            const machine = start(found, p, source), got = machine ? await follow(source, machine, moves) : other;
            if (!got.make) return got;
            try {
                return await attempt((use, p) => use(["core"], ({ core }) => got.make(core, p)), p);
            } finally {
                got.end();
            }
        // A file that can't be here as a whole has no other way.
        }, { size, alone, others: several(), waits: size > (source.waits ? SURE_BYTES : MAX_INPUT_BYTES) }) ?? other;
        return output.again ? output : attempt((use, p) => written(use, output, p), p);
    }

    async function run(bytes, kind, p, operation) {
        if (bytes instanceof Arriving) {
            const result = await arriving(bytes, kind, p);
            if (!result.again) return result;
            bytes = await bytes.all(result.again);
        }
        if (bytes.length > SURE_BYTES) p = { ...p, large: true };
        if (operation === "metadata") return attempt((use, p) => measure(use, bytes, kind, p), p);
        // One frame of an animation is another picture than the source, so that is never the result.
        const part = p.frame === undefined ? undefined : upTo(bytes, kind, p.frame);
        if (part) ({ bytes } = part), p = { ...p, part };
        if (operation === "placeholder") {
            // With the quality 100, pixels have a whole profile instead of numbers for their colors.
            const small = { ...p, ...smallBounds(p), format: "rgba", quality: 80, pixels: true };
            const result = await attempt((use, p) => candidate(use, bytes, kind, p, DRAW), small);
            return result.status ? result : attempt(async use => ({
                ...await use(["core"], ({ core }) => placeholder(core, result, p)), ...sizeOf(result.originalWidth, result.originalHeight, p),
            }), p);
        }
        const minimize = operation === "optimize" && !part;
        const needed = !minimize ? DRAW : p.format === "svg" ? CLEAN : DRAW | CLEAN;
        // Without `formats`, all of them are fine.
        const shown = format => p.formats?.includes(format) ?? true;
        const original = { data: bytes, kind, path: "source" }, effort = optionIn(p.ways, "effort");
        // A baseline file has to stay one. The code for this is in the part that writes JPEG files.
        const packs = minimize && kind === "jpeg" && writes.has("jpeg") && p.format !== "baseline-jpeg" && shown("jpeg");
        // The levels of a JPEG file take fewer bytes than its pixels in any lossless file.
        if (packs && optionIn(p.ways, "lossless") === always && !p.width && !p.height) return repacked(bytes, original, p, effort, alone);
        const work = (use, p) => candidate(use, bytes, kind, p, needed);
        let result = await attempt(work, p);
        if (p.moving && result.status === 409) {
            const { instead } = p.moving, refuses = instead?.format === "webp" ? (...numbers) => staysWebp(kind, bytes.length, room(p.ways), ...numbers) : undefined;
            result = await attempt(work, { ...p.moving, refuses });
            // Too large for an AVIF file, or it should be another one: see pick.mjs.
            if (instead && result.status === 413) result = await attempt(work, instead);
        }
        if (!minimize || result.moves) return result;
        // Another file of the source can't take the place of a part of it.
        if (p.place && (result.status || partSide(result.originalWidth, result.originalHeight, p.width, p.height) !== result.originalWidth ||
            partSide(result.originalHeight, result.originalWidth, p.height, p.width) !== result.originalHeight)) return result;

        if (kind !== "svg") {
            // Also keep a picture that is too large to convert.
            const failed = [409, 413].includes(result.status);
            if (!shown(kind) || (result.status && !failed)) return result;
            const best = failed ? original : choose(original, result);
            // Repacking hardly ever saves more than a third. If a new encoding is much smaller, it wins.
            if (!packs || (best !== original && (effort !== small || 2 * best.data.length < bytes.length))) return best;
            return repacked(bytes, best, p, effort, quickly);
        }
        // A drawing that needs too much memory can still become a shorter one.
        if (result.status === 413 && !result.vector && shown("svg"))
            result = await attempt((use, p) => candidate(use, bytes, kind, p, CLEAN), p);
        const files = result.vector && shown("svg") ? [{ data: result.vector, kind: "svg", path: "vector" }] : [];
        if (result.data?.length) files.push(result);
        // The source may hold scripts or links to other files.
        if (result.safe && shown("svg")) files.unshift(original);
        return files.length ? files.reduce(choose) : result;
    }
    /** How many bytes such a file can have if its start is enough to begin with it, and otherwise nothing. Everything else compares the result with the source, which has to be there then. */
    run.begins = (kind, p, operation, size) => operation === "convert" && size >= steps[kind]?.least && steps[kind].fits(p) ? steps[kind].most ?? MAX_INPUT_BYTES : undefined;
    return run;
}

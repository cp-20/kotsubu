// A long search for pictures that we write in a wrong way: random still pictures, most of them like real ones, in random files and with all options.
//   node writing.mjs [--seconds 60] [--seed 1] [--from N --count 1] [--dist FOLDER] [--only KIND] [--own-size]
// Each example has a number of its own, so --from and --count repeat it, and SAVE=FOLDER keeps its files.
//
// - Files without losses have exactly the pixels, for libwebp and libpng, too. Other readers find nothing to complain about.
// - loss.mjs looks for a way to compare each lossy file with its source, by the rules of native/proofs/Spec/Loss.lean. The samples of the file, and the planes
//   of a source with losses, come from native/proofs/Judge.lean. Here, nobody checks the way that was found: judge.mjs does that, with fewer files.
// - The options do what docs/api.md says about them.
import { execFile, fork } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { parseArgs, promisify } from "node:util";
import sharp from "sharp";
import { engineOf } from "../../../test/properties/engine.mjs";
import { fileOf } from "../../../test/properties/files.mjs";
import { picture, seen } from "../../../test/properties/pictures.mjs";
import { compare, planesOf, valuesOf } from "./loss.mjs";
import { scenes } from "./lifelike.mjs";
import { ownChance } from "./sources.mjs";

const { values: args } = parseArgs({ options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, from: { type: "string", default: "0" }, count: { type: "string" }, dist: { type: "string" }, only: { type: "string" }, "own-size": { type: "boolean" } } });
const run = promisify(execFile), program = new URL("../../../build/native/lake/bin/judge", import.meta.url).pathname, cpus = Number(process.env.CPUS) || availableParallelism();
const isJpeg = format => format.endsWith("jpeg"), hex = p => (p >>> 0).toString(16).padStart(8, "0");

/* ---- Examples ---- */

function make(random) {
    const { one, some, often, between } = random, kind = args.only ?? one(["photo", "photo", "photo", "screen", "screen", "chart", "stamp", "gradient", "any", "any"]), most = often(6) ? 400 : 150;
    const size = often(12) ? [between(1, 24), between(1, 24)] : [between(12, most), between(12, most)], made = kind === "any" ? picture(random, { most: 12000 }) : scenes[kind](random, ...size), opaque = made.pixels.every(p => p >= 0xff000000);
    const source = one([() => ({ kind: "png" }), () => ({ kind: "png" }), () => ({ kind: one(["png", "gif", "webp"]) }),
        ...Array(3).fill(() => ({ kind: "jpeg", quality: between(50, 98), chromaSubsampling: one(["4:2:0", "4:2:0", "4:4:4"]), progressive: often(30), mozjpeg: often(30) })),
        ...Array(2).fill(() => ({ kind: "lossy webp", quality: between(50, 98), effort: some(5), ...often(40) && { own: true } }))])();
    const format = one(["webp", "webp", "webp", "webp", "jpeg", "jpeg", "jpeg", "baseline-jpeg", "png"]), options = { format, quality: one([between(30, 100), between(30, 100), 80, 90, 95, 100]), effort: one(["balanced", "balanced", "fast", "small"]), colors: one(["auto", "auto", "simple", "fine"]) };
    if (format === "webp") options.lossless = one(["auto", "auto", "auto", true, false]);
    if (often(35)) options.width = Math.max(1, Math.round(made.w * between(20, 99) / 100));
    // With --own-size, most are JPEG files that become JPEG files of the same size with a high quality.
    if (args["own-size"] && opaque && often(80)) {
        Object.assign(source, { kind: "jpeg", quality: between(50, 98), chromaSubsampling: one(["4:2:0", "4:2:0", "4:4:4"]), progressive: often(30), mozjpeg: often(30) }), delete source.effort, delete source.own;
        Object.assign(options, { format: one(["jpeg", "jpeg", "baseline-jpeg"]), quality: between(90, 100) }), delete options.width, delete options.lossless;
    }
    if (source.kind === "jpeg" && !opaque) source.kind = "png";
    return { kind, source, options, ...made };
}

/* ---- What is true for each result ---- */

const words = data => new Uint32Array(data.buffer.slice(data.byteOffset, data.byteOffset + data.byteLength));
/** The pixels that another reader sees. It stops at the smallest mistake in a file. */
async function other(data) {
    const { data: raw, info } = await sharp(data, { failOn: "warning" }).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    return { w: info.width, h: info.height, pixels: words(raw) };
}
const bytesOf = ({ w, h, pixels }) => ({ w, h, pixels: new Uint8Array(pixels.buffer, pixels.byteOffset, pixels.byteLength) });
const onWhite = pixels => pixels.map(p => { const a = p >>> 24, over = k => Math.round(((p >>> k & 255) * a + 255 * (255 - a)) / 255); return (0xff000000 | over(16) << 16 | over(8) << 8 | over(0)) >>> 0; });
const chunks = file => { const all = []; for (let at = 12; at + 8 <= file.length;) { all.push(file.toString("latin1", at, at + 4)); at += 8 + file.readUInt32LE(at + 4); at += at & 1; } return all; };
/** How a JPEG file is made: its components, whether each pixel has a color, the scans and which of them refine levels */
function formOf(file) {
    const found = { scans: 0, refining: 0 };
    for (let at = 2; file[at + 1] !== 0xd9;) {
        const marker = file[at + 1], end = at + 2 + file.readUInt16BE(at + 2);
        if (marker === 0xc0 || marker === 0xc2) Object.assign(found, { progressive: marker === 0xc2, parts: file[at + 9], shared: file[at + 9] === 3 && file[at + 11] === 0x22 });
        at = end;
        if (marker !== 0xda) continue;
        found.scans++, found.refining += file[end - 1] >> 4 > 0;
        while (file[at] !== 255 || file[at + 1] === 0) at++;
    }
    return found;
}
function same(a, b, w, what) {
    if (a.length !== b.length) throw new Error(`${what}: ${a.length} pixels instead of ${b.length}`);
    const at = a.findIndex((p, i) => p !== b[i]);
    if (at >= 0) throw new Error(`${what}: pixel (${at % w}, ${Math.floor(at / w)}) is ${hex(a[at])} instead of ${hex(b[at])}, and ${a.filter((p, i) => p !== b[i]).length} differ`);
}
/** Brightness of the pixels, and colors of the planes */
function together({ w, h, pixels }, planes) {
    const bright = (r, g, b) => 0.299 * r + 0.587 * g + 0.114 * b, levels = new Float64Array(3 * w * h);
    for (let i = 0; i < w * h; i++) {
        const own = planes.levels.subarray(3 * i, 3 * i + 3), by = bright(...pixels.subarray(4 * i, 4 * i + 3)) - bright(...own);
        for (let k = 0; k < 3; k++) levels[3 * i + k] = own[k] + by;
    }
    return { ...planes, levels };
}
/** Results that aren't in the limits, and we know why: LossPlanes.lean describes our readers a bit too narrowly.
 *  - Next to very strong colors, some small JPEG files have the brightness of the pixels and the colors of the planes.
 *  - A lossy WebP file has room beyond black and white, and beyond the strongest colors. A smaller picture can use that room, and the planes of the
 *    definition end before it.
 *  - A smaller JPEG file from a lossy WebP file has the pixels of the smaller planes, because its writer looks at pixels.
 *  - Of small JPEG files with odd sides, our reader takes all samples, also if fewer would be enough. The definition takes as few as possible. */
function whyBeyond({ kind, options, w, h }, want, own, file, quality) {
    if (compare(together(want, own), file, quality).need <= 1) return "brightness of the pixels and colors of the planes";
    const shown = { w: own.w, h: own.h, pixels: Uint8Array.from({ length: 4 * own.w * own.h }, (_, i) => i % 4 === 3 ? 255 : Math.round(Math.max(0, Math.min(255, own.levels[3 * (i >> 2) + i % 4])))) };
    if (kind === "lossy webp" && isJpeg(options.format) && options.width && compare(shown, file, quality).need <= 1) return "pixels of the smaller planes";
    // A sample of 0 or 255 in a JPEG file already stands for everything beyond.
    if (options.format === "webp" && options.width && compare(own, { ...file, planes: file.planes.map(plane => ({ ...plane, value: plane.value.map(v => Math.max(0, Math.min(255, v))) })) }, quality).need <= 1) return "beyond the range of the planes";
    if (kind === "jpeg" && options.width && w * h <= 512 * 512 && (w | h) & 1 && 2 * file.w <= w + 1 && 2 * file.h <= h + 1) return "all samples of a small photo";
}
/** Does "auto" keep one color for 2 × 2 pixels because the source is a JPEG file of the same size that has no more? */
const keepsShared = (source, { width }, w) => source.kind === "jpeg" && source.chromaSubsampling === "4:2:0" && (!width || width === w);
/** The quality whose limits a lossy file has to keep: docs/correctness.md. Nothing is promised for "fast". */
const promised = ({ format, quality, effort, colors }) => effort === "fast" ? undefined : isJpeg(format) && colors === "simple" && quality >= 90 ? 66 : quality;

/** Everything but the losses. Returns what is left to compare. */
async function convertAll({ source, options, ...made }, engine) {
    const movie = { w: made.w, h: made.h, frames: [{ x: 0, y: 0, ...made }] }, { kind, own, ...how } = source, { format, quality, lossless = "auto", width } = options;
    const raw = () => sharp(Buffer.from(made.pixels.buffer), { raw: { width: made.w, height: made.h, channels: 4 } });
    const file = kind === "jpeg" ? await raw().removeAlpha().jpeg(how).toBuffer() : kind === "lossy webp" ? own ? Buffer.from(engine.convert(fileOf(movie, { kind: "png" }, engine), { quality: how.quality, lossless: false }).data) : await raw().webp(how).toBuffer() : fileOf(movie, source, engine);
    const result = engine.convert(file, options), data = Buffer.from(result.data), found = await other(data), lossy = isJpeg(format) || format === "webp" && chunks(data).includes("VP8 ");
    if (found.w !== result.width || found.h !== result.height) throw new Error(`${found.w} × ${found.h} pixels, and it says ${result.width} × ${result.height}`);
    // Two files without losses have the pixels that this one should have.
    const exact = Buffer.from(engine.convert(file, { ...options, format: "webp", quality: 100, lossless: "auto" }).data), wanted = await other(exact), png = await other(Buffer.from(engine.convert(file, { ...options, format: "png", lossless: "auto" }).data));
    if (chunks(exact).includes("VP8 ")) throw new Error("quality 100 has losses");
    same(seen(wanted.pixels), seen(png.pixels), wanted.w, "WebP and PNG without losses");
    if (!width && !["jpeg", "lossy webp"].includes(kind)) same(seen(wanted.pixels), seen(made.pixels), made.w, "without losses");
    if (!width && kind === "lossy webp") same(wanted.pixels.map(p => p >>> 24), (await other(file)).pixels.map(p => p >>> 24), made.w, "alpha of a source with losses");
    const isExact = format === "png" || format === "webp" && (lossless === true || lossless === "auto" && quality === 100), form = isJpeg(format) ? formOf(data) : undefined;
    if (isExact) { if (lossy) throw new Error("a file without losses was asked for"); same(seen(found.pixels), seen(wanted.pixels), found.w, "without losses"); }
    if (format === "webp" && lossless === false && !lossy) throw new Error("a file with losses was asked for");
    // With losses or fewer colors, alpha can move a bit at edges, but never from or to 0 and 255.
    const fewer = format === "webp" && !isExact && !lossy, between = a => a > 0 && a < 255;
    if (format === "webp" && lossy) same(found.pixels.map((p, i) => { const a = p >>> 24, b = wanted.pixels[i] >>> 24; return between(a) && between(b) && Math.abs(a - b) <= 8 ? b : a; }), wanted.pixels.map(p => p >>> 24), found.w, "alpha");
    if (form) {
        const fine = options.colors === "fine" || options.colors === "auto" && quality >= 90 && !keepsShared(source, options, made.w), all = found.w * found.h;
        if (form.parts === 3 && form.shared === fine) throw new Error(`${fine ? "each pixel" : "2 × 2 pixels"} should have a color`);
        if (form.parts !== 3 && format !== "jpeg") throw new Error("a baseline file has three components");
        if (form.progressive !== (format === "jpeg" && all > (quality <= 80 ? 128 * 128 : 1e4))) throw new Error(`progressive: ${form.progressive}`);
        if (form.progressive && form.refining > 0 !== (quality >= 97 || options.effort === "small" || options.effort === "balanced" && all <= 640 * 640)) throw new Error(`${form.refining} scans refine levels`);
    }
    if (isExact) return { file, data };
    if (!lossy) {
        // Rare colors become others of the same picture, and none moves by more than 6 levels as one sees it.
        const colors = new Set(seen(wanted.pixels)), p = wanted.pixels, q = found.pixels, far = p.findIndex((v, i) => {
            const [a, b] = [v >>> 24, q[i] >>> 24], on = (k, ground) => ((q[i] >>> k & 255) - ground) * b - ((v >>> k & 255) - ground) * a;
            return a !== b && !(between(a) && between(b)) || a > 0 && [0, 8, 16].some(k => Math.max(Math.abs(on(k, 0)), Math.abs(on(k, 255))) > 6 * 255);
        });
        if (far >= 0) throw new Error(`fewer colors: ${hex(q[far])} instead of ${hex(p[far])}`);
        // A JPEG file is read a bit faster if the result can have losses. Then a color can be one level away from the exact one.
        if (seen(q).some((v, i) => !colors.has(v) && !(kind === "jpeg" && v >>> 24 === p[i] >>> 24 && [0, 8, 16].every(k => Math.abs((v >>> k & 255) - (p[i] >>> k & 255)) <= 1)))) throw new Error("fewer colors: one of them is new");
    }
    const plain = isJpeg(format) ? { ...wanted, pixels: onWhite(wanted.pixels) } : wanted, planes = ["jpeg", "lossy webp"].includes(kind) && wanted.pixels.every(p => p >= 0xff000000);
    return { file, data, want: bytesOf(plain), found: bytesOf(found), lossy, planes, limit: promised(options), form };
}

/* ---- Many at once ---- */

if (process.send) {
    const folder = mkdtempSync(join(process.env.WRITING, "part-")), engine = await engineOf(args.dist), part = Number(process.env.PART_OF_ALL), most = args.count ? Number(args.from) + Number(args.count) : Infinity, end = Date.now() + 1000 * Number(args.seconds);
    sharp.concurrency(1), sharp.cache(false);
    const times = {}, timed = async (name, work) => { const begin = performance.now(); try { return await work(); } finally { times[name] = (times[name] ?? 0) + performance.now() - begin; } };
    const tell = (example, number, why, more = {}) => { const { w, h, kind, source, options } = example; process.send({ number, w, h, kind, source, options, why, ...more }); };
    for (let number = Number(args.from) + part; number < most && Date.now() < end;) {
        const batch = [];
        for (; batch.length < 24 && number < most && Date.now() < end; number += cpus) {
            const example = make(ownChance(Number(args.seed), number)), at = join(folder, String(number));
            try {
                const all = await timed("conversions", () => convertAll(example, engine));
                if (process.env.SAVE) writeFileSync(join(process.env.SAVE, `${number}.source`), all.file), writeFileSync(join(process.env.SAVE, `${number}.result`), all.data);
                if (!all.want) { tell(example, number); continue; }
                writeFileSync(`${at}.source`, all.file), writeFileSync(`${at}.result`, all.data), batch.push({ example, number, at, ...all });
            } catch (error) { await engine.again(); tell(example, number, error.message); }
        }
        if (batch.length) await timed("samples", () => run(program, ["--values", ...batch.map(({ at }) => `${at}.result`)]));
        for (const { example, number, at, want, found, planes, lossy, limit, form } of batch) try {
            const file = { ...valuesOf(readFileSync(`${at}.result.values`)), pixels: found.pixels }, { w, h } = file;
            const all = async q => {
                let { need } = compare(want, file, q), followed = false, known;
                if (need > 1 && planes && lossy) {
                    const size = [w, h, file.shared ? 1 : 0].map(String), name = [`${at}.source`, ...size, "planes"].join(".");
                    if (!existsSync(name)) await timed("planes", () => run(program, ["--planes", ...size, `${at}.source`]));
                    const own = planesOf(readFileSync(name), w, h);
                    if (own) { const next = compare(own, file, q).need; if (next < need) need = next, followed = true; if (need > 1) known = whyBeyond({ ...example, kind: example.source.kind }, want, own, file, q); }
                }
                return { need, followed, known };
            };
            const { need, followed, known } = await timed("comparison", () => all(limit ?? Math.min(70, example.options.quality))), kind = lossy ? form ? form.shared ? "shared" : "own" : "lossy" : "few colors";
            tell(example, number, limit !== undefined && need > 1 && !known ? `needs ${need.toFixed(3)} of the limits of quality ${limit}` : undefined, { need, followed, known: limit === undefined ? undefined : known, file: kind, over: limit === undefined && need > 1,
                ...limit !== undefined && limit !== example.options.quality && { strict: (await all(89)).need } });
        } catch (error) { tell(example, number, error.message); }
        for (const name of readdirSync(folder)) rmSync(join(folder, name));
    }
    rmSync(folder, { recursive: true, force: true });
    process.send({ times }), process.disconnect();
} else {
    const readers = new URL("../../../build/readers/", import.meta.url).pathname, begin = Date.now(), failed = [], groups = {};
    mkdirSync(readers, { recursive: true });
    const folder = mkdtempSync(join(readers, "writing-"));
    if (process.env.SAVE) mkdirSync(process.env.SAVE, { recursive: true });
    let made = 0, lost = 0;
    const spent = {};
    const describe = ({ number, w, h, kind, source, options, why }) => `${number}: ${kind}, ${w} × ${h}, ${JSON.stringify(source)}, ${JSON.stringify(options)}: ${why}`;
    await Promise.all(Array.from({ length: cpus }, (_, part) => new Promise(done => {
        const child = fork(import.meta.filename, process.argv.slice(2), { env: { ...process.env, PART_OF_ALL: String(part), WRITING: folder } });
        child.on("message", answer => {
            if (answer.times) { for (const [name, ms] of Object.entries(answer.times)) spent[name] = (spent[name] ?? 0) + ms / 1000; return; }
            made++;
            const { options: { format, quality, effort, colors, lossless }, source, need, file = "exact", over, followed, known, strict } = answer, band = quality < 60 ? "30-59" : quality < 90 ? "60-89" : quality < 100 ? "90-99" : "100";
            if (answer.why) { failed.push(answer); if (failed.length <= 60) console.log(describe(answer)); }
            for (const name of [`${format.replace("baseline-", "")} ${file}, Q${band}, ${effort === "fast" ? "fast" : "others"}`, `source ${source.kind}`, `colors ${colors}`, ...lossless === undefined ? [] : [`lossless ${lossless}`]]) {
                const g = groups[name] ??= { all: 0, failed: 0, most: 0, over: 0, followed: 0, known: {}, strict: 0 };
                g.all++, g.failed += answer.why !== undefined, g.over += over === true, g.followed += followed === true, known && (g.known[known] = (g.known[known] ?? 0) + 1), g.strict += strict > 1;
                if (need !== undefined && !known && effort !== "fast") g.most = Math.max(g.most, need);
            }
        });
        child.on("exit", code => { if (code) lost++; done(); });
    })));
    for (const [name, { all, failed, most, over, followed, known, strict }] of Object.entries(groups).sort()) console.log(`${name.padEnd(42)} ${String(all).padStart(6)}, ${failed} failed, at most ${most.toFixed(3)} of the limits${followed ? `, ${followed} follow the planes of their source` : ""}${Object.entries(known).map(([why, n]) => `, ${n} known (${why})`).join("")}${over ? `, ${over} beyond quality 70, for which nothing is promised` : ""}${strict ? `, ${strict} beyond quality 89` : ""}`);
    console.log(`${made} examples of seed ${args.seed} from ${args.from} in ${((Date.now() - begin) / 1000).toFixed(0)} s, ${failed.length} failed${lost ? `, and ${lost} processes stopped` : ""}. ${Object.entries(spent).map(([name, s]) => `${name}: ${s.toFixed(0)} s`).join(", ")}`);
    rmSync(folder, { recursive: true, force: true });
    process.exitCode = failed.length || lost ? 1 : 0;
}

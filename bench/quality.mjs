// node bench/quality.mjs [--smoke | --every=N] [--part=I/N]: how many bytes a result of the same quality takes
//
// The same number for the quality means something else in each package. So both write each picture
// at six qualities, two metrics compare the results with it, and the sizes are those at equal
// scores. Results go to quality-I.json next to those of the other steps, and versus-join.mjs adds
// them to its file. That takes about a second for each picture and CPU.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { present, scope } from "./pictures.mjs";
import { quantile } from "./stats.mjs";

// The other groups have the same still pictures in other formats, or animations.
export const still = ["photos", "large", "screens", "drawings", "phone", "web", "products", "faces", "scans", "phones", "comics", "pixels", "charts", "banners", "stickers", "webp"];
export const qualities = { webp: [35, 50, 65, 80, 90, 95], jpeg: [40, 55, 70, 80, 88, 94] };
export const side = 360;
/** Those of the other package for AVIF, which are only compared with our format "auto" */
const avifs = [35, 45, 55, 65, 75, 85, 95];

/* ---- The metrics ---- */

const release = { version: "0.11.1", sha256: "7ba87d09f220568a7e84c2a62e9fa8be608443930dec10b2799271d4cf032293" };
const run = promisify(execFile);

/** Get ssimulacra2 and butteraugli_main from a release of libjxl, and return their folder. */
export async function programs() {
    const at = resolve("bench/local", "libjxl-" + release.version), tools = join(at, "tools");
    if (existsSync(join(tools, "ssimulacra2")) && existsSync(join(tools, "butteraugli_main"))) return tools;
    assert(process.platform === "linux" && process.arch === "x64", "The programs for the metrics are for Linux on x86-64.");
    const url = `https://github.com/libjxl/libjxl/releases/download/v${release.version}/jxl-linux-x86_64-static-v${release.version}.tar.gz`;
    const response = await fetch(url), data = Buffer.from(await response.arrayBuffer());
    assert(response.ok, `${url}: ${response.status}`);
    assert.equal(createHash("sha256").update(data).digest("hex"), release.sha256, `${url}: this is another file now`);
    mkdirSync(at, { recursive: true });
    writeFileSync(join(at, "release.tar.gz"), data);
    await run("tar", ["xzf", "release.tar.gz", "tools/ssimulacra2", "tools/butteraugli_main"], { cwd: at });
    rmSync(join(at, "release.tar.gz"));
    return tools;
}

/** SSIMULACRA2 also looks at reductions of a picture, each half as large, and leaves out those below 8 pixels. So the scores of
    small pictures would mean something else. They get mirrored copies until both sides are long enough. */
export async function save(picture, to) {
    const { data, info } = await picture.removeAlpha().toColourspace("srgb").raw().toBuffer({ resolveWithObject: true });
    const { width, height, channels } = info, more = n => n * (Math.ceil(256 / n) - 1);
    await sharp(data, { raw: { width, height, channels } }).extend({ right: more(width), bottom: more(height), extendWith: "mirror" }).png({ compressionLevel: 1 }).toFile(to);
}

/* ---- One picture ---- */

async function engines() {
    const { convert } = await import("kotsubu"), { optimizeImage } = await import("wasm-image-optimization");
    return {
        kotsubu: async (image, options) => (await convert(image, options)).data,
        other: async (image, options) => (await optimizeImage({ image, ...options }) ?? assert.fail("no result")).data,
    };
}

/** The picture in the size of the benchmark. Both packages get these pixels, so that only their writers matter. */
export async function source(p) {
    const file = readFileSync(p.path), options = { limitInputPixels: false };
    if (p.kind === "svg") {
        // A drawing gets sharp edges in any size.
        const { width, height } = await sharp(file, options).metadata();
        options.density = Math.min(1e5, Math.max(1, 72 * side / Math.max(width, height)));
    }
    return sharp(file, options).autoOrient().resize(side, side, { fit: "inside", withoutEnlargement: true }).toColourspace("srgb").png({ compressionLevel: 6 }).toBuffer();
}

const rgba = data => sharp(data).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });

/** How far two pictures are from each other in front of any background, in levels of 255. A completely transparent pixel has no
    color that anybody sees. Another size or transparency is Infinity. */
export function distance(a, b) {
    if (a.info.width !== b.info.width || a.info.height !== b.info.height) return Infinity;
    let most = 0;
    for (let i = 0; i < a.data.length; i += 4) {
        const alpha = a.data[i + 3];
        if (alpha !== b.data[i + 3]) return Infinity;
        for (let c = i; c < i + 3; c++) most = Math.max(most, Math.abs(a.data[c] - b.data[c]) * alpha / 255);
    }
    return most;
}

/** { width, height, webp: { engine: [[bytes, SSIMULACRA2, butteraugli], ...] }, jpeg, png: { engine: [bytes, whether the pixels are exact] }, lossless,
    auto: { kotsubu: [bytes, SSIMULACRA2, butteraugli, format], usual: ours as WebP without a quality, avif: [those of the other package], webp: [its best one with losses], exact: its bytes without losses } } */
async function measure(p, packages, tools, temp) {
    const png = await source(p), pixels = await rgba(png), row = { width: pixels.info.width, height: pixels.info.height };
    // The metrics don't know transparency, and JPEG doesn't either.
    const flat = await sharp(png).flatten({ background: "white" }).png().toBuffer(), names = Object.entries(packages);
    const at = name => join(temp, p.id.replace("/", "-") + name + ".png");
    await save(sharp(flat), at(""));
    const compared = async (data, format, name) => {
        const info = await sharp(data).metadata(), result = at(name);
        assert.deepEqual([info.format === "heif" ? "avif" : info.format, info.width, info.height], [format, row.width, row.height], name);
        await save(sharp(data), result);
        const [a, b] = await Promise.all([run(join(tools, "ssimulacra2"), [at(""), result]), run(join(tools, "butteraugli_main"), [at(""), result, "--pnorm", "3"])]);
        const scores = [Number(a.stdout), Number(/3-norm: ([\d.]+)/.exec(b.stdout)?.[1])];
        assert(scores.every(Number.isFinite), `${name}: ${a.stdout} ${b.stdout}`);
        return [data.length, +scores[0].toFixed(2), +scores[1].toFixed(3)];
    };
    for (const format of ["webp", "jpeg"]) {
        row[format] = Object.fromEntries(names.map(([engine]) => [engine, []]));
        for (const quality of qualities[format]) for (const [engine, write] of names) {
            row[format][engine].push(await compared(Buffer.from(await write(flat, { format, quality })), format, `-${format}-${engine}`));
        }
    }
    // Both chosen by us: the format and the quality
    const auto = Buffer.from(await packages.kotsubu(flat, { format: "auto", quality: "auto", accept: ["avif", "webp"] })), kind = auto.toString("latin1", 0, 4) === "RIFF" ? "webp" : "avif";
    row.auto = { kotsubu: [...await compared(auto, kind, "-auto"), kind], avif: [], webp: [], exact: (await packages.other(flat, { format: "webp", quality: 100 })).length };
    row.auto.usual = await compared(Buffer.from(await packages.kotsubu(flat, { format: "webp" })), "webp", "-usual");
    row.auto.webp.push(await compared(Buffer.from(await packages.other(flat, { format: "webp", quality: 99 })), "webp", "-best"));
    for (const quality of avifs) row.auto.avif.push(await compared(Buffer.from(await packages.other(flat, { format: "avif", quality })), "avif", "-avif"));
    for (const [name, options] of [["png", { format: "png", quality: 100 }], ["lossless", { format: "webp", quality: 100 }]]) {
        row[name] = {};
        for (const [engine, write] of names) {
            const data = Buffer.from(await write(png, options));
            // One level is nothing that anybody sees: it's the rounding of colors that were multiplied with their transparency. A
            // result that is further away isn't lossless and has null.
            const far = distance(await rgba(data), pixels);
            assert(engine !== "kotsubu" || far === 0, `Our ${name} has other pixels`);
            row[name][engine] = far <= 1 ? [data.length, far === 0] : null;
        }
    }
    return row;
}

/* ---- The bytes at equal scores ---- */

/** How many times as many bytes the first list needs as the second one, at the scores that both reach: the mean over these
    scores of the logarithm of the sizes, with straight lines between the measured points. `score` has to
    grow with the quality: simple pictures have the same score at several qualities, and then the line below it ends at the
    first of these files, and the one above it starts at the last. */
export function ratio(points, others, score) {
    const line = list => list.map(p => [score(p), Math.log(p[0])]).sort((a, b) => a[0] - b[0]), a = line(points), b = line(others);
    const from = Math.max(a[0][0], b[0][0]), to = Math.min(a.at(-1)[0], b.at(-1)[0]), steps = 200;
    if (!(to > from)) return null;
    const at = (list, x) => {
        const i = Math.max(1, list.findIndex(p => p[0] >= x)), [p, q] = [list[i - 1], list[i]];
        return q[0] === p[0] ? q[1] : p[1] + (q[1] - p[1]) * (x - p[0]) / (q[0] - p[0]);
    };
    let sum = 0;
    for (let k = 0; k < steps; k++) { const x = from + (to - from) * (k + .5) / steps; sum += at(a, x) - at(b, x); }
    return Math.exp(sum / steps);
}

/** The bytes of a file with this score, on the straight lines between the measured points, or null if none reaches it. `score` as above. */
export function bytesAt(points, wanted, score) {
    const list = points.map(p => [score(p), Math.log(p[0])]).sort((a, b) => a[0] - b[0]), i = list.findIndex(p => p[0] >= wanted);
    if (i < 0 || !i && list[0][0] !== wanted) return null;
    const [p, q] = [list[Math.max(0, i - 1)], list[i]];
    return Math.exp(q[0] === p[0] ? q[1] : p[1] + (q[1] - p[1]) * (wanted - p[0]) / (q[0] - p[0]));
}
/** Our WebP file without a quality, and ours with `accept`, next to files of the other package that look as good: { usual: [bytes, points],
    k: [bytes, points, format], o: [WebP, AVIF, the quality of the WebP file, its size without a number] }. All of them have at least the points of the worse one of
    ours, so that one can compare any two. Without losses, a WebP file has any score. A format that doesn't reach it has null. */
export function automatic({ webp, auto }) {
    const [bytes, points, , format] = auto.kotsubu, [b, p] = auto.usual, wanted = Math.min(points, p), list = [...webp.other, ...auto.webp], steps = [...qualities.webp, 99], score = p => p[1], whole = n => n === null ? null : Math.round(n);
    // Below the lowest quality that was measured, nobody knows the size.
    const low = Math.min(...webp.other.map(score)) > wanted, right = bytesAt(list.map((p, i) => [Math.exp(steps[i]), p[1]]), wanted, score);
    return { usual: [b, p], k: [bytes, points, format], o: [low ? null : whole(Math.min(bytesAt(list, wanted, score) ?? Infinity, auto.exact)), whole(bytesAt(auto.avif, wanted, score)), right && whole(Math.log(right)), auto.exact] };
}

/** Our bytes at the same SSIMULACRA2 as a part of those of the other package, minus 1: the quartiles of all pictures. Files without
    losses have the same pixels anyway. Those of the other package that aren't right don't count. */
export function writers(rows) {
    const quartiles = values => { const known = values.filter(v => v != null); return known.length ? [.25, .5, .75].map(p => +(quantile(known, p) - 1).toFixed(4)) : undefined; };
    const lossy = f => quartiles(rows.map(r => ratio(r[f].kotsubu, r[f].other, p => p[1]))), exact = f => quartiles(rows.map(r => r[f].other && r[f].kotsubu[0] / r[f].other[0]));
    return { count: rows.length, webp: lossy("webp"), jpeg: lossy("jpeg"), png: exact("png"), lossless: exact("lossless") };
}

if (import.meta.main) {
    const { root, chosen, complete, part } = scope(), { there, absent } = present(chosen.filter(p => still.includes(p.group))), list = there, tools = await programs(), packages = await engines();
    const temp = mkdtempSync(join(process.env.TMPDIR ?? tmpdir(), "kotsubu-quality-")), rows = {}, started = performance.now();
    const version = name => JSON.parse(readFileSync(`node_modules/${name}/package.json`)).version;
    sharp.concurrency(1);
    try {
        const queue = [...list], total = queue.length;
        await Promise.all(Array.from({ length: availableParallelism() }, async () => {
            for (let p; (p = queue.shift());) {
                rows[p.id] = await measure(p, packages, tools, temp).catch(error => { throw new Error(p.id, { cause: error }); });
                const done = Object.keys(rows).length;
                if (done % 20 === 0 || done === total) console.log(`${done} of ${total} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
            }
        }));
    } finally { rmSync(temp, { recursive: true, force: true }); }
    mkdirSync(root, { recursive: true });
    const about = { step: "quality", part, complete, absent, date: new Date().toISOString().slice(0, 10), side, qualities, libjxl: release.version, engines: { kotsubu: JSON.parse(readFileSync("package.json")).version, other: version("wasm-image-optimization") } };
    const lines = list.map(p => `${JSON.stringify(p.id)}:${JSON.stringify(rows[p.id])}`).join(",\n");
    writeFileSync(join(root, `quality-${part}.json`), `${JSON.stringify(about).slice(0, -1)},"pictures":{\n${lines}\n}}\n`);
    console.log("Wrote", join(root, `quality-${part}.json`));
}

// node bench/quality.mjs [--smoke | --every=N]: how many bytes a result of the same quality takes
//
// The same number for the quality means something else in each package. So both write each picture
// at six qualities, two metrics compare the results with it, and the sizes are those at equal
// scores. Results go to quality.json next to those of the other steps. All pictures take about
// seven minutes with four CPUs, and that's why npm run bench doesn't do it.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { folder } from "./pictures.mjs";
import { scope } from "./settings.mjs";

// The other groups have the same still pictures in other formats, or animations.
export const still = ["photos", "large", "screens", "drawings", "phone", "web", "products", "faces", "scans", "phones", "comics", "pixels", "charts", "banners", "stickers"];
export const qualities = { webp: [35, 50, 65, 80, 90, 95], jpeg: [40, 55, 70, 80, 88, 94] };
export const side = 360;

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
async function source(p) {
    const file = readFileSync(join(folder, p.file)), options = { limitInputPixels: false };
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

/** { width, height, webp: { engine: [[bytes, SSIMULACRA2, butteraugli], ...] }, jpeg, png: { engine: [bytes, whether the pixels are exact] }, lossless } */
async function measure(p, packages, tools, temp) {
    const png = await source(p), pixels = await rgba(png), row = { width: pixels.info.width, height: pixels.info.height };
    // The metrics don't know transparency, and JPEG doesn't either.
    const flat = await sharp(png).flatten({ background: "white" }).png().toBuffer(), names = Object.entries(packages);
    const at = name => join(temp, p.id.replace("/", "-") + name + ".png");
    await save(sharp(flat), at(""));
    for (const format of ["webp", "jpeg"]) {
        row[format] = Object.fromEntries(names.map(([engine]) => [engine, []]));
        for (const quality of qualities[format]) for (const [engine, write] of names) {
            const data = Buffer.from(await write(flat, { format, quality })), info = await sharp(data).metadata(), result = at(`-${format}-${engine}`);
            assert.deepEqual([info.format, info.width, info.height], [format, row.width, row.height], `${engine}: ${format}`);
            await save(sharp(data), result);
            const [a, b] = await Promise.all([run(join(tools, "ssimulacra2"), [at(""), result]), run(join(tools, "butteraugli_main"), [at(""), result, "--pnorm", "3"])]);
            const scores = [Number(a.stdout), Number(/3-norm: ([\d.]+)/.exec(b.stdout)?.[1])];
            assert(scores.every(Number.isFinite), `${engine}: ${a.stdout} ${b.stdout}`);
            row[format][engine].push([data.length, +scores[0].toFixed(2), +scores[1].toFixed(3)]);
        }
    }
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

if (import.meta.main) {
    const { root, chosen, complete } = scope(), list = chosen.filter(p => still.includes(p.group)), tools = await programs(), packages = await engines();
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
    const about = { complete, date: new Date().toISOString().slice(0, 10), side, qualities, libjxl: release.version, engines: { kotsubu: JSON.parse(readFileSync("package.json")).version, other: version("wasm-image-optimization") } };
    const lines = list.map(p => `${JSON.stringify(p.id)}:${JSON.stringify(rows[p.id])}`).join(",\n");
    writeFileSync(join(root, "quality.json"), `${JSON.stringify(about).slice(0, -1)},"pictures":{\n${lines}\n}}\n`);
    console.log("Wrote", join(root, "quality.json"));
}

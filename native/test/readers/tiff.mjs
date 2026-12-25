// Do our package and other programs show the same for TIFF files? native/proofs/Spec has no definition of this
// format. But native/test/tiff.c compares random files of all kinds with libtiff. Here, the files come from the encoders
// of libvips and ffmpeg, and go through the whole package.
import sharp from "sharp";
import { metadata } from "../../../dist/node.mjs";
import { bySharp, check, distances, each, encoded, ffmpeg, ffmpegPlanes, finish, lights, nearest, ours, turned } from "./programs.mjs";
import { chance, many, pixels } from "./sources.mjs";

const random = chance(59), { some, one, often, between, noise } = random;

// Compare what programs show with the known light of the pixels. Each file has its size, its orientation, and how far colors
// may be away. `without` names the programs that don't know this kind of file, or read it in their own way.
async function compare(what, files) {
    const all = files.map(({ file }) => file), far = {};
    const programs = {
        "our package": await ours(all), libtiff: (await bySharp(all, { animated: false })).map(found => found && { ...found, pixels: found.screens[0] }),
        ffmpeg: (await ffmpeg(all, "tiff_pipe", false, () => true)).map(pictures => pictures?.[0]),
    };
    for (const [i, { file, kind, w, h, known, orientation = 1, most = nearest, without = [] }] of files.entries()) {
        const [across, down] = orientation > 4 ? [h, w] : [w, h], { format, frames, originalWidth, originalHeight } = await metadata(file);
        check(format === "tiff" && frames === 1 && originalWidth === across && originalHeight === down, `our package says something else about a file: ${kind}`, file);
        for (const [name, found] of Object.entries(programs)) if (!without.includes(name)) {
            // Only our package turns pictures.
            const { whole, between } = distances(found[i], name === "our package" ? { w: across, h: down, pixels: turned(known, w, h, orientation) } : { w, h, pixels: known }) ?? { whole: 256, between: 256 };
            far[name] = [Math.max(far[name]?.[0] ?? 0, whole, between), (far[name]?.[1] ?? 0) + 1];
            check(whole < (most > nearest ? most : 1e-6) && between < most, `${name} shows something else: ${kind}: ${found[i]?.error ?? Math.max(whole, between)}`, file);
        }
    }
    console.log(`${files.length} ${what}. The farthest colors: ${Object.entries(far).map(([name, [n, files]]) => `${n.toFixed(2)} for ${files} of ${name}`).join(", ")}`);
}

/* ---- Files from libvips ---- */

// Pixels with 1 to 4 channels, and with 1, 2, 8 or 16 bits for each of them
function source() {
    const w = between(1, 90), h = between(1, 70), channels = between(1, 4), bits = one([8, 8, 16, ...channels === 1 ? [1, 2] : []]);
    const rgba = pixels(random, w, h), chosen = [[0], [0, 3], [0, 1, 2], [0, 1, 2, 3]][channels - 1], most = 2 ** bits - 1;
    // libvips makes few bits from samples with eight.
    const samples = many(channels * w * h, i => rgba[4 * Math.floor(i / channels) + chosen[i % channels]]).map(v => bits > 8 ? 256 * v + some(256) : Math.round(v * most / 255) * 255 / most);
    const known = many(w * h, i => {
        const [value, alpha] = [j => samples[channels * i + j] / Math.max(255, most), channels % 2 ? 1 : samples[channels * (i + 1) - 1] / Math.max(255, most)];
        return [...[0, 1, 2].map(j => 255 * value(channels > 2 && j) * alpha), 255 * alpha];
    });
    return { w, h, channels, bits, samples: bits > 8 ? Uint16Array.from(samples) : Buffer.from(samples), known };
}

async function byVips() {
    const { w, h, channels, bits, samples, known } = source(), few = bits < 8, tile = often(40), bigtiff = often(20);
    const options = {
        compression: one(few ? ["none", "packbits", ...bits === 1 && !tile ? ["ccittfax4"] : []] : ["none", "packbits", "lzw", "deflate"]), predictor: few ? "none" : one(["none", "horizontal"]),
        ...few && { bitdepth: bits, miniswhite: often(50) }, ...tile && { tile, tileWidth: 16 * between(1, 5), tileHeight: 16 * between(1, 5), pyramid: often(30) }, bigtiff,
    };
    // An orientation makes 24 bits of others.
    const image = sharp(samples, { raw: { width: w, height: h, channels } }).toColourspace(bits > 8 ? channels > 2 ? "rgb16" : "grey16" : channels > 2 ? "srgb" : "b-w"), orientation = bits === 8 && often(30) ? between(2, 8) : 1;
    const file = await (orientation > 1 ? image.withMetadata({ orientation }) : image).tiff(options).toBuffer();
    // ffmpeg knows neither tiles nor BigTIFF.
    return { file, w, h, known, orientation, kind: `${channels} channels with ${bits} bits, ${JSON.stringify(options)}`, without: tile || bigtiff ? ["ffmpeg"] : [] };
}

/* ---- Files from ffmpeg ---- */

// Y'CbCr, where so many pixels share their colors
const shared = { yuv444p: [1, 1], yuv440p: [1, 2], yuv422p: [2, 1], yuv420p: [2, 2], yuv411p: [4, 1], yuv410p: [4, 4] };
const layouts = ["rgb24", "rgb48le", "rgba", "rgba64le", "pal8", "gray", "ya8", "gray16le", "ya16le", "monob", "monow", ...Object.keys(shared)];

// The light of these pixels, if the planes follow each other. The files say that the brightness goes from 15 to 235, and colors from
// 16 to 240.
function fromPlanes(planes, w, h, [across, down]) {
    const columns = Math.ceil(w / across), start = [w * h, w * h + columns * Math.ceil(h / down)], clamp = value => Math.min(255, Math.max(0, value));
    return many(w * h, i => {
        const [cb, cr] = start.map(at => (planes[at + columns * Math.floor(i / w / down) + Math.floor(i % w / across)] - 128) * 127 / 112), y = (planes[i] - 15) * 255 / 220;
        const [r, b] = [y + 1.402 * cr, y + 1.772 * cb];
        return [...[r, (y - 0.299 * r - 0.114 * b) / 0.587, b].map(clamp), 255];
    });
}

// ffmpeg itself says what its files show.
async function byFfmpeg() {
    const files = await each(layouts.flatMap(layout => ["packbits", "raw", "lzw", "deflate"].flatMap(way => [[layout, way], [layout, way]])), async ([layout, way]) => {
        // Its reader wants whole units at the end.
        const w = between(4, 60), h = (shared[layout]?.[1] ?? 1) * between(4, 20);
        return { w, h, layout, kind: `${layout} with ${way}`, file: await encoded({ w, h, rgb: noise(3 * w * h) }, "tiff", layout, "image2pipe", ["-compression_algo", way]) };
    });
    const shown = await ffmpeg(files.map(({ file }) => file), "tiff_pipe", false, () => true), raw = await ffmpegPlanes(files.map(({ file }) => file), "tiff_pipe", /none/);
    return files.map(({ layout, ...file }, i) => {
        const { w, h } = file, units = shared[layout];
        if (!units) return { ...file, known: lights(shown[i][0].pixels) };
        // libtiff rounds several times, and the reader of ffmpeg changes colors in its own way.
        return { ...file, known: fromPlanes(raw[i].planes, w, h, units), without: ["ffmpeg", "libtiff"] };
    });
}

await compare("files from libvips", await each(many(400, () => 0), byVips));
await compare("files from ffmpeg", await byFfmpeg());
finish();

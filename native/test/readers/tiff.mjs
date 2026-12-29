// Do our package and other programs show the same for TIFF files? native/proofs/Spec has no definition of this
// format. But native/test/tiff.c compares random files of all kinds with libtiff. Here, the files come from the encoders
// of libvips and ffmpeg, and go through the whole package.
import sharp from "sharp";
import { bySharp, check, compare, each, encoded, ffmpeg, ffmpegPlanes, finish, fromPlanes, lights, ours } from "./programs.mjs";
import { chanceFor, many, pixels } from "./sources.mjs";
import { closeLevels, extra, fadedPalette, fax, layout, lightness, oldLossless, opacity, palette, predicted, privateTags, ranges, ycc, yccPlanes } from "./writers/tiff.mjs";

const random = chanceFor(59), { some, one, often, between, noise } = random;

const programs = {
    libtiff: async files => (await bySharp(files, { animated: false })).map(found => found && { ...found, pixels: found.screens[0] }),
    ffmpeg: async files => (await ffmpeg(files, "tiff_pipe", false, () => true)).map(pictures => pictures?.[0]),
};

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
    return { file, format: "tiff", w, h, known, orientation, kind: `${channels} channels with ${bits} bits, ${JSON.stringify(options)}`, without: tile || bigtiff ? ["ffmpeg"] : [] };
}

/* ---- Files from ffmpeg ---- */

// Y'CbCr, where so many pixels share their colors
const shared = { yuv444p: [1, 1], yuv440p: [1, 2], yuv422p: [2, 1], yuv420p: [2, 2], yuv411p: [4, 1], yuv410p: [4, 4] };
const layouts = ["rgb24", "rgb48le", "rgba", "rgba64le", "pal8", "gray", "ya8", "gray16le", "ya16le", "monob", "monow", ...Object.keys(shared)];

// The tag of these files says that the brightness goes from 15 to 235, and colors from 16 to 240, where the largest one counts 127.
const video = { black: 15, white: 235, none: 128, step: 127 / 112 };

// ffmpeg itself says what its files show.
async function byFfmpeg() {
    const files = await each(layouts.flatMap(layout => ["packbits", "raw", "lzw", "deflate"].flatMap(way => [[layout, way], [layout, way]])), async ([layout, way]) => {
        // Its reader wants whole units at the end.
        const w = between(4, 60), h = (shared[layout]?.[1] ?? 1) * between(4, 20);
        return { w, h, layout, format: "tiff", kind: `${layout} with ${way}`, file: await encoded({ w, h, rgb: noise(3 * w * h) }, "tiff", layout, "image2pipe", ["-compression_algo", way]) };
    });
    const shown = await ffmpeg(files.map(({ file }) => file), "tiff_pipe", false, () => true), raw = await ffmpegPlanes(files.map(({ file }) => file), "tiff_pipe", /none/);
    return files.map(({ layout, ...file }, i) => {
        const { w, h } = file, units = shared[layout];
        if (!units) return { ...file, known: lights(shown[i][0].pixels) };
        // libtiff rounds several times, and the reader of ffmpeg changes colors in its own way. Our floats can round to the other side if a color is right between two levels.
        return { ...file, most: 0.5001, known: fromPlanes(raw[i].planes, w, h, { across: units[0], down: units[1], matrix: 6 }, video), without: ["ffmpeg", "libtiff"] };
    });
}

await compare("files from libvips", await each(many(400, () => 0), byVips), programs);
await compare("files from ffmpeg", await byFfmpeg(), programs);
// libtiff only knows differences of whole bytes. Give it the same samples with plain LZW.
const packed = [1, 2, 4].flatMap(bits => many(16, i => predicted(random, bits, i % 2)));
await compare("files with differences of packed samples", packed, { libtiff: () => programs.libtiff(packed.map(({ plain }) => plain)) });
const palettes = [4, 8].flatMap(bits => [false, true].flatMap(planar => many(8, i => extra(random, 3, planar, bits, i + 1, 0))));
await compare("palettes with opacity", palettes);
const otherExtras = [1, 2, 3].flatMap(color => [false, true].flatMap(planar => many(16,
    i => extra(random, color, planar, color === 3 ? one([4, 8]) : 8, i % 8 + 1, i < 8 ? 1 : 2))));
await compare("files with other samples before opacity", otherExtras);
const directories = [false, true].flatMap(big => [4084, 4085, 8192].map(n => privateTags(random, big, n)));
await compare("files with many private tags", directories, { ffmpeg: programs.ffmpeg });
const colors = [[299, 587, 114], [212, 716, 72], [450, 100, 450]].flatMap(luma =>
    [false, true].flatMap(video => [false, true].map(jpeg => ycc(random, luma, video, jpeg))));
await compare("files with YCbCr coefficients and reference levels", colors);
// Even a difference of less than 0.001 in a coefficient can change the nearest RGB value.
const shades = [[110, 75, 182], [155, 183, 71], [133, 73, 186], [124, 186, 65]];
const close = [[2999, 5861, 1140], [2990, 5879, 1131]].flatMap(luma => [false, true].map(jpeg => ycc(random, luma, false, jpeg, shades)));
await compare("files with YCbCr coefficients close to the defaults", close);
const limits = [false, true].flatMap(ink => (ink ? [8] : [8, 16]).flatMap(bits => [false, true].flatMap(separate => [
    ...[false, true].map(planar => ranges(random, ink, bits, separate, false, planar)),
    ...bits === 8 ? [ranges(random, ink, bits, separate, true, false)] : [],
])));
await compare("files with ranges for RGB and CMYK", limits);
const maps = [4, 8].flatMap(bits => [false, true].flatMap(big => [128, 255, 256, 65535].map(high => palette(random, bits, big, high))));
await compare("palettes with 16-bit colors", maps);
await compare("palettes with associated opacity", [4, 8].flatMap(bits => many(8, i => fadedPalette(random, bits, i % 2 === 1))));
const planar = [[2, 1], [2, 2], [4, 1], [4, 2], [4, 4]].flatMap(([across, down]) => many(8, i => {
    const { planes, ...file } = yccPlanes(random, across, down, i & 1, i >> 1 & 1, i + 1);
    const known = fromPlanes(planes, file.w, file.h, { across, down, matrix: 6 }, { black: 0, white: 255, none: 128, step: 1 });
    return { ...file, known };
}));
await compare("files with separate subsampled planes", planar);
const mono = many(8, () => [[false, false, false], [false, false, true], [true, false, false], [true, true, false]]
    .map(options => lightness(random, ...options))).flat();
await compare("monochrome CIELAB files", mono);
const faxes = [1, 2, 4].flatMap(mode => [false, true].flatMap(reversed => many(8, i => fax(random, mode, reversed, i + 1))));
await compare("fax images with uncompressed runs", faxes, { libtiff: () => programs.libtiff(faxes.map(({ plain }) => plain)) });
// libtiff reads lossless JPEG in the newer format (Compression 7).
const old = [1, 3].flatMap(n => [false, true].flatMap(complete => [0, between(1, 7)].flatMap(
    shift => many(7, i => oldLossless(random, n, i + 1, shift, complete)))));
await compare("lossless JPEG files in TIFF 6.0", old, { libtiff: () => programs.libtiff(old.map(({ modern }) => modern)) });
const inks = [null, false, true].flatMap(separate => many(8, i => ranges(random, true, 16, separate, false, i % 2)));
await compare("16-bit CMYK files", inks);
const tiles = [1, 3].flatMap(n => [0, between(1, 7)].flatMap(shift => many(14, i => oldLossless(random, n, i % 7 + 1, shift, false, true))));
await compare("lossless JPEG files with tiles", tiles, { libtiff: () => programs.libtiff(tiles.map(({ modern }) => modern)) });
const opacities = ["white", "black", "rgb", "inks", "lab", "lightness"].flatMap(kind => ({ lightness: [8], inks: [8, 16], lab: [8, 16] }[kind] ?? [8, 16, 32]).flatMap(bits =>
    [false, true].flatMap(associated => [...many(4, i => opacity(random, kind, bits, associated, !!(i & 1), i >> 1)),
        // JPEG data has up to four samples for each pixel.
        ...bits === 8 && kind !== "inks" ? [opacity(random, kind, bits, associated, false, 0, true)] : []])));
// The definition of L*a*b* leaves the light of a screen open. So its files have to show the same as those with other opacity.
const same = (await ours(opacities.map(({ straight }) => straight))).map(({ pixels }) => lights(pixels));
await compare("files with each kind of opacity", opacities.map((file, i) => file.kind.startsWith("lab") ? { ...file, known: same[i] } : file));
const steps = [[8, false], [16, false], [8, true]].flatMap(options => many(8, () => closeLevels(random, ...options)));
await compare("files with close levels of black and white", steps);
// samples.c compares what samples mean, and here they are the same in any order.
const arranged = many(1500, () => layout(random)), shown = (await ours(arranged.map(({ plain }) => plain))).map(({ pixels, error }, i) => pixels ? lights(pixels) : `${error} for ${arranged[i].kind}`);
for (const found of shown) check(typeof found !== "string", `a plain file isn't read: ${found}`);
await compare("files with any layout", arranged.map((file, i) => ({ ...file, known: shown[i] })).filter(({ known }) => typeof known !== "string"));
finish();

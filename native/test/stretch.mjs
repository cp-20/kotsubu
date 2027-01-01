// Inputs that differ in a single quantity: pixels, width, height, colors, frames, or bytes of the file. passes.mjs converts each of them in
// two sizes, and follows the line through both to the largest size that a file can have. So it sees that the limit of a loop lacks
// something, even if small inputs are still far from that limit.
import sharp from "sharp";
import { chosen, look } from "../../src/engine/options.mjs";
import { chunk, flatMovie, riff } from "../../test/inputs.mjs";
import { addNoise, source } from "../../test/memory-cases.mjs";
import { profileWith, withProfile } from "../../test/properties/profiles.mjs";
import { gifFile, many, pngFile } from "./readers/sources.mjs";

// The largest values, see geometry.h
const MOST_PIXELS = 6000000, MOST_SIDE = 16383, MOST_FRAMES = 2000, MOST_BYTES = 8388608, MOST_PROFILE = 262144;

// One of so many colors, or a transparent one
const color = (i, colors) => (Math.imul(i % colors + 43, 0x9e3779b1) & 0xffffff00 | 255) >>> 0;
const rgb = (...samples) => samples.reduce((sum, v) => sum * 256 + (v & 255), 0) * 256 + 255;
const mix = (x, y) => { const t = Math.imul(Math.imul(x + 1, 0x9e3779b1) ^ Math.imul(y + 7, 0x85ebca6b), 0x2c1b3c6d); return (t ^ t >>> 15) >>> 0; };
const fields = {
    ...Object.fromEntries([2, 23, 250, 256, 4096, 1 << 20].map(colors => [`${colors} colors`, (x, y) => color(x + 3 * y + (colors > 256 ? x * y : 0), colors)])),
    "a slope": (x, y) => ((x >> 2 & 255) << 24 | (y >> 2 & 255) << 16 | 128 << 8 | 255) >>> 0,
    holes: (x, y) => x % 5 && y % 7 ? color(x * y, 99) : 0,
    // Such pictures have many coefficients that are 1 or -1, or colors whose differences repeat.
    "lines on a slope": (x, y) => y % 32 === 17 ? color(0, 1) : rgb(x + 2 * y, x + y, y),
    "a slope with noise": (x, y) => rgb(x, y, 101 + (mix(x, y) & 1)),
    "a circle": (x, y, w, h) => { const t = Math.hypot(x - w * 0.4, y - h * 0.5) / w; return rgb(250 * t, 230 - 200 * t, 128 * t); },
    letters: (x, y) => y % 14 < 9 && x % 9 < 7 && mix(mix(Math.floor(x / 9), Math.floor(y / 14)) % 30, y % 14 * 7 + x % 9) % 100 < 45 ? color(mix(Math.floor(x / 9), 0), 5) : color(5, 6),
};
function paint(w, h, field, i = 0) {
    const pixels = Buffer.alloc(4 * w * h);
    for (let at = 0; at < w * h; at++) pixels.writeUInt32BE(field(at % w + i, Math.floor(at / w), w, h), 4 * at);
    return pixels;
}

const square = n => [Math.round(Math.sqrt(n)), Math.round(Math.sqrt(n))];
const shapes = [["pixels", square, [1 << 16, 1 << 18, MOST_PIXELS]], ["width", n => [n, 1], [2048, 8192, MOST_SIDE]], ["height", n => [1, n], [2048, 8192, MOST_SIDE]]];
const movieShapes = [["pixels", square, [1 << 14, 1 << 18, MOST_PIXELS / 3]], ["width", n => [n, 32], [512, 2048, MOST_SIDE]], ["height", n => [32, n], [512, 2048, MOST_SIDE]]];
// The scans of a JPEG file depend on the quality, see choose_script() in jpeg-writer.c.
const writers = [["webp", 80], ["webp", 100], ["png", 100], ...["jpeg", "baseline-jpeg"].flatMap(to => [80, 90, 100].map(quality => [to, quality]))], movieWriters = writers.slice(0, 3);
const savers = {
    png: ["png", s => s.png()], palette: ["png", s => s.png({ palette: true })], gif: ["gif", s => s.gif()], lossless: ["webp", s => s.webp({ lossless: true })], lossy: ["webp", s => s.webp({ quality: 80 })],
    jpeg: ["jpeg", s => s.jpeg({ quality: 90, chromaSubsampling: "4:4:4" })], progressive: ["jpeg", s => s.jpeg({ quality: 80, progressive: true })], tiff: ["tiff", s => s.tiff({ compression: "lzw" })],
};
const save = async (name, w, h, pixels) => ({ data: await savers[name][1](sharp(pixels, { raw: { width: w, height: h, channels: 4 } })).toBuffer() });

/* ---- Bytes that don't change the picture ---- */

const again = (n, part) => Buffer.alloc(n * part.length, part), insert = (file, at, more) => Buffer.concat([file.subarray(0, at), more, file.subarray(at)]);
const segments = (marker, n, bytes) => Buffer.concat(many(Math.ceil(n / 65000), i => { const data = bytes(i, Math.ceil(n / 65000)); return Buffer.concat([Buffer.of(255, marker, data.length + 2 >> 8, data.length + 2 & 255), data]); }));
const fillers = {
    "chunks of PNG": ["png", 12, (file, n) => insert(file, 33, again(n, chunk("teXt")))],
    "empty data chunks of PNG": ["png", 12, (file, n) => insert(file, file.indexOf("IDAT") - 4, again(n, chunk("IDAT")))],
    "comments in GIF": ["gif", 5, (file, n) => insert(file, 13 + (file[10] & 128 ? 6 << (file[10] & 7) : 0), again(n, Buffer.of(33, 254, 1, 65, 0)))],
    "comments in JPEG": ["jpeg", 4, (file, n) => insert(file, 2, again(n, Buffer.of(255, 254, 0, 2)))],
    "bytes in front of a marker of JPEG": ["jpeg", 1, (file, n) => insert(file, 2, again(n, Buffer.of(255)))],
    "letters in JPEG": ["jpeg", 1, (file, n) => insert(file, 2, segments(0xe1, n, () => Buffer.alloc(65000, "hdr-")))],
    "chunks of WebP": ["lossless", 8, (file, n) => riff("RIFF", Buffer.concat([file.subarray(8), again(n, riff("ABCD", Buffer.alloc(0)))]))],
};

// A result can have all of the pixels, exactly half of the sides, or something else.
const reductions = [["", () => 0], [", half", w => Math.ceil(w / 2)], [", reduced", w => Math.ceil(w * 0.3)]];

/** All of them: { name, from, to, options, sizes: [small, large, most], make }. `make` gets a size and returns { data, raw, parts, width }, or for the
 *  tests of memory.mjs { data, kind, w, h, width }. With a `height`, the result has to be cut.  It needs the module that writes the files with noise. */
export async function* stretches(v) {
    for (const [field, at] of Object.entries(fields)) for (const [quantity, sides, sizes] of shapes) {
        const about = `the ${quantity} with ${field}`;
        for (const [to, quality] of writers) yield { name: about, from: "rgba", to, options: { quality }, sizes, make: n => {
            const [width, height] = sides(n);
            return { data: paint(width, height, at), raw: { width, height } };
        } };
        for (const [saver, [from]] of Object.entries(savers)) for (const [size, reduce] of reductions) for (const [to, quality] of [["rgba", 90], ["webp", 80]])
            yield { name: `${about}, ${saver}${size}`, from, to, options: { quality }, sizes, make: async n => ({ ...await save(saver, ...sides(n), paint(...sides(n), at)), width: reduce(sides(n)[0]) }) };
    }
    // The writer looks for the steps of a slope of alpha again, but only in files with losses.
    for (const [quantity, sides, sizes] of [shapes[0], ...movieShapes.slice(1)]) yield { name: `the ${quantity} with a slope of alpha`, from: "rgba", to: "webp", options: { quality: 80 }, sizes, make: n => {
        const [width, height] = sides(n);
        return { data: paint(width, height, (x, y) => (rgb(...[0, 8, 16].map(by => 96 + (mix(x, y) >> by & 63))) & 0xffffff00 | 1 + (x + 2 * y >> 2) % 254) >>> 0), raw: { width, height } };
    } };
    // Only the number of colors changes.
    for (const [to, quality] of writers) for (const [small, large] of [[2, 16], [64, 256], [257, 4096], [16384, 65536]]) yield {
        name: "the colors", from: "rgba", to, options: { quality }, sizes: [small, large, large], make: colors => ({ data: paint(256, 256, (x, y) => color(x + 256 * y, colors)), raw: { width: 256, height: 256 } }),
    };
    for (const [name, [saver, each, fill]] of Object.entries(fillers)) for (const to of saver === "jpeg" ? ["rgba", "repacked"] : ["rgba"]) yield {
        name: `the bytes with ${name}`, from: savers[saver][0], to, options: { quality: 90 }, sizes: [1 << 12, 1 << 16, Math.floor(MOST_BYTES / each) - 1000], make: async n => {
            const { data } = await save(saver, 64, 64, paint(64, 64, fields["23 colors"]));
            return { data: fill(data, n) };
        },
    };
    // Profiles with more and more bytes behind their curves: two that say the same as sRGB, and two that become short. One of these keeps its curve.
    for (const [kind, how] of Object.entries({ "a table": { curve: "table" }, "a formula": { curve: "formula" }, "the colors of a screen": { space: "p3" }, "a gamma of 2.2": { space: "adobe", curve: "gamma" } })) yield {
        name: `the bytes of a color profile with ${kind}`, from: "png", to: "webp", options: { quality: 80 }, sizes: [1 << 12, 1 << 16, MOST_PROFILE - 10_000], make: async n => {
            const profile = Buffer.concat([profileWith(how), Buffer.alloc(n)]);
            profile.writeUInt32BE(profile.length);
            return { data: withProfile((await save("png", 64, 64, paint(64, 64, fields["23 colors"]))).data, profile) };
        },
    };
    for (const to of ["rgba", "repacked"]) yield {
        name: "the bytes of a color profile in JPEG", from: "jpeg", to, options: { quality: 90 }, sizes: [1 << 12, 1 << 16, MOST_PROFILE - 10_000], make: async n => {
            const { data } = await save("jpeg", 64, 64, paint(64, 64, fields["23 colors"]));
            return { data: insert(data, 2, segments(0xe2, n, (i, all) => Buffer.concat([Buffer.from("ICC_PROFILE\0"), Buffer.of(i + 1, all), Buffer.alloc(Math.min(n, 65000), i + 1)]))) };
        },
    };
    // Frames that change a pixel, a row, a column or everything
    for (const [w, h] of [[16, 16], [1, 2048], [2048, 1], [64, 64], [256, 256]]) for (const [change, fw, fh] of [["a pixel", 1, 1], ["a row", w, 1], ["a column", 1, h], ["all", w, h]])
        for (const field of ["23 colors", "250 colors", "holes"]) for (const [from, make] of [["gif", gifFile], ["png", pngFile], ...field === "holes" ? [["webp"]] : []]) for (const [to, quality] of movieWriters) for (const [size, reduce] of reductions) yield {
            name: `the frames, ${change} of ${w} × ${h}, ${field}${size}`, from, to, options: { quality }, sizes: w * h > 1 << 13 ? [5, 20, MOST_FRAMES] : w * h > 1 << 9 ? [20, 80, MOST_FRAMES] : [250, MOST_FRAMES, MOST_FRAMES], make: n => {
                // The places in a WebP file are even.
                const place = (i, size, all, step) => size === all ? 0 : 2 * (step * i % Math.ceil(all / 2));
                const parts = many(n, i => i ? { x: place(i >> 1, fw, w, 43), y: place(i >> 1, fh, h, 73), w: fw, h: fh, other: i & 1 } : { x: 0, y: 0, w, h });
                if (!make) return { data: flatMovie.webp(w, h, parts), parts, width: reduce(w) };
                return { data: make({ w, h, plays: 0, shared: true, frames: parts.map((part, i) => ({ ...part, pixels: paint(part.w, part.h, fields[field], i), delay: 2, unit: 100, gone: 0, blend: 0 })) }), parts, width: reduce(w) };
            },
        };
    // GIF files with runs and too many colors for lossless frames, see choose_way() in gif.c
    for (const [quantity, sides, sizes] of movieShapes) for (const [size, reduce] of reductions) yield {
        name: `the ${quantity} of a GIF movie with runs of 250 colors${size}`, from: "gif", to: "webp", options: { quality: 80 }, sizes, make: n => {
            const [w, h] = sides(n), parts = many(2, () => ({ x: 0, y: 0, w, h }));
            const pixels = i => paint(w, h, (x, y) => color((x >> 3) + 7 * (y >> 3) + i, 250));
            return { data: gifFile({ w, h, plays: 0, shared: true, frames: parts.map((part, i) => ({ ...part, pixels: pixels(i), delay: 2, unit: 100, gone: 0, blend: 0 })) }), parts, width: reduce(w) };
        },
    };
    // Some pixels change all over the picture, and change back. An animated PNG file stores just those. If the picture is regular without them, it tries that and goes back, see
    // add_changes() in png-writer.c.
    const patterns = { noise: (x, y) => color(mix(x, y), 250), letters: fields.letters, "a pattern": (x, y) => color(x + 3 * y, 23) };
    for (const [pattern, at] of Object.entries(patterns)) for (const [quantity, sides, sizes, frames = () => 3] of [...movieShapes, ["frames", () => [61, 64], [20, 80, MOST_FRAMES], n => n]])
        for (const [from, make] of [["gif", gifFile], ["png", pngFile]]) for (const [size, reduce] of reductions.slice(0, 2)) yield {
            name: `the ${quantity} with some changes of ${pattern}${size}`, from, to: "png", options: { quality: 100 }, sizes, make: n => {
                const [w, h] = sides(n), parts = many(frames(n), () => ({ x: 0, y: 0, w, h }));
                const pixels = i => paint(w, h, (x, y) => i % 2 && mix(x + 5 * i, y) % 10 === 0 ? color(mix(x, y) + i, 250) : at(x, y));
                return { data: make({ w, h, plays: 0, shared: true, frames: parts.map((part, i) => ({ ...part, pixels: pixels(i), delay: 2, unit: 100, gone: 0, blend: 0 })) }), parts, width: reduce(w) };
            },
        };
    // Mostly white pages with some lines of text, which get 8 times smaller. The JPEG reader asks whether a file is one, see is_page().
    const page = (x, y) => y % 56 < 9 ? fields.letters(x, y % 56) : 0xffffffff;
    for (const [to, quality] of [["rgba", 90], ["webp", 80]]) yield { name: "the height of a page", from: "jpeg", to, options: { quality }, sizes: [1100, 2200, Math.floor(MOST_PIXELS / 1024)], make: async n => ({ ...await save("jpeg", 1024, n, paint(1024, n, page)), width: 128 }) };
    // JPEG files with the same pixels in fewer bytes, see jpeg-repack.c
    for (const field of ["23 colors", "a slope with noise", "a circle"]) for (const [quantity, sides, sizes] of shapes) for (const saver of ["jpeg", "progressive"])
        yield { name: `the ${quantity} of a repacked file with ${field}, ${saver}`, from: "jpeg", to: "repacked", options: {}, sizes, make: n => save(saver, ...sides(n), paint(...sides(n), fields[field])) };
    // quality: "auto" looks at some macroblocks, and at least at one of each row.
    for (const [quantity, sides, sizes] of shapes) for (const from of ["png", "jpeg"]) for (const [to, quality, lossless] of [["webp", 80, false], ["jpeg", 75, "auto"]]) for (const [dense, field] of [[0, "a slope with noise"], [2, "a slope with noise"], [2, "letters"]]) yield {
        name: `the ${quantity} of a picture whose quality is found, ${from} to ${to}${dense ? `, for a dense screen, ${field}` : ""}`, from, to, options: { quality, dense, ways: look | chosen({ lossless }) }, sizes, make: n => save(from, ...sides(n), paint(...sides(n), fields[field])),
    };
    // Files of all kinds, and parts of them, as they are and smaller
    const parts = { ", cut": (w, h) => [w, Math.ceil(h / 2)], ", cut and reduced": (w, h) => [Math.ceil(w / 3), Math.ceil(h / 6)] };
    const [stills, movies] = await addNoise(() => v, []);
    for (const kind of [...stills, ...movies]) for (const [quantity, sides, sizes] of movieShapes) {
        await addNoise(() => v, sizes.slice(0, 2).map(n => [kind, ...sides(n)]));
        for (const [to, quality] of movies.includes(kind) ? movieWriters : [["rgba", 90], ["webp", 80]]) for (const [size, reduce] of reductions) yield { name: `the ${quantity} of ${kind}${size}`, to, options: { quality }, sizes, make: n => {
            const [w, h] = sides(n);
            return { data: source(kind, w, h), kind, w, h, width: reduce(w) };
        } };
        for (const [size, cut] of Object.entries(parts)) yield { name: `the ${quantity} of ${kind}${size}`, to: "webp", options: { quality: 80 }, sizes, make: n => {
            const [w, h] = sides(n), [width, height] = cut(w, h);
            return { data: source(kind, w, h), kind, w, h, width, height };
        } };
    }
}

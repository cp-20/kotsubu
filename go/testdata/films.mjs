// Animations that become AVIF files or not, for rules.mjs. Each has a name and the file.
import sharp from "sharp";
import { apng, flatMovie } from "../../test/inputs.mjs";
import { source } from "../../test/memory-cases.mjs";

// Something moves over hills and through a band that never changes. `clear` tells which frames have a hole.
const drawn = (w, h, count, channels, clear = () => false) => Array.from({ length: count }, (_, i) => Buffer.from(Array.from({ length: w * h }, (_, k) => {
    const x = k % w, y = Math.floor(k / w), band = y > h * .7;
    const color = band ? [40, 60 + (x >> 4) * 9 % 90, 120] : Math.hypot(x - 20 - 9 * i, y - h / 3) < h / 6 ? [230, 80, 40] : [90 + (x >> 3) * 2 % 100, 140 + (y >> 3) % 60, 200];
    return channels === 3 ? color : [...color, clear(i) && x < 30 && y < 20 ? 0 : 255];
}).flat()));
const film = (w, h, count, channels = 3, clear) => sharp(Buffer.concat(drawn(w, h, count, channels, clear)), { raw: { width: w, height: h * count, channels, pageHeight: h } });
const small = film(120, 90, 6), wide = film(400, 250, 4);

export const films = await Promise.all([
    ["a GIF animation", small.clone().gif({ loop: 0, delay: [40, 90, 40, 200, 10, 40] })],
    ["a GIF animation that plays once", small.clone().gif({ loop: 1 })],
    ["a GIF animation that plays four times", small.clone().gif({ loop: 4 })],
    ["a WebP animation with losses", small.clone().webp({ quality: 70, loop: 2, delay: 70 })],
    ["a WebP animation in P3", small.clone().withIccProfile("p3").webp({ lossless: true })],
    ["a PNG animation", apng(120, 90, drawn(120, 90, 4, 4), [[1, 10], [1, 20], [3, 10], [0, 0]], 1)],
    ["a transparent GIF animation", film(120, 90, 5, 4, () => true).gif()],
    ["a transparent WebP animation", film(120, 90, 5, 4, () => true).webp({ quality: 80 })],
    ["a GIF animation that gets a hole", film(120, 90, 5, 4, i => i === 3).gif()],
    ["a PNG animation that gets a hole", apng(120, 90, drawn(120, 90, 4, 4, i => i === 3), Array(4).fill([1, 10]), 0)],
    // With so few pixels, or so little time, it stays WebP.
    ["a tiny GIF animation", film(40, 30, 3).gif()],
    ["a WebP animation that takes long as AVIF", wide.clone().webp({ quality: 80 })],
    ["a GIF file with one frame", film(120, 90, 1).gif()],
    ["a GIF file with one transparent frame", film(120, 90, 1, 4, () => true).gif()],
].map(async ([name, file]) => [name, Buffer.isBuffer(file) ? file : await file.toBuffer()]));

// A GIF file for which the time matters, because it has many bytes
let n = 1;
const noise = Buffer.from(Array.from({ length: 300 * 200 * 2 * 3 }, () => (n = n * 48271 % 0x7fffffff) % 256));
films.push(["a GIF animation with noise", await sharp(noise, { raw: { width: 300, height: 400, channels: 3, pageHeight: 200 } }).gif({ dither: 0 }).toBuffer()]);
films.push(["half a GIF animation", films[0][1].subarray(0, films[0][1].length >> 1)], ["half a WebP animation", films[3][1].subarray(0, films[3][1].length >> 1)]);

// A GIF file without compression: all codes have 9 bits, because the table begins anew before they get longer.
function plain(w, h, count) {
    const palette = Buffer.from(Array.from({ length: 768 }, (_, i) => i * 7919 % 256)), u16 = v => Buffer.from([v, v >> 8]), size = u16(w), high = u16(h);
    const frames = Array.from({ length: count }, () => {
        const codes = new Uint8Array(Math.ceil((w * h + Math.ceil(w * h / 250) + 2) * 9 / 8) + 1); let bit = 0;
        const put = code => { codes[bit >> 3] |= code << (bit & 7); codes[(bit >> 3) + 1] |= code >> 8 - (bit & 7); bit += 9; };
        for (let i = 0; i < w * h; i++) { if (i % 250 === 0) put(256); put((n = n * 48271 % 0x7fffffff) >> 8 & 255); }
        put(257);
        const data = Buffer.from(codes.buffer, 0, bit + 7 >> 3), pieces = [];
        for (let i = 0; i < data.length; i += 255) { const part = data.subarray(i, i + 255); pieces.push(Buffer.from([part.length]), part); }
        return Buffer.concat([Buffer.from([33, 249, 4, 0, 5, 0, 0, 0, 44, 0, 0, 0, 0]), size, high, Buffer.from([0, 8]), ...pieces, Buffer.alloc(1)]);
    });
    return Buffer.concat([Buffer.from("GIF89a"), size, high, Buffer.from([0xf7, 0, 0]), palette, ...frames, Buffer.from(";")]);
}

// A frame with more than 2,400,000 pixels is too large, unless it gets smaller. With all of its noise, a file of the next one would have more than
// 12 MiB. The last one just fits.
const large = [["a GIF animation with large frames", await sharp({ create: { width: 1800, height: 1400 * 2, channels: 3, background: "#a83" } }).raw().toBuffer().then(data => sharp(data, { raw: { width: 1800, height: 2800, channels: 3, pageHeight: 1400 } }).gif({ keepDuplicateFrames: true }).toBuffer())],
    ["a GIF animation with much noise", plain(1600, 1450, 2)],
    // With more than 1000 frames, it only becomes AVIF if there is more time.
    ["a GIF animation with many frames", plain(40, 40, 1100)],
    ["a PNG animation of the largest size", source("fullDeepMovie", 1448, 1448)]];

const auto = { format: "auto", quality: "auto", accept: "image/avif,image/webp" };
const options = [
    { format: "avif" }, { format: "avif", quality: "auto", width: 77 }, { format: "avif", quality: 30, effort: "small", colors: "fine" }, { format: "avif", quality: 100, effort: "fast" }, { format: "avif", quality: 80, colors: "simple", height: 41 },
    auto, { ...auto, effort: "small" }, ...[1, 5, 20, 50, Infinity].map(cpuMs => ({ ...auto, cpuMs })), { ...auto, effort: "small", cpuMs: 10 }, { ...auto, quality: 80, width: 100 }, { ...auto, quality: 100 }, { ...auto, lossless: true }, { ...auto, accept: "image/avif" }, { ...auto, accept: "image/avif,image/png;q=0" }, { ...auto, accept: "image/avif,image/png;q=0,image/jpeg;q=0" },
];
// Something that moves, with a frame more than effort "small" takes for AVIF: each one after the first counts with 300 × 200 pixels and a sixteenth of all.
// Its results are small, because planted.mjs repeats this for each mistake.
const long = flatMovie.gif(1600, 1400, Array.from({ length: 1332 }, (_, i) => i ? { x: 10 * (i * 3 % 100), y: 10 * (i * 7 % 90), w: 300, h: 200, other: i % 2 } : { x: 0, y: 0, w: 1600, h: 1400 }));

export const moving = [
    ["a long GIF animation", long, "convert", { format: "avif", effort: "small", width: 80 }],
    ...films.flatMap(([name, file]) => [...options.map(o => [name, file, "convert", o]), [name, file, "optimize", { format: "avif", quality: 60 }], [name, file, "optimize", auto]]),
    ...large.flatMap(([name, file]) => [{ format: "avif", quality: name.includes("noise") ? 100 : 60 }, auto, { ...auto, width: 200 }, { ...auto, cpuMs: 20 }].map(o => [name, file, "convert", o])),
];

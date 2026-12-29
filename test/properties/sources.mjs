// Files of ordinary pictures as other programs write them: JPEG for photos, PNG or WebP for screens and drawings, and GIF for recordings
import sharp from "sharp";
import { draw, record } from "./ordinary.mjs";

/** How the file of such a picture is made: { as, quality, ... } */
export function formFor({ one, often }, { kind, move }) {
    if (move) return one([{ as: "gif", colors: 256 }, { as: "gif", colors: 256 }, { as: "gif", colors: 64, dither: 0 }, { as: "webp", quality: 80 }, { as: "webp", lossless: true }]);
    const photo = ["photo", "scan", "collage"].includes(kind), lossy = [{ as: "jpeg", quality: one([75, 85, 92, 98]), ...often(30) && { chromaSubsampling: "4:4:4" }, ...often(30) && { progressive: true } }, { as: "webp", quality: one([75, 90]) }], exact = [{ as: "png" }, { as: "png" }, { as: "png", palette: true }, { as: "webp", lossless: true }];
    return one(photo ? [lossy[0], lossy[0], lossy[0], lossy[1], exact[0]] : ["icon", "pixels"].includes(kind) ? exact : [...exact, ...exact, lossy[0], lossy[1]]);
}

/** The file, and its picture or movie: { file, movie } */
export async function ordinaryFile(numbers, { as, ...how }) {
    const movie = numbers.move ? record(numbers) : { ...numbers, frames: [{ x: 0, y: 0, ...draw(numbers) }] }, { w, h, frames } = movie;
    return { movie, file: await fileOfPixels(movie, { as, ...how }) };
}
export async function fileOfPixels({ w, h, frames }, { as, ...how }) {
    const all = frames.length === 1 ? Buffer.from(frames[0].pixels.buffer, frames[0].pixels.byteOffset, frames[0].pixels.byteLength) : Buffer.concat(frames.map(({ pixels: p }) => Buffer.from(p.buffer, p.byteOffset, p.byteLength)));
    const image = sharp(all, { raw: { width: w, height: h * frames.length, channels: 4, ...frames.length > 1 && { pageHeight: h } }, limitInputPixels: false });
    if (as === "jpeg") image.flatten({ background: "#fff" });
    if (as === "png") how = { compressionLevel: 6, ...how };
    if (as === "webp") how = { effort: 1, ...how };
    if (as === "gif") how = { effort: 1, ...how };
    return image[as]({ ...how, ...frames.length > 1 && { delay: frames.map(f => f.time ?? 100), loop: 0 } }).toBuffer();
}

/** The options that somebody could choose for it */
export function wishFor({ one, often, some, between }, { w, h, move }) {
    const format = move ? one(["webp", "webp", "webp", "webp", "png"]) : one(["webp", "webp", "webp", "webp", "webp", "jpeg", "jpeg", "png", "png", "baseline-jpeg"]), widths = [64, 128, 200, 256, 320, 360, 480, 640, 800, 1000, 1200].filter(n => n < w);
    return { format, ...format !== "png" && { quality: one([60, 75, 80, 80, 80, 90, 90, 90, 95, 100, between(1, 100)]) }, ...widths.length && often(w * h > 1.5e6 ? 90 : 65) && { width: often(85) ? one(widths) : 1 + some(w) } };
}

/** What people see in front of white: the mean square of the differences of two results as a peak signal-to-noise ratio in dB, at most 99 */
export async function likeness(a, b) {
    const [one, two] = await Promise.all([a, b].map(data => sharp(data, { pages: -1, limitInputPixels: false }).flatten({ background: "#fff" }).toColourspace("srgb").removeAlpha().raw().toBuffer({ resolveWithObject: true })));
    if (one.info.width !== two.info.width || one.info.height !== two.info.height || one.data.length !== two.data.length) return -1;
    let sum = 0;
    for (let i = 0; i < one.data.length; i++) sum += (one.data[i] - two.data[i]) ** 2;
    return sum ? Math.min(99, 10 * Math.log10(65025 * one.data.length / sum)) : 99;
}

/** What kind of WebP file this is */
export function kindOfFile(data) {
    const text = Buffer.from(data.buffer, data.byteOffset, data.length);
    if (text.toString("latin1", 0, 4) !== "RIFF") return "";
    const found = [];
    for (let at = 12; at + 8 <= text.length;) { const name = text.toString("latin1", at, at + 4), n = text.readUInt32LE(at + 4); if (name === "ANMF") { found.push(...text.subarray(at + 24, at + 40).toString("latin1").includes("VP8L") ? ["L"] : ["l"]); } else if (name === "VP8 " || name === "VP8L") found.push(name === "VP8L" ? "lossless" : "lossy"); at += 8 + n + (n & 1); }
    return found.length < 2 ? found[0] ?? "" : `${found.filter(x => x === "L").length}L+${found.filter(x => x === "l").length}l`;
}

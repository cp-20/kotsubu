// Pictures of the size and kind that people have, like photos, screens, drawings and text, in files from the encoders of other programs, with what cameras and editors add to them.
// The pictures of pictures.mjs are small and aim at borders. These ones reach the ways that a reader only takes for large files.
import sharp from "sharp";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { turned } from "./pictures.mjs";
import { chunk, exifOf } from "./png.mjs";

const clamp = v => v < 0 ? 0 : v > 255 ? 255 : v | 0;

/** The sides of such a picture: usually some hundred pixels, often close to a multiple of 8 or 16, and at most `most` pixels together */
export function sidesFor({ one, often, between }, most) {
    const side = () => { const n = often(12) ? between(1, 60) : often(75) ? between(60, 700) : between(700, 2600); return often(40) ? Math.max(1, (n >> 4 << 4) + one([-1, 0, 1, 2, 7, 8, 9])) : n; };
    for (;;) { const w = side(), h = side(); if (w * h <= most) return [w, h]; }
}

/** Soft light and shadows: `octaves` grids of random numbers, each one finer and weaker than the last one. About -1 to 1 */
function clouds({ some }, w, h, octaves, rough) {
    const out = new Float32Array(w * h);
    for (let k = 0, cell = Math.max(4, Math.max(w, h) / 2), strength = 0.6; k < octaves && cell >= 2; k++, cell /= 2, strength *= rough) {
        const across = Math.ceil(w / cell) + 2, grid = Float32Array.from({ length: across * (Math.ceil(h / cell) + 2) }, () => (some(2001) - 1000) / 1000 * strength);
        for (let y = 0, i = 0; y < h; y++) {
            const v = y / cell, row = Math.floor(v), b = v - row, top = row * across;
            for (let x = 0; x < w; x++, i++) {
                const u = x / cell, column = Math.floor(u), a = u - column, at = top + column;
                out[i] += (grid[at] * (1 - a) + grid[at + 1] * a) * (1 - b) + (grid[at + across] * (1 - a) + grid[at + across + 1] * a) * b;
            }
        }
    }
    return out;
}

const styles = {
    // Light, two directions of color, objects with edges, and noise of a sensor
    photo(random, w, h) {
        const { some, one, between, often } = random, light = clouds(random, w, h, 8, one([0.45, 0.6, 0.75])), warm = clouds(random, w, h, 4, 0.5), base = between(40, 200), depth = between(40, 160), noise = one([0, 2, 5, 12]), tint = one([10, 30, 80]);
        const things = Array.from({ length: some(8) }, () => ({ x: some(w), y: some(h), r: between(3, Math.max(4, w >> 2)), add: [some(161) - 80, some(161) - 80, some(161) - 80] })), out = new Uint8Array(3 * w * h);
        for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) {
            let r = base + depth * light[i] + tint * warm[i], g = base + depth * light[i], b = base + depth * light[i] - tint * warm[i];
            for (const t of things) if ((x - t.x) ** 2 + (y - t.y) ** 2 < t.r ** 2) r += t.add[0], g += t.add[1], b += t.add[2];
            const n = noise && some(2 * noise + 1) - noise;
            out[3 * i] = clamp(r + n), out[3 * i + 1] = clamp(g + n), out[3 * i + 2] = clamp(b + n);
        }
        if (often(8)) out.subarray(0, 3 * w * (h >> 3)).fill(0); // a black bar as in videos
        return out;
    },
    // Panels, lines and small marks like letters
    screen(random, w, h) {
        const { some, one, between } = random, out = new Uint8Array(3 * w * h), dark = some(3) === 0, colors = [dark ? [24, 26, 30] : [255, 255, 255], dark ? [44, 48, 54] : [244, 245, 247], [some(256), some(256), some(256)], [0, 112, 243], [220, 53, 69]];
        const fill = (x0, y0, x1, y1, c) => { for (let y = Math.max(0, y0); y < Math.min(h, y1); y++) for (let x = Math.max(0, x0); x < Math.min(w, x1); x++) out.set(c, 3 * (y * w + x)); };
        fill(0, 0, w, h, colors[0]);
        for (let n = between(2, 10); n; n--) { const x = some(w), y = some(h); fill(x, y, x + between(1, w), y + between(1, Math.max(2, h >> 1)), one(colors)); }
        for (let n = Math.min(400, w * h >> 9); n; n--) {
            const x = some(w), y = some(h), ink = dark ? 220 : 40, letters = between(2, 14);
            for (let k = 0; k < letters; k++) for (let j = 0; j < 8; j++) for (let i = 0; i < 5; i++) if (some(5) < 2 && y + j < h && x + 6 * k + i < w) out.fill(one([ink, ink, 128]), 3 * ((y + j) * w + x + 6 * k + i), 3 * ((y + j) * w + x + 6 * k + i) + 3);
        }
        return out;
    },
    // Areas of a few colors with soft edges
    drawing(random, w, h) {
        const { some, between } = random, out = new Uint8Array(3 * w * h).fill(some(4) ? 255 : some(256)), n = between(1, 9);
        for (let k = 0; k < n; k++) {
            const [cx, cy, a, b] = [some(w), some(h), between(2, w), between(2, h)], c = [some(256), some(256), some(256)], square = some(2);
            for (let y = Math.max(0, cy - b); y < Math.min(h, cy + b); y++) for (let x = Math.max(0, cx - a); x < Math.min(w, cx + a); x++) {
                const u = (x - cx) / a, v = (y - cy) / b, inside = square ? Math.min((1 - Math.abs(u)) * a, (1 - Math.abs(v)) * b) : (1 - Math.hypot(u, v)) * Math.min(a, b), part = Math.min(1, Math.max(0, inside));
                if (part) for (let q = 0, at = 3 * (y * w + x); q < 3; q++) out[at + q] = Math.round(out[at + q] * (1 - part) + c[q] * part);
            }
        }
        return out;
    },
    // A scanned page
    page(random, w, h) {
        const { some, between } = random, out = new Uint8Array(3 * w * h), high = between(8, 24), wide = Math.ceil(w / 3) + 1, marks = Uint8Array.from({ length: wide * (Math.ceil(h / 3) + 1) }, () => some(5) < 2), paper = between(225, 255), noise = some(6);
        for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) out.fill(clamp((y % high < high * 0.6 && marks[Math.floor(y / 3) * wide + Math.floor(x / 3)] ? 30 : paper) + (noise && some(noise))), 3 * i, 3 * i + 3);
        return out;
    },
};
export const looks = Object.keys(styles);

/** Such a picture: { w, h, rgb } or { w, h, rgba } with a soft or hard edge around something */
export function shot(random, look, w, h, clear) {
    const rgb = styles[look](random, w, h);
    if (!clear) return { w, h, data: rgb, channels: 3 };
    const { some, one } = random, data = Buffer.alloc(4 * w * h), r = Math.min(w, h) * (40 + some(60)) / 100, soft = one([1, 1, 4, 30]);
    for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) data[4 * i] = rgb[3 * i], data[4 * i + 1] = rgb[3 * i + 1], data[4 * i + 2] = rgb[3 * i + 2], data[4 * i + 3] = clamp(255 * (r - Math.hypot(x - w / 2, y - h / 2)) / soft);
    return { w, h, data, channels: 4 };
}
export const rawOf = ({ w, h, data, channels }) => sharp(data, { raw: { width: w, height: h, channels }, limitInputPixels: false });

/* ---- What programs add to files ---- */

const words = (n, big = true) => { const b = Buffer.alloc(2); big ? b.writeUInt16BE(n) : b.writeUInt16LE(n); return b; };
const segment = (marker, data) => Buffer.concat([Buffer.of(255, marker), words(data.length + 2), data]);
const text = n => Buffer.from("<x:xmpmeta xmlns:x='adobe:ns:meta/'>".padEnd(n, "\u0020kotsubu "), "latin1").subarray(0, n);

/** A JPEG file with other segments in front of its tables, between them, and behind its end. None of them says anything about the pixels. */
function dressJpeg(file, { some, one, often, between }) {
    const small = segment(0xdb, Buffer.alloc(65, 1)), notes = [
        () => segment(0xfe, text(between(0, 300))), () => segment(0xe1, Buffer.concat([Buffer.from("http://ns.adobe.com/xap/1.0/\0"), text(between(30, 5000))])),
        () => segment(0xed, Buffer.concat([Buffer.from("Photoshop 3.0\x008BIM\x04\x04\0\0\0\0"), Buffer.alloc(2 * some(50))])),
        // A small picture inside of the segment has markers of its own.
        () => segment(0xe1, Buffer.concat([Buffer.from("Exif\0\0"), exifOf(1, { little: often(50), more: one([0, 40]) }), Buffer.of(255, 0xd8), small, Buffer.of(255, 0xd9)])),
        () => segment(0xe2, Buffer.concat([Buffer.from("MPF\0II*\0\x08\0\0\0"), Buffer.alloc(some(80))])), () => segment(0xe0 + between(3, 13), Buffer.from(text(some(70)))),
        () => segment(0xe0, Buffer.concat([Buffer.from("JFXX\0\x13"), Buffer.of(2, 2), Buffer.alloc(12, 200)])), () => segment(0xe2, Buffer.alloc(between(0, 65533), 255)),
    ], parts = [file.subarray(0, 2)];
    for (let at = 2; ;) {
        const marker = file[at + 1], size = 2 + file.readUInt16BE(at + 2);
        // The first one stays in front, as JFIF says, unless there is none.
        if (at > 2 || marker !== 0xe0) for (let n = one([0, 0, 1, 1, 2]); n; n--) parts.push(one(notes)());
        // Any number of bytes 255 may stand in front of a marker.
        if (often(10)) parts.push(Buffer.alloc(between(1, 9), 255));
        if (marker === 0xda) { parts.push(file.subarray(at)); break; }
        parts.push(file.subarray(at, at += size));
    }
    // Phones put more pictures behind the end.
    if (often(25)) parts.push(one([Buffer.alloc(between(1, 5000)), file, Buffer.from("SEFT")]));
    return Buffer.concat(parts);
}

function dressPng(file, { some, one, often, between }) {
    const rgb = file[25] === 2 || file[25] === 6, notes = [
        ["tEXt", () => Buffer.concat([Buffer.from("Software\0"), text(some(200))])], ["iTXt", () => Buffer.concat([Buffer.from("XML:com.adobe.xmp\0\0\0\0\0"), text(some(3000))])], ["zTXt", () => Buffer.from("Comment\0\0\x78\x9c\x03\0\0\0\0\x01", "latin1")],
        ["pHYs", () => Buffer.concat([Buffer.alloc(3), Buffer.of(1 + some(200)), Buffer.alloc(3), Buffer.of(1 + some(200), some(2))])], ["tIME", () => Buffer.of(7, 233, 1 + some(12), 1 + some(28), some(24), some(60), some(60))],
        ["bKGD", () => rgb ? Buffer.alloc(6, 0).fill(some(200), 1, 2) : undefined], ["sBIT", () => file[25] === 2 ? Buffer.of(5, 6, 5) : undefined], ["vpAg", () => Buffer.alloc(9)], ["prVt", () => Buffer.alloc(some(99))],
    ], late = new Set(["tEXt", "iTXt", "zTXt", "tIME", "prVt"]), used = new Set(), parts = [file.subarray(0, 8)];
    const add = names => { const [name, make] = one(names), data = !used.has(name) || name.endsWith("Xt") ? make() : undefined; used.add(name); if (data) parts.push(chunk(name, data)); };
    let begun = false, table = false;
    for (let at = 8; at < file.length;) {
        const name = file.toString("latin1", at + 4, at + 8), end = at + 12 + file.readUInt32BE(at);
        if (name === "PLTE" || name === "tRNS") table = true;
        // Most of them have to stand in front of the table, and nothing may stand between chunks with data.
        if (at > 8 && !(begun && name === "IDAT")) for (let n = some(3); n; n--) add(table || begun ? notes.filter(([n]) => late.has(n)) : notes);
        if (name === "IDAT") begun = true;
        parts.push(file.subarray(at, end)), at = end;
    }
    if (often(15)) parts.push(Buffer.alloc(between(1, 900), some(256)));
    return Buffer.concat(parts);
}

function dressWebp(file, { some, one, often, between }) {
    const list = [];
    for (let at = 12; at + 8 <= file.length;) { const size = file.readUInt32LE(at + 4); list.push([file.toString("latin1", at, at + 4), file.subarray(at + 8, at + 8 + size)]); at += 8 + size + (size & 1); }
    if (list[0][0] !== "VP8X") {
        const [name, data] = list[0], [w, h, alpha] = name === "VP8L" ? [(data.readUInt32LE(1) & 0x3fff) + 1, (data.readUInt32LE(1) >>> 14 & 0x3fff) + 1, data.readUInt32LE(1) >>> 28 & 1] : [data.readUInt16LE(6) & 0x3fff, data.readUInt16LE(8) & 0x3fff, 0], head = Buffer.alloc(10);
        head[0] = alpha << 4, head.writeUIntLE(w - 1, 4, 3), head.writeUIntLE(h - 1, 7, 3), list.unshift(["VP8X", head]);
    }
    const head = Buffer.from(list[0][1]), unknown = () => [one(["ABCD", "Xtra", "junk"]), Buffer.alloc(some(40), 7)], out = [["VP8X", head]];
    for (const entry of list.slice(1)) { if (entry[0] !== "ALPH" && entry[0] !== "VP8 " && entry[0] !== "ANMF" && often(20)) out.push(unknown()); out.push(entry); }
    if (often(60)) head[0] |= 8, out.push(["EXIF", exifOf(1, { little: often(50), more: one([0, 1, 40]) })]);
    if (often(60)) head[0] |= 4, out.push(["XMP ", text(between(1, 2000))]);
    if (often(30)) out.push(unknown());
    const body = Buffer.concat(out.flatMap(([name, data]) => { const size = Buffer.alloc(4); size.writeUInt32LE(data.length); return [Buffer.from(name), size, data, Buffer.alloc(data.length & 1)]; })), size = Buffer.alloc(4);
    size.writeUInt32LE(body.length + 4);
    return Buffer.concat([Buffer.from("RIFF"), size, Buffer.from("WEBP"), body, often(10) ? Buffer.alloc(between(1, 50), 1) : Buffer.alloc(0)]);
}

function dressGif(file, { some, one, often }) {
    const table = file[10] & 128 ? 3 << (file[10] & 7) + 1 : 0, first = 13 + table, note = data => Buffer.concat([Buffer.of(33, 254), ...data.length ? [Buffer.of(data.length), data] : [], Buffer.of(0)]);
    const notes = Array.from({ length: 1 + some(3) }, () => one([() => note(text(some(255))), () => Buffer.concat([Buffer.of(33, 255, 11), Buffer.from("XMP DataXMP"), Buffer.of(20), text(20), Buffer.of(0)]), () => Buffer.concat([Buffer.of(33, 255, 11), Buffer.from("ICCRGBG1012"), Buffer.of(4, 1, 2, 3, 4, 0)])])());
    return Buffer.concat([file.subarray(0, first), ...notes, file.subarray(first, -1), ...often(50) ? [note(text(9))] : [], Buffer.of(59), ...often(20) ? [Buffer.alloc(some(100))] : []]);
}

/** The same file with what cameras, phones and editors add. */
export const dressed = (file, number) => {
    const random = ownChance(number, 1);
    return file[0] === 0xff ? dressJpeg(file, random) : file[0] === 0x89 ? dressPng(file, random) : file[0] === 0x52 ? dressWebp(file, random) : dressGif(file, random);
};

/* ---- Files ---- */

const factors = ["4:4:4", "4:2:0", "4:2:0"];
/** How another program writes a picture: { kind, ...settings of sharp } */
export function writerFor({ one, often, some, between }, clear) {
    const kind = one(clear ? ["png", "webp", "webp", "tiff", "gif"] : ["jpeg", "jpeg", "jpeg", "jpeg", "webp", "webp", "png", "tiff", "gif"]);
    return { kind, ...{
        jpeg: () => ({ quality: one([10, 40, 60, 75, 80, 85, 92, 95, 100]), chromaSubsampling: one(factors), progressive: often(40), optimiseCoding: often(60), ...often(25) && { mozjpeg: true }, ...often(12) && { gray: true } }),
        webp: () => ({ ...one([{ lossless: true }, { quality: between(1, 100) }, { quality: 80 }, { nearLossless: true, quality: 60 }]), effort: some(7), alphaQuality: one([100, 80, 10]), smartSubsample: often(30), preset: one(["default", "photo", "picture", "drawing", "icon", "text"]) }),
        png: () => ({ compressionLevel: one([0, 1, 6, 9]), adaptiveFiltering: often(60), progressive: often(25), ...often(35) && { palette: true, colours: one([2, 4, 16, 100, 256]), dither: one([0, 1]) } }),
        tiff: () => ({ compression: one(["none", "lzw", "deflate", "packbits", "jpeg"]), predictor: one(["none", "horizontal"]), quality: 90, ...often(40) && { tile: true, tileWidth: 16 * between(1, 20), tileHeight: 16 * between(1, 20) } }),
        gif: () => ({ colours: one([2, 7, 64, 256]), dither: one([0, 0.5, 1]), effort: one([1, 7]), ...often(20) && { progressive: true } }),
    }[kind]() };
}

/** The file that this writer makes, with a JPEG file in a TIFF file only for opaque pictures */
export async function writtenBy(picture, { kind, gray, ...how }) {
    let image = rawOf(picture);
    if (gray) image = image.toColourspace("b-w");
    if (kind === "tiff" && how.compression === "jpeg" && picture.channels > 3) how = { ...how, compression: "lzw" };
    return image[kind](how).toBuffer();
}
/** Whether such a file keeps each pixel, or programs may round differently */
export const keepsAll = ({ kind, compression, lossless, mixed }) => kind === "png" || kind === "gif" || kind === "tiff" && compression !== "jpeg" || kind === "webp" && !!lossless && !mixed;

/** Why the light of a smaller picture isn't right, or nothing. Files with losses have samples beyond black and white, and a reader that makes them smaller while it reads mixes these before
 *  it cuts them off. sharp does so, too: it's enough to be as close to its result as to the mean light. With fewer samples for colors (`half`), those of `pixels` were already cut off
 *  when somebody put some between them. */
export async function lightWrong({ w: W, h: H, pixels: small }, { w, h, pixels }, file, { grid, orientation = 1, half, soft } = {}) {
    const blocks = file[0] === 0xff, { worst, place } = lightOff(small, W, H, pixels, w, h, { grid, blocks }), most = soft ? 10 : half ? 2 : blocks ? 1.5 : 1;
    if (worst <= most) return;
    if (blocks || file.toString("latin1", 12, 16) === "VP8 " || file[0] === 0x49 || file[0] === 0x4d) {
        const [a, b] = orientation > 4 ? [H, W] : [W, H], { data } = await sharp(file, { limitInputPixels: false }).resize(a, b, { fit: "fill" }).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
        const theirs = turned({ w: a, h: b, pixels: new Uint32Array(data.buffer.slice(data.byteOffset, data.byteOffset + data.length)) }, orientation);
        if (lightOff(small, W, H, theirs.pixels, W, H, { grid, blocks }).worst <= most) return;
    }
    return `the light of ${place}`;
}

/** Whether a GIF file has a frame that goes away and has no transparent color. Browsers leave nothing there, as our definition says (disposal in native/proofs/Spec/Gif.lean), but sharp and ffmpeg the background color. */
export function clearsToColor(file) {
    if (file[0] !== 0x47) return false;
    for (let at = 13 + (file[10] & 128 ? 3 << (file[10] & 7) + 1 : 0); file[at] !== 59 && at < file.length;) {
        if (file[at] === 33 && file[at + 1] === 249 && (file[at + 3] >> 2 & 7) === 2 && !(file[at + 3] & 1)) return true;
        at += file[at] === 33 ? 2 : 11 + (file[at + 9] & 128 ? 3 << (file[at + 9] & 7) + 1 : 0);
        while (file[at]) at += file[at] + 1;
        at++;
    }
    return false;
}

/* ---- Animations ---- */

/** Screens like those of a recording: something moves, scrolls, gets brighter, appears, or everything changes at once. { w, h, channels, data } with all screens below each other, and how often it changes */
export function recorded(random, w, h, count, clear) {
    const { some, one, often, between } = random, look = one(looks), first = shot(random, look, w, h, clear), { channels } = first, size = channels * w * h, data = Buffer.alloc(size * count);
    data.set(first.data);
    let way = one(["thing", "scroll", "light", "spots", "same"]), last = first.data, at = [some(w), some(h)];
    const move = [some(9) - 4, some(9) - 4], thing = [between(1, 40), between(1, 40)], color = [some(256), some(256), some(256), 255];
    for (let k = 1; k < count; k++) {
        if (often(15)) way = one(["thing", "scroll", "light", "spots", "same", "cut"]);
        let next = Buffer.from(way === "thing" ? first.data : last);
        const set = (x, y, c) => { if (x >= 0 && y >= 0 && x < w && y < h) for (let q = 0; q < channels; q++) next[channels * (y * w + x) + q] = c[q]; };
        if (way === "cut") next = Buffer.from(shot(random, one(looks), w, h, clear).data);
        if (way === "thing") { at = at.map((v, i) => v + move[i]); for (let y = 0; y < thing[1]; y++) for (let x = 0; x < thing[0]; x++) set(at[0] + x, at[1] + y, color); }
        if (way === "scroll") { const by = channels * w * Math.min(h, between(1, 9)); next.copyWithin(0, by); }
        if (way === "light") for (let i = 0; i < size; i++) if (i % channels < 3) next[i] = Math.min(255, next[i] + 3);
        if (way === "spots") for (let n = between(1, 20); n; n--) set(some(w), some(h), often(clear ? 50 : 0) ? [0, 0, 0, 0] : [some(256), some(256), some(256), 255]);
        data.set(next, size * k), last = next;
    }
    return { w, h, channels, count, data };
}

/** How another program writes an animation */
export const filmerFor = ({ one, often, some, between }) => one([
    () => ({ kind: "gif", colours: one([8, 64, 256]), dither: one([0, 0, 1]), effort: one([1, 4, 10]), interFrameMaxError: one([0, 0, 2, 8]), interPaletteMaxError: one([0, 3, 20]), reuse: often(50) }),
    () => ({ kind: "webp", ...one([{ lossless: true }, { quality: one([20, 75, 90]) }]), effort: some(5), minSize: often(50), mixed: often(50), smartSubsample: often(20), alphaQuality: one([100, 50]) }),
])();
export const filmed = ({ w, h, channels, count, data }, { kind, ...how }, times) =>
    sharp(data, { raw: { width: w, height: h * count, channels, pageHeight: h }, limitInputPixels: false })[kind]({ ...how, delay: times, loop: 0 }).toBuffer();

/* ---- Comparisons ---- */

/** Sums of all samples above and to the left of each place, for a channel multiplied with alpha */
function sumsOf(pixels, w, h, k) {
    const sums = new Float64Array((w + 1) * (h + 1));
    for (let y = 0, i = 0; y < h; y++) for (let x = 0, row = 0; x < w; x++, i++) {
        const p = pixels[i], a = p >>> 24;
        row += k === 3 ? a : (p >>> 8 * k & 255) * a / 255;
        sums[(y + 1) * (w + 1) + x + 1] = sums[y * (w + 1) + x + 1] + row;
    }
    // The sum up to a place between two pixels
    const at = (x, y) => {
        const c = Math.min(w - 1, Math.floor(x)), r = Math.min(h - 1, Math.floor(y)), a = x - c, b = y - r, i = r * (w + 1) + c;
        return (sums[i] * (1 - a) + sums[i + 1] * a) * (1 - b) + (sums[i + w + 1] * (1 - a) + sums[i + w + 2] * a) * b;
    };
    return (x0, y0, x1, y1) => (at(x1, y1) - at(x0, y1) - at(x1, y0) + at(x0, y0)) / ((x1 - x0) * (y1 - y0));
}

/** How far a smaller picture is away from the mean light of what it shows: for squares of up to 8 × 8 of its pixels, compared with how much the light changes there. { worst, place }
 *  - Less than four rows or columns alone, at an edge, may be five times as far away. With `blocks`, they don't count: a reader that makes the blocks of a JPEG file smaller keeps sharp
 *    edges, which reach into the next pixels, and the last ones have samples behind the picture.
 *  - With `grid`, a pixel is the mean of four samples and not of all (KERNEL_GRID in native/resize.h). Patterns with regular rows, such as text, get much lighter or darker then. */
export function lightOff(small, W, H, pixels, w, h, { grid, blocks }) {
    let worst = 0, place = "";
    // So few pixels say nothing about how much the light changes.
    if (W < 3 || H < 3) return { worst, place };
    for (const k of [0, 1, 2, 3]) {
        const before = sumsOf(pixels, w, h, k), now = sumsOf(small, W, H, k), across = w / W, down = h / H;
        for (let y = 0; y < H; y += 8) for (let x = 0; x < W; x += 8) {
            const x1 = Math.min(W, x + 8), y1 = Math.min(H, y + 8), off = Math.abs(now(x, y, x1, y1) - before(x * across, y * down, x1 * across, y1 * down));
            if (off < 1.5 || (blocks && Math.min(x1 - x, y1 - y) < 4)) continue;
            // The filters reach up to three pixels beyond the square.
            let low = 255, high = 0;
            for (let j = Math.max(0, y - 3); j < Math.min(H, y1 + 3); j++) for (let i = Math.max(0, x - 3); i < Math.min(W, x1 + 3); i++) { const v = before(i * across, j * down, (i + 1) * across, (j + 1) * down); if (v < low) low = v; if (v > high) high = v; }
            const ratio = (off - 1.5) / ((grid ? 40 : 0.5) + (grid ? 0.35 : 0.1) * (high - low)) / (Math.min(x1 - x, y1 - y) < 4 ? 5 : 1);
            if (ratio > worst) worst = ratio, place = `channel ${k} of the square at (${x}, ${y}) is off by ${off.toFixed(2)}, where the light goes from ${low.toFixed(0)} to ${high.toFixed(0)}`;
        }
    }
    return { worst, place };
}

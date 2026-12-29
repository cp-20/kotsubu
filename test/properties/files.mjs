// The same picture or animation in other files: GIF, BMP, TIFF, and lossless WebP from our own writer. `source` says how, and pictures that a format
// can't hold go into another one. So a test can make the pixels simpler without looking at the file.
import { all as profiles, profileWith } from "./profiles.mjs";
import { deflateSync } from "node:zlib";
import { formsOf, pngFile } from "./png.mjs";

const u16 = n => [n & 255, n >> 8 & 255], channels = p => [p & 255, p >>> 8 & 255, p >>> 16 & 255];

/* ---- GIF ---- */

/** LZW codes of a picture with this many bits for a color. The table begins again at each multiple of `clear` pixels, or when it is full. With `late`, it stays full. */
function lzw(indices, bits, { clear = Infinity, late } = {}) {
    const bytes = [], start = 1 << bits;
    let table, size, held = 0, count = 0, current = -1;
    const put = code => { for (held |= code << count, count += size; count > 7; count -= 8, held >>>= 8) bytes.push(held & 255); };
    const again = () => { put(start), table = new Map(), size = bits + 1; };
    size = bits + 1, again();
    for (let i = 0; i < indices.length; i++) {
        const key = current * 4096 + indices[i];
        if (current < 0) current = indices[i];
        else if (table.has(key) && i % clear) current = table.get(key);
        else {
            put(current);
            const code = start + 2 + table.size;
            if (code === 1 << size && size < 12) size++;
            if (i % clear === 0 || code > 4095 && !late) again();
            else if (code < 4096) table.set(key, code);
            current = indices[i];
        }
    }
    if (current >= 0) {
        put(current);
        if (start + 2 + table.size === 1 << size && size < 12) size++;
    }
    put(start + 1);
    if (count) bytes.push(held & 255);
    return bytes;
}

/** Whether a GIF file can have these frames: alpha is 0 or 255, there are enough colors, and transparent pixels leave what is behind them. */
const fitsGif = ({ frames }) => frames.every((f, i) => {
    const colors = new Set(f.pixels.map(p => p < 0x1000000 ? 0 : p));
    return colors.size < 257 && [...colors].every(p => p === 0 || p >= 0xff000000) && (f.blend || !i || !colors.has(0));
});

function gifFile({ w, h, frames, plays = 0 }, { interlaced, shared, version = "GIF89a", piece = 255, notes, bare, spare = 0, ...codes }) {
    const parts = [Buffer.from(version), u16(w), u16(h)], all = frames.map(f => new Set(f.pixels.map(p => p < 0x1000000 ? 0 : p))), together = new Set(all.flatMap(set => [...set]));
    // A table can have more colors than the pixels need. With many, a file can be read in another way.
    const tableOf = set => { const list = [...set, ...Array.from({ length: Math.min(spare, 256 - set.size) }, (_, i) => 0xff000000 + i * 0x30507)], bits = Math.max(1, Math.ceil(Math.log2(list.length))); return { bits, places: new Map([...set].map((p, i) => [p, i])), bytes: Array.from({ length: 1 << bits }, (_, i) => channels(list[i] ?? 0)).flat() }; };
    const common = shared && together.size < 257 ? tableOf(together) : undefined;
    parts.push([common ? 0xf0 | common.bits - 1 : 0, 0, 0], common?.bytes ?? []);
    if (plays !== 1 && frames.length > 1) parts.push([33, 255, 11, ...Buffer.from("NETSCAPE2.0"), 3, 1, ...u16(plays && plays - 1), 0]);
    frames.forEach((f, i) => {
        const { bits, places, bytes } = common ?? tableOf(all[i]), none = places.get(0), rows = interlaced ? [[0, 8], [4, 8], [2, 4], [1, 2]].flatMap(([y, step]) => { const all = []; for (; y < f.h; y += step) all.push(y); return all; }) : [...Array(f.h).keys()];
        const indices = rows.flatMap(y => Array.from(f.pixels.subarray(y * f.w, (y + 1) * f.w), p => places.get(p < 0x1000000 ? 0 : p))), size = Math.max(2, bits), data = lzw(indices, size, codes);
        if (notes) parts.push([33, 254, 3, 1, 2, 3, 0]);
        // A frame without a control stays, and has no time and no transparent color.
        if (!bare || none !== undefined || f.gone || frames.length > 1) parts.push([33, 249, 4, (f.gone ?? 0) + 1 << 2 | (none !== undefined), ...u16(Math.round((f.time ?? 0) / 10)), none ?? 0, 0]);
        // A control still counts if something else is between it and its frame.
        if (notes) parts.push([33, 254, 2, i, 0, 0]);
        parts.push([44, ...u16(f.x), ...u16(f.y), ...u16(f.w), ...u16(f.h), (interlaced ? 64 : 0) | (common ? 0 : 128 | bits - 1)], common ? [] : bytes, [size]);
        for (let at = 0; at < data.length; at += piece) { const part = data.slice(at, at + piece); parts.push([part.length], part); }
        parts.push([0]);
    });
    return Buffer.concat([...parts.map(p => Buffer.from(p)), Buffer.of(59)]);
}

/* ---- BMP ---- */

function bmpFile({ w, h, frames: [{ pixels }] }, { bits = 24, down }) {
    const colors = new Map();
    for (const p of pixels) if (colors.size < 257 && !colors.has(p)) colors.set(p, colors.size);
    if (colors.size > 1 << bits) bits = 24;
    const line = Math.ceil(w * bits / 32) * 4, table = bits < 9 ? 4 << bits : 0, file = Buffer.alloc(54 + table + line * h);
    file.write("BM");
    [[2, file.length], [10, 54 + table], [14, 40], [18, w], [22, down ? -h : h], [26, bits << 16 | 1], [34, line * h]].forEach(([at, v]) => file.writeInt32LE(v, at));
    if (table) [...colors.keys()].forEach((p, i) => file.set(channels(p).reverse(), 54 + 4 * i));
    for (let y = 0; y < h; y++) for (let x = 0, from = 54 + table + line * (down ? y : h - 1 - y); x < w; x++) {
        const p = pixels[y * w + x];
        if (table) file[from + (x * bits >> 3)] |= colors.get(p) << 8 - bits - (x * bits & 7);
        else file.set(channels(p).reverse(), from + x * bits / 8);
    }
    return file;
}

/* ---- TIFF ---- */

function packBits(row) {
    const out = [];
    for (let i = 0; i < row.length;) {
        let n = 1;
        while (n < 128 && row[i + n] === row[i]) n++;
        if (n > 1) out.push(257 - n, row[i]);
        else {
            while (n < 128 && i + n < row.length && row[i + n] !== row[i + n + 1]) n++;
            out.push(n - 1, ...row.subarray(i, i + n));
        }
        i += n;
    }
    return Buffer.from(out);
}

/** `rows` is the height of a strip, or with `tiled` the height of a tile that is as wide as `tiled` says. */
export function tiffFile({ w, h, frames: [{ pixels }] }, { big, rows = 7, tiled, packed = 1, deep, apart, predicted, orientation = 1, photos }) {
    const opaque = pixels.every(p => p >= 0xff000000), samples = opaque ? 3 : 4, unit = deep ? 2 : 1, list = [], across = tiled || w, tall = tiled ? 16 * Math.ceil(rows / 16) : rows;
    for (const planes of apart ? Array.from({ length: samples }, (_, k) => [k]) : [[...Array(samples).keys()]])
        for (let top = 0; top < h; top += tall) for (let left = 0; left < w; left += across) {
            const some = [];
            for (let y = top; y < top + tall && (tiled || y < h); y++) {
                const row = Buffer.alloc(across * planes.length * unit), values = [];
                for (let x = left; x < left + across; x++) for (const k of planes) values.push((pixels[Math.min(y, h - 1) * w + Math.min(x, w - 1)] >>> 8 * k & 255) * (deep ? 257 : 1));
                const n = planes.length, stored = predicted && packed === 8 ? values.map((v, i) => v - (i < n ? 0 : values[i - n]) & (deep ? 0xffff : 255)) : values;
                stored.forEach((v, i) => deep ? big ? row.writeUInt16BE(v, 2 * i) : row.writeUInt16LE(v, 2 * i) : row[i] = v);
                some.push(packed === 32773 ? packBits(row) : row);
            }
            list.push(packed === 8 ? deflateSync(Buffer.concat(some), { level: 1 }) : Buffer.concat(some));
        }
    // Each strip or tile can be a JPEG file instead.
    if (photos) list.splice(0, Infinity, ...photos), packed = 7;
    const places = [];
    let end = 8;
    for (const part of list) places.push(end), end += part.length + (part.length & 1);
    // Tags: number, kind (3 for 16 bits, 4 for 32) and values
    const tags = [[256, 4, w], [257, 4, h], [258, 3, ...Array(samples).fill(8 * unit)], [259, 3, packed], [262, 3, photos ? 6 : 2], ...tiled ? [] : [[273, 4, ...places]], [274, 3, orientation], [277, 3, samples],
        ...tiled ? [] : [[278, 4, tall], [279, 4, ...list.map(p => p.length)]], [284, 3, apart ? 2 : 1], ...predicted && packed === 8 ? [[317, 3, 2]] : [],
        ...tiled ? [[322, 4, across], [323, 4, tall], [324, 4, ...places], [325, 4, ...list.map(p => p.length)]] : [], ...opaque ? [] : [[338, 3, 2]]];
    const number = (v, n) => { const b = Buffer.alloc(n); if (n === 2) big ? b.writeUInt16BE(v) : b.writeUInt16LE(v); else big ? b.writeUInt32BE(v) : b.writeUInt32LE(v); return b; };
    let far = end + 2 + 12 * tags.length + 4;
    const more = [], entries = tags.map(([tag, kind, ...values]) => {
        const data = Buffer.concat(values.map(v => number(v, kind === 3 ? 2 : 4))), here = data.length <= 4;
        if (!here) more.push(data);
        const entry = Buffer.concat([number(tag, 2), number(kind, 2), number(values.length, 4), here ? Buffer.concat([data, Buffer.alloc(4 - data.length)]) : number(far, 4)]);
        if (!here) far += data.length;
        return entry;
    });
    return Buffer.concat([Buffer.from(big ? "MM" : "II"), number(42, 2), number(end, 4), ...list.flatMap(p => [p, Buffer.alloc(p.length & 1)]), number(tags.length, 2), ...entries, number(0, 4), ...more]);
}

/* ---- Any of them ---- */

/** How a file is made: { kind, ... }. All of it is a choice that can go away when an example gets smaller. */
export function sourceFor({ some, one, often, between }, moving) {
    const kind = one(moving ? ["png", "png", "gif", "gif", "webp"] : ["png", "png", "png", "gif", "bmp", "tiff", "webp"]), maybe = (value, percent = 40) => often(percent) ? value : undefined;
    const chosen = {
        png: () => ({ form: some(12), interlaced: maybe(true, 25), filters: maybe(Array.from({ length: 1 + some(5) }, () => some(5)), 80), rest: maybe(255), cuts: maybe(Array.from({ length: 1 + some(4) }, () => one([0, 0, 0.001, some(1000) / 1000, 1]))), level: maybe(one([0, 6, 9]), 50), ...!moving && { orientation: maybe(1 + some(8), 12), profile: maybe(often(10) ? 66000 + 4 * some(900) : often(40) ? one(Object.keys(profiles)) : 4 * some(40), 12), low: maybe(1 + some(250)), gamma: maybe(one([1000, 30000, 43181, 43182, 45455, 47847, 47848, 50000, 100000, 999, 10000000, 10000001]), 12), srgb: maybe(true, 15) } }),
        gif: () => ({ interlaced: maybe(true), shared: maybe(true, 60), clear: maybe(one([1, 2, 250, 1000])), late: maybe(true, 30), piece: maybe(one([1, 2, 254])), notes: maybe(true, 20), bare: maybe(true, 20), spare: maybe(one([1, 20, 70, 250, 250]), 60) }),
        bmp: () => ({ bits: one([1, 4, 8, 24, 32]), down: maybe(true) }),
        tiff: () => ({ big: maybe(true), rows: maybe(between(1, 40)), tiled: maybe(16 * between(1, 4)), packed: one([1, 8, 32773]), deep: maybe(true, 25), apart: maybe(true, 30), predicted: maybe(true), orientation: maybe(1 + some(8), 12) }),
        webp: () => ({ profile: maybe(often(40) ? one(Object.keys(profiles)) : 4 * some(40), 12) }),
    }[kind]();
    if (chosen.orientation && kind === "png") chosen.exif = maybe({ little: maybe(true), more: maybe(one([1, 40, 130])), gap: maybe(2 * some(9)), other: maybe(one(["long", "nine"]), 25), last: maybe(true, 25) }, 80);
    return { kind, ...Object.fromEntries(Object.entries(chosen).filter(([, v]) => v !== undefined)) };
}

/** The orientation in a file of this kind. A picture that doesn't fit into a format goes into a PNG file without it. */
export const orientationOf = ({ kind, orientation = 1, exif }) => (kind === "png" || kind === "tiff") && !exif?.other ? orientation : 1;
/** Whether the file has an RGB profile. One for gray samples would be another kind. */
export const hasProfile = ({ kind, form = 0, profile }, pixels) => { const forms = formsOf(pixels); return profile !== undefined && (kind === "webp" || kind === "png" && (forms[form % forms.length][0] & 2) > 0); };

/** The pixels that a PNG file with this gamma shows. It doesn't count next to an sRGB chunk or a profile, or close to the usual 1 / 2.2 (PNG, 13.13). With 16 bits, the nearest level comes from all of them. */
export function lit(pixels, source) {
    const { kind, gamma, srgb } = source;
    if (kind !== "png" || !gamma || srgb || hasProfile(source, pixels) || gamma < 1000 || gamma > 1e7 || gamma >= 43182 && gamma <= 47847) return pixels;
    const levels = Array.from({ length: 256 }, (_, v) => Math.floor(255 * (v / 255) ** (1 / (gamma * 2.2 / 1e5)) + 0.5));
    return pixels.map(p => (p & 0xff000000 | levels[p & 255] | levels[p >>> 8 & 255] << 8 | levels[p >>> 16 & 255] << 16) >>> 0);
}

/** The simplest PNG file with the same orientation and profile, whose header says as much about alpha as that of this source. A filter for smaller pictures only knows the header. */
export function plainOf({ frames: [{ pixels }] }, source) {
    const { kind, form = 0 } = source;
    const forms = formsOf(pixels), [type] = forms[form % forms.length], opaque = pixels.every(p => p >= 0xff000000);
    return { kind: "png", form: kind === "png" && opaque && type < 4 ? forms.findIndex(([type, depth]) => type === 2 && depth === 8) : 0,
        orientation: orientationOf(source), profile: hasProfile(source, pixels) ? source.profile : undefined, ...kind === "png" && { gamma: source.gamma, srgb: source.srgb } };
}

/** An RGB profile without tags, and with so many bytes behind its header, or the one with this name in profiles.mjs */
export function profileOf(more) {
    if (typeof more === "string") return profileWith(profiles[more]);
    const data = Buffer.alloc(132 + more);
    data.writeUInt32BE(data.length), data.write("RGB ", 16), data.write("acsp", 36);
    return data;
}

/** The file of a movie { w, h, frames, plays }. `engine` makes WebP files from PNG files. */
export function fileOf(movie, { kind, form = 0, filters, profile, low, ...how }, engine) {
    const alone = movie.frames.length === 1, [first] = movie.frames, opaque = first.pixels.every(p => p >= 0xff000000);
    if (kind === "gif" && fitsGif(movie)) return gifFile(movie, how);
    if (kind === "bmp" && alone && opaque) return bmpFile(movie, how);
    if (kind === "tiff" && alone) return tiffFile(movie, how);
    let forms = alone ? formsOf(first.pixels) : [[6, 8], [6, 16]];
    // A gamma also sees the lower bytes. So it only gets files that don't need any.
    if (how.gamma && kind === "png") low = 0, forms = forms.map(one => one[2]?.close ? forms[0] : one);
    const file = pngFile(movie, kind === "png" ? forms[form % forms.length] : [6, 8], { ...kind === "png" && { ...how, low, filter: filters && (y => filters[y % filters.length]) }, profile: hasProfile({ kind, form, profile }, first.pixels) ? profileOf(profile) : undefined });
    return kind === "webp" ? Buffer.from(engine.convert(file, { format: "webp", quality: 100 }).data) : file;
}

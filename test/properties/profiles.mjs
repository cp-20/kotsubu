// Color profiles as programs write them: three primary colors and a curve, without any of their texts
import { deflateSync, inflateSync } from "node:zlib";
import { chunk } from "../inputs.mjs";

const number = (v, bytes) => { const b = Buffer.alloc(bytes); b.writeUIntBE(v % 2 ** (8 * bytes) + (v < 0 ? 2 ** (8 * bytes) : 0), 0, bytes); return b; };
const fixed = v => number(Math.round(65536 * v), 4);

/** X, Y and Z of red, green and blue for the white D50, in 65536ths */
export const primaries = {
    srgb: [28578, 14581, 912, 25241, 46981, 6362, 9376, 3972, 46799],
    p3: [33759, 15807, -69, 19135, 45367, 2745, 10296, 4363, 51385],
    adobe: [39956, 20389, 1277, 13453, 41000, 3991, 9779, 4147, 48820],
    prophoto: [52269, 18877, 0, 8860, 46653, 0, 2054, 6, 54073],
    rec2020: [44137, 18287, -127, 10858, 44260, 1965, 8195, 2989, 52223],
};
const light = x => x <= 0.04045 ? x / 12.92 : ((x + 0.055) / 1.055) ** 2.4;
const table = values => Buffer.concat([Buffer.from("curv\0\0\0\0"), number(values.length, 4), ...values.map(v => number(v, 2))]);
const formula = (form, ...values) => Buffer.concat([Buffer.from("para\0\0\0\0"), number(form, 2), number(0, 2), ...values.map(fixed)]);
export const curves = {
    table: table(Array.from({ length: 1024 }, (_, i) => Math.round(65535 * light(i / 1023)))),
    small: table(Array.from({ length: 26 }, (_, i) => Math.round(65535 * light(i / 25)))),
    formula: formula(3, 2.4, 1 / 1.055, 0.055 / 1.055, 1 / 12.92, 0.04045),
    longer: formula(4, 2.4, 1 / 1.055, 0.055 / 1.055, 1 / 12.92, 0.04045, 0, 0),
    gamma: table([563]),
    power: formula(0, 2.2),
};

/** A profile with these tags, after `change` moved some numbers of the colors. All curves are the same data. */
export function profileWith({ space = "srgb", curve = "table", change = [], version = 2, more = [] } = {}) {
    const colors = primaries[space].map((v, i) => v + (change[i] ?? 0)), part = i => Buffer.concat([Buffer.from("XYZ \0\0\0\0"), ...colors.slice(3 * i, 3 * i + 3).map(v => number(v, 4))]);
    const text = Buffer.from("text\0\0\0\0nothing\0"), parts = [part(0), part(1), part(2), curves[curve], text, ...more.map(name => name === "A2B0" ? Buffer.from("mft2") : text)];
    const places = [], tags = [["cprt", 4], ["rXYZ", 0], ["gXYZ", 1], ["bXYZ", 2], ["rTRC", 3], ["gTRC", 3], ["bTRC", 3], ...more.map((name, i) => [name, 5 + i])];
    let at = 132 + 12 * tags.length;
    for (const p of parts) places.push(at), at += p.length + 3 & ~3;
    const file = Buffer.alloc(at);
    file.writeUInt32BE(at), file[8] = version, file.write("mntrRGB XYZ ", 12), file.write("acsp", 36), file.write("0000f6d6000100000000d32d", 68, "hex"), file.writeUInt32BE(tags.length, 128);
    tags.forEach(([name, i], k) => { file.write(name, 132 + 12 * k), file.writeUInt32BE(places[i], 136 + 12 * k), file.writeUInt32BE(parts[i].length, 140 + 12 * k); });
    parts.forEach((p, i) => p.copy(file, places[i]));
    return file;
}

/** Those that say the same as sRGB, and those that don't */
export const same = { "with a table": {}, "with a small table": { curve: "small" }, "with a formula": { curve: "formula", version: 4 }, "with the longer formula": { curve: "longer", version: 4 },
    "with the note of Canon": { more: ["ucmI"] }, "with other rounding": { curve: "formula", change: [-14, -7, 0, 12, 11, 4, -3, -1, -17] } };
export const others = { "Display P3": { space: "p3", curve: "formula", version: 4 }, "Adobe RGB": { space: "adobe", curve: "gamma" }, "ProPhoto RGB": { space: "prophoto", curve: "power", version: 4 }, "Rec. 2020": { space: "rec2020", curve: "table" },
    "sRGB with a gamma of 2.2": { curve: "gamma" }, "sRGB with a power of 2.2": { curve: "power", version: 4 }, "sRGB with a table of colors": { version: 4, curve: "formula", more: ["A2B0"] }, "sRGB with an unknown tag": { more: ["zzzz"] },
    "sRGB with a red that is 2 % brighter": { change: [572, 292, 18] }, "a screen of a Mac": { space: "p3", change: [-235, 91, 1, 357, 846, 45, -122, -756, -46], more: ["vcgt", "ndin", "mmod", "vcgp", "aarg", "aagg", "aabg"] } };

export const all = { ...same, ...others };

/** What a profile with a curve for each channel says: its primary colors, and the light of 256 samples. Or undefined for one with something else in it */
export function meaningOf(file) {
    const tags = new Map(Array.from({ length: file.readUInt32BE(128) }, (_, i) => 132 + 12 * i).map(at => [file.toString("latin1", at, at + 4), file.readUInt32BE(at + 4)]));
    const known = ("rXYZ gXYZ bXYZ rTRC gTRC bTRC desc cprt wtpt bkpt chad chrm dmnd dmdd vued view lumi meas tech dscm meta ucmI " +
        "vcgt vcgp ndin mmod aarg aagg aabg flux").split(" ");
    if (!known.slice(0, 6).every(name => tags.has(name)) || [...tags.keys()].some(name => !known.includes(name))) return;
    const fixed = at => file.readInt32BE(at) / 65536;
    const curveAt = at => {
        if (file.toString("latin1", at, at + 4) === "para") {
            const form = file.readUInt16BE(at + 8), p = Array.from({ length: [1, 3, 4, 5, 7][form] }, (_, i) => fixed(at + 12 + 4 * i));
            return form < 3 ? x => x ** p[0] : x => x >= p[4] ? (p[1] * x + p[2]) ** p[0] + (p[5] ?? 0) : p[3] * x + (p[6] ?? 0);
        }
        const n = file.readUInt32BE(at + 8), value = i => file.readUInt16BE(at + 12 + 2 * i) / 65535;
        return n === 1 ? x => x ** (file.readUInt16BE(at + 12) / 256) : x => { const place = x * (n - 1), i = Math.min(Math.floor(place), n - 2); return value(i) + (value(i + 1) - value(i)) * (place - i); };
    };
    return { primaries: ["rXYZ", "gXYZ", "bXYZ"].flatMap(name => [8, 12, 16].map(i => file.readInt32BE(tags.get(name) + i))), lights: ["rTRC", "gTRC", "bTRC"].map(name => Array.from({ length: 256 }, (_, v) => curveAt(tags.get(name))(v / 255))) };
}

/** May a result have this profile in the place of the one of its source? It's the same, or a short one: with the same primary colors, and curves that move no
 *  sample by more than a quarter of the way to the next one. Rounding adds a bit. */
export function saysSame(bytes, source) {
    const found = bytes && Buffer.from(bytes);
    if (!found || found.equals(source)) return !!found;
    const [a, b] = [found, source].map(meaningOf), back = y => y <= 0.0031308 ? 12.92 * y : 1.055 * y ** (1 / 2.4) - 0.055;
    return !!a && !!b && found.length < 400 && found.length < source.length && a.primaries.join() === b.primaries.join() && a.lights.every((light, i) => light.every((y, v) => Math.abs(back(y) - back(b.lights[i][v])) <= 0.26 / 255));
}

/** A PNG, JPEG, WebP or TIFF file with this profile, which has none yet */
export function withProfile(file, profile) {
    const u16 = n => Buffer.of(n & 255, n >> 8), u32 = n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };
    const head = file.toString("latin1", 0, 4);
    if (head === "\x89PNG") return Buffer.concat([file.subarray(0, 33), chunk("iCCP", Buffer.concat([Buffer.from("x\0\0"), deflateSync(profile)])), file.subarray(33)]);
    if (file[0] === 255) {
        const parts = Array.from({ length: Math.ceil(profile.length / 60000) }, (_, i, all) => profile.subarray(60000 * i, 60000 * (i + 1)));
        return Buffer.concat([file.subarray(0, 2), ...parts.flatMap((data, i) => [Buffer.of(255, 0xe2, data.length + 16 >> 8, data.length + 16 & 255), Buffer.from("ICC_PROFILE\0"), Buffer.of(i + 1, parts.length), data]), file.subarray(2)]);
    }
    if (head === "RIFF") {
        const riff = (name, data) => Buffer.concat([Buffer.from(name), u32(data.length), data, Buffer.alloc(data.length & 1)]), simple = file.toString("latin1", 12, 16) !== "VP8X";
        const lossless = file[15] === 76, bits = lossless && file.readUInt32LE(21), [w, h] = lossless ? [bits & 0x3fff, bits >>> 14 & 0x3fff] : simple ? [(file.readUInt16LE(26) & 0x3fff) - 1, (file.readUInt16LE(28) & 0x3fff) - 1] : [];
        const start = simple ? riff("VP8X", Buffer.concat([u32(lossless && bits >>> 28 & 1 ? 16 : 0), u32(w).subarray(0, 3), u32(h).subarray(0, 3)])) : Buffer.from(file.subarray(12, 30));
        start[8] |= 32;
        return riff("RIFF", Buffer.concat([Buffer.from("WEBP"), start, riff("ICCP", profile), file.subarray(simple ? 12 : 30)]));
    }
    // A TIFF file whose first byte counts the least: a new directory at the end, behind the profile
    if (head !== "II*\0") throw Error("There is no place for a profile in such a file");
    const old = file.readUInt32LE(4), count = file.readUInt16LE(old), entries = Array.from({ length: count }, (_, i) => file.subarray(old + 2 + 12 * i, old + 14 + 12 * i));
    entries.push(Buffer.concat([u16(34675), u16(7), u32(profile.length), u32(file.length + (file.length & 1))]));
    entries.sort((a, b) => a.readUInt16LE() - b.readUInt16LE());
    const result = Buffer.concat([file, Buffer.alloc(file.length & 1), profile, Buffer.alloc(profile.length & 1), u16(entries.length), ...entries, u32(0)]);
    result.writeUInt32LE(result.length - 6 - 12 * entries.length, 4);
    return result;
}

/** The same file without its profile. Other readers apply it to the pixels. */
export function withoutProfile(file) {
    if (!profileIn(file)) return file;
    const copy = Buffer.from(file), png = copy[0] === 0x89, name = png ? "iCCP" : copy[0] === 255 ? "ICC_PROFILE" : "ICCP", at = copy.indexOf(name);
    if (png) return Buffer.concat([copy.subarray(0, at - 4), copy.subarray(at + 8 + copy.readUInt32BE(at - 4))]);
    if (name === "ICCP") copy[20] &= ~32;
    for (let i = at; i >= 0; i = copy[0] === 255 ? copy.indexOf(name, i) : -1) copy.write("none", i);
    return copy;
}

/** The profile in a PNG, JPEG or WebP file, or undefined */
export function profileIn(file) {
    if (file[0] === 255) {
        const parts = [];
        for (let at = 2; file[at] === 255 && file[at + 1] !== 0xda; at += 2 + file.readUInt16BE(at + 2)) if (file.toString("latin1", at + 4, at + 16) === "ICC_PROFILE\0") parts.push(file.subarray(at + 18, at + 2 + file.readUInt16BE(at + 2)));
        return parts.length ? Buffer.concat(parts) : undefined;
    }
    const png = file[0] === 0x89;
    for (let at = png ? 8 : 12; at + 8 <= file.length;) {
        const length = png ? file.readUInt32BE(at) : file.readUInt32LE(at + 4), name = file.toString("latin1", png ? at + 4 : at, png ? at + 8 : at + 4), data = file.subarray(at + 8, at + 8 + length);
        if (name === "ICCP") return data;
        if (name === "iCCP") return inflateSync(data.subarray(data.indexOf(0) + 2));
        at += png ? 12 + length : 8 + length + (length & 1);
    }
}

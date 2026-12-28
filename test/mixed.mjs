// Pictures whose parts are unlike each other, so that some rows tell nothing about the others
import { deflateSync } from "node:zlib";
import { chunk } from "./inputs.mjs";

/** A PNG file with color(x, y) = [red, green, blue, alpha] */
export function picture(w, h, color, profile) {
    const rows = Buffer.alloc((4 * w + 1) * h), head = Buffer.alloc(13);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) rows.set(color(x, y), y * (4 * w + 1) + 4 * x + 1);
    head.writeUInt32BE(w); head.writeUInt32BE(h, 4); head.set([8, 6], 8);
    const more = profile ? [chunk("iCCP", Buffer.concat([Buffer.from("p\0\0", "latin1"), deflateSync(profile)]))] : [];
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), ...more, chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

const hash = i => (Math.imul(Math.imul(i + 43, 0x9e3779b1) ^ i >>> 7, 0x85ebca77) >>> 0) / 2 ** 32;
const parts = {
    table: (x, y) => y % 16 === 15 ? [175, 182, 187, 255] : x % 97 ? [249, 250, 251, 255] : [229, 232, 234, 255],
    photo: (x, y) => [0, 40, 80].map(c => Math.round(128 + 60 * Math.sin((x + c) / 23) * Math.cos(y / 31) + 24 * hash(x + 9001 * y + c))).concat(255),
    // A gradient with some noise, and so is its alpha
    heading: (x, y) => [6 + x / 3 % 220, 6 + y / 2 % 220, 110 + 60 * Math.cos(x / 51 + y / 23)].map((c, i) => Math.floor(c + 16 * hash(x + 9001 * y + i))).concat(240 + Math.floor(16 * hash(x * 7 + 9001 * y))),
    tiles: (x, y) => { const c = Math.floor(2 ** 24 * hash(x % 16 + 16 * (y % 16))); return [c >> 16, c >> 8 & 255, c & 255, 255]; },
};
const places = {
    "above": (x, y) => y < 0.68, "below": (x, y) => y >= 0.32, "left": x => x < 0.5, "right": x => x >= 0.5, "in a corner": (x, y) => x < 0.6 && y < 0.6, "in the middle": (x, y) => Math.abs(y - 0.5) < 0.2,
};

// Colors that are close to each other, like threads or grains
const soft = {
    linen: (u, v) => { const x = 2 * Math.PI * u, y = 2 * Math.PI * v; return 0.5 * Math.sin(13 * x + Math.cos(4 * y)) + 0.31 * Math.sin(9 * y + Math.cos(x)) + 0.18 * Math.sin(x + y); },
    grain: (u, v, i) => 2 * hash(Math.round(97 * u) + 97 * Math.round(89 * v) + i) - 1,
};

/** A photo in a frame anywhere on a pattern that repeats after some rows */
export function* frames(w, h, count) {
    for (let i = 0; i < count; i++) {
        const at = k => hash(977 * i + 31 * k + w), p = 3 + Math.floor(60 * at(1)), q = 2 + Math.floor(62 * at(2)), a = 0.12 + 0.3 * at(3), b = 0.12 + 0.3 * at(4), left = (1 - a) * at(5), top = (1 - b) * at(6);
        const kind = [null, soft.linen, soft.grain][i % 3], tile = (x, y) => { if (kind) { const s = kind(x % p / p, y % q / q, i); return [194 + 18 * s, 212 + 15 * s, 237 + 16 * s, 255].map(Math.round); } const c = Math.floor(2 ** 24 * hash(x % p + 97 * (y % q) + i)); return [c >> 16, c >> 8 & 255, c & 255, 255]; };
        yield { name: `${["tiles", "linen", "grains"][i % 3]} of ${p} x ${q} below a photo at ${Math.round(100 * left)} %, ${Math.round(100 * top)} %`, file: picture(w, h, (x, y) =>
            x >= left * w && x < (left + a) * w && y >= top * h && y < (top + b) * h ? parts.photo(x, y) : tile(x, y)) };
    }
}

/** Gradients along the rows or the columns with some lines of text, as large as those for which a second file takes long */
export function* gradients() {
    const lines = (x, y) => y % 24 > 5 && y % 24 < 17 && x % 200 < 150 && hash(Math.floor(x / 2) * 7 + (y % 24 >> 1) * 131 + Math.floor(y / 24)) < 0.4;
    for (const [w, h] of [[1000, 499], [1000, 501], [900, 900]]) for (const left of [0.2, 0.68]) for (const along of ["rows", "columns"]) yield { name: `${w} x ${h}: text from ${left} on a gradient along the ${along}`, file: picture(w, h, (x, y) => {
        const part = along === "rows" ? x / (w - 1) : y / (h - 1);
        return x > left * w && x < 0.9 * w && y > 0.75 * h && y < 0.92 * h && lines(x, y) ? [24, 36, 65, 255] : [50 + 178 * part, 90 + 113 * part, 243, 255].map(Math.round);
    }) };
}

/** One part somewhere in another one */
export function* cases(w, h) {
    for (const [one, other] of [["heading", "table"], ["photo", "table"], ["photo", "tiles"], ["heading", "tiles"], ["table", "tiles"]]) for (const [place, inside] of Object.entries(places))
        yield { name: `a ${one} ${place} of ${other}`, file: picture(w, h, (x, y) => parts[inside(x / w, y / h) ? one : other](x, y)) };
}

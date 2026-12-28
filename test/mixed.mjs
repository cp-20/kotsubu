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

/** One part somewhere in another one */
export function* cases(w, h) {
    for (const [one, other] of [["heading", "table"], ["photo", "table"], ["photo", "tiles"], ["heading", "tiles"], ["table", "tiles"]]) for (const [place, inside] of Object.entries(places))
        yield { name: `a ${one} ${place} of ${other}`, file: picture(w, h, (x, y) => parts[inside(x / w, y / h) ? one : other](x, y)) };
}

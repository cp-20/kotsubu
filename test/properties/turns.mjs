// Animations that change their character on the way, for example from a few changed pixels to a new picture in each frame. They are for writers that decide by
// what was good for the last frame. Two of seven scenes take turns on one of eight grounds. All pixels are drawn again in each frame, so a writer has to find
// the changes. A bad choice still gives the right pixels, so sizes.mjs compares how large the files of two builds are.
//     node test/properties/turns.mjs [LANE LANES]        how many they are, and a hash of all of them: 0 40 has to give 69 and 99210b5197f76093
import { createHash } from "node:crypto";
import { chance } from "../../native/test/readers/sources.mjs";
import { gifOf } from "../screens.mjs";

const colors = Array.from({ length: 256 }, (_, i) => [i * 37 + 11 & 255, i * 107 & 255, i * 59 & 255]);

/** Functions that give the color of the pixel (x, y) */
export const grounds = some => {
    const t = Array.from({ length: 1024 }, () => some(16));
    return {
        checker: (x, y) => x + y & 1, dots: (x, y) => x % 5 === 2 && y % 3 === 2 ? 3 : 0, steps: (x, y) => x + y >> 2 & 7, tile: (x, y) => t[(x & 31) + 32 * (y & 31)],
        text: (x, y) => y % 18 < 4 || x % 7 === 0 ? 0 : t[x % 19 + 32 * (y % 18)] & 1, noise: () => some(256), flat: () => 5, few: () => some(4),
    };
};

/** Each scene changes the canvas `c` once for a frame, which is number k of the scene. */
export const scenes = {
    /** A few pixels everywhere */
    quiet: c => c.each((x, y, i) => c.some(97) ? c.s[i] : c.ground(x, y) + 40 & 255),
    /** A small box */
    still: (c, k) => c.box(8 + k * 5 % 40, 9, 30, 12, () => c.some(9)),
    /** Strips get wrong pixels, or lose them. */
    salt: (c, k) => c.strip(k, (x, y, i) => c.some(9) ? c.s[i] : c.some(200)),
    clean: (c, k) => c.strip(k, (x, y) => c.ground(x, y)),
    blink: (c, k) => c.each((x, y) => k & 1 || c.some(9) ? c.ground(x, y) : c.some(200)),
    full: c => c.each(() => c.some(256)),
    scroll: (c, k) => c.each((x, y) => c.ground(x + 3 * k, y + k)),
};

/** A canvas for these scenes. `s` has the number of the color of each pixel. */
export function canvas(some, ground, w, h) {
    const s = Uint8Array.from({ length: w * h }, (_, i) => ground(i % w, Math.floor(i / w)));
    const box = (x0, y0, bw, bh, f) => { for (let y = y0; y < Math.min(h, y0 + bh); y++) for (let x = x0; x < Math.min(w, x0 + bw); x++) s[y * w + x] = f(x, y, y * w + x); };
    return { s, some, ground, box, each: f => { for (let i = 0; i < s.length; i++) s[i] = f(i % w, Math.floor(i / w), i); },
        strip: (k, f) => { const tall = Math.max(1, Math.floor(h / 7)); box(0, k % 7 * tall, w, tall, f); } };
}

// How many frames each of the two scenes has in its turn
const lengths = [[4, 7], [9, 8], [8, 9], [16, 7], [1, 1], [2, 1], [7, 1], [3, 24]];

/** Number `lane` of `lanes` parts of all 2,744 animations, always the same ones: { a, b, g, la, lb, w, h, frames, gif } with the names of both scenes and the ground */
export function* turns(lane = 0, lanes = 1) {
    let n = 0;
    for (const a in scenes) for (const b in scenes) for (const g of ["checker", "dots", "steps", "tile", "text", "noise", "flat", "few"]) for (const [i, [la, lb]] of lengths.entries()) {
        if (a === b && i || n++ % lanes !== lane) continue;
        const { some } = chance(n * 7919 + 5), w = [131, 200, 360][n % 3], h = [97, 200, 144][(n >> 2) % 3], c = canvas(some, grounds(some)[g], w, h), frames = [];
        if (a === "clean") c.each((x, y, i) => some(9) ? c.s[i] : some(200));
        const take = () => frames.push({ x: 0, y: 0, w, h, indices: Uint8Array.from(c.s), gone: 1, delay: 5 });
        take();
        const short = la + lb < 10, rounds = short ? Math.ceil(24 / (la + lb)) : 1;
        for (let r = 0; r < rounds; r++) for (const [name, count] of [[a, la], [b, lb]]) for (let k = 0; k < count; k++) scenes[name](c, (short ? r : 0) + k), take();
        yield { a, b, g, la, lb, w, h, frames, gif: gifOf(w, h, colors, frames) };
    }
}

if (process.argv[1] === import.meta.filename) {
    const hash = createHash("sha256");
    let count = 0;
    for (const { gif } of turns(...process.argv.slice(2).map(Number))) hash.update(gif), count++;
    console.log(`${count} animations ${hash.digest("hex").slice(0, 16)}`);
}

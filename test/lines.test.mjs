// Nothing of a line stays on a flat place where somebody could see it. The limits for what an animation leaves out (native/slack.h) also have
// to hold for lines: with 1.2 times as much, white ones stayed on gray in recordings of notebooks, and no score noticed them. This test fails
// with such limits, and also without those for four pixels in a row and two above each other.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert } from "kotsubu";
import { linesOf } from "./lines.mjs";
import { gifOf, pngScreens } from "./screens.mjs";

const W = 64, H = 48, GRAY = 220;

/** The first screen has a bright line and a dark one beside it, with so many levels from gray. The second one is gray, apart from a small
 *  square that shows that something else changes. */
function file(kind, place, levels) {
    const on = (x, y) => ({ rows: y, columns: x, diagonals: x + y, others: x - y + H })[kind] - place, first = new Uint8Array(W * H), second = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const at = on(x, y);
        first[y * W + x] = at === 0 ? 1 : at === 1 ? 2 : 0;
        if (x > W - 8 && y > H - 8) second[y * W + x] = 3;
    }
    const gray = n => [n, n, n], whole = { x: 0, y: 0, w: W, h: H, gone: 1, delay: 10 };
    return gifOf(W, H, [gray(GRAY), gray(GRAY + levels), gray(GRAY - levels), gray(40)], [{ ...whole, indices: first }, { ...whole, indices: second }]);
}

const screens = async file => pngScreens((await convert(file, { format: "png" })).data);

/** The strongest line that stays for any place and contrast, in levels */
async function strongest(quality, format, kind) {
    let most = { strength: 0 };
    for (let place = 20; place < 24; place++) for (let levels = 2; levels <= 20; levels += 1) {
        const gif = file(kind, kind === "others" ? place + H - 10 : place + (kind === "diagonals" ? 20 : 0), levels), source = format === "gif" ? gif : (await convert(gif, { format })).data;
        const wanted = (await screens(gif)).at(-1), shown = (await screens((await convert(source, { format: "webp", quality })).data)).at(-1), found = linesOf(shown, wanted, W);
        if (found.strength > most.strength) most = { ...found, kind, place, levels };
    }
    return most;
}

// How strong a line may be. Some of each row and column comes from coding the first screen: what is beside a line stays as it is there.
for (const [kind, most] of Object.entries({ rows: 5.6, columns: 5.2, diagonals: 1, others: 1 })) test(`${kind} of a screen that is gone can't be seen on flat places`, async () => {
    for (const format of ["gif", "png"]) {
        const found = await strongest(80, format, kind);
        assert.ok(found.strength <= most, `${format}: ${JSON.stringify(found)}`);
    }
});

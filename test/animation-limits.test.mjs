// Animations with exactly as many pixels as allowed convert, and those with one more don't. docs/api.md has the rule:
// each frame counts with what it changes, and with a sixteenth of the picture.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata } from "kotsubu";
import { countFrames, flatMovie } from "./inputs.mjs";

const whole = side => ({ x: 0, y: 0, w: side, h: side });
const refused = { code: "LIMIT_EXCEEDED" };

// Frames of a square picture which count n pixels together. The last one has `more` pixels too many.
function exactly(side, n, more) {
    const share = side * side / 16;
    // Many rows that are as high as this, and in the end what is left. One pixel more than that needs a rectangle
    // with other sides, which isn't always there.
    for (let high = 20; high < 60; high++) {
        const count = Math.floor((n - side * side) / (share + high * side)) - 1;
        const rows = (n - side * side - count * (share + high * side)) / side - side / 16;
        if (rows < 1 || rows > side || !Number.isInteger(rows)) continue;
        const area = rows * side + 1;
        for (let h = 1; h <= side; h++) if (area % h === 0 && area / h <= side) return [
            whole(side), ...Array.from({ length: count }, (_, i) => ({ x: 0, y: 2 * (i % 50), w: side, h: high })),
            { x: 0, y: 0, ...more ? { w: area / h, h } : { w: side, h: rows } },
        ];
    }
    assert.fail("no such rectangle");
}

for (const [kind, make] of Object.entries(flatMovie)) {
    test(`${kind}: small changes count with their rectangles, up to 2^26 pixels`, async () => {
        const [last, next] = [0, 1].map(more => exactly(1024, 2 ** 26, more));
        // With whole frames, there could only be 64.
        assert(last.length > 500 && last.length === next.length);
        assert.equal((await metadata(make(1024, 1024, last))).frames, last.length);
        await assert.rejects(metadata(make(1024, 1024, next)), refused);
        const bounds = { width: 64 };
        assert.equal((await convert(make(1024, 1024, last), bounds)).frames, last.length);
        await assert.rejects(convert(make(1024, 1024, next), bounds), refused);
    });

    test(`${kind}: the same up to 2^24 pixels in the result`, async () => {
        const [last, next] = [0, 1].map(more => make(512, 512, exactly(512, 2 ** 24, more)));
        // On the way to AVIF, frames of other files are whole pictures.
        for (const format of ["webp", "png", ...kind === "gif" ? ["avif"] : []]) {
            assert((await convert(last, { format })).frames > 64);
            await assert.rejects(convert(next, { format }), refused);
        }
        // It's fine with a smaller result.
        await convert(next, { width: 500 });
    });

    test(`${kind}: reduced rectangles have all pixels that can change`, async () => {
        const [w, h, W, H] = [700, 540, 525, 405], frames = [];
        let seed = 1;
        const random = n => (seed = seed * 48271 % 2147483647) % n;
        do {
            const x = 2 * random(w / 2), y = 2 * random(h / 2);
            frames.push({ x, y, w: 1 + random(Math.min(200, w - x)), h: 1 + random(Math.min(150, h - y)), gone: +!random(3) });
        } while (countFrames(w, h, W, H, frames)[1] <= 2 ** 24);
        await convert(make(w, h, frames.slice(0, -1)), { width: W });
        await assert.rejects(convert(make(w, h, frames), { width: W }), refused);
    });

    test(`${kind}: a frame that goes away counts together with the next one`, async () => {
        for (const gone of kind === "webp" ? [1] : [1, 2]) {
            // Opposite corners: both together are the whole picture.
            const corners = (n, gone) => [whole(1024), ...Array.from({ length: n - 1 }, (_, i) => ({ x: 1022 * (i % 2), y: 1022 * (i % 2), w: 2, h: 2, gone }))];
            // The first of them replaces one that stays.
            const small = 4 + 65536, most = 2 + Math.floor((2 ** 26 - 2 ** 20 - small) / 2 ** 20);
            assert.equal((await metadata(make(1024, 1024, corners(most, gone)))).frames, most);
            await assert.rejects(metadata(make(1024, 1024, corners(most + 1, gone))), refused);
            // They count much less if they stay.
            assert.equal((await metadata(make(1024, 1024, corners(900, 0)))).frames, 900);
        }
    });

    test(`${kind}: whole frames count like before`, async () => {
        for (const gone of kind === "webp" ? [0, 1] : [0, 1, 2]) {
            const frames = n => Array(n).fill({ ...whole(1024), gone });
            assert.equal((await metadata(make(1024, 1024, frames(64)))).frames, 64);
            await assert.rejects(metadata(make(1024, 1024, frames(65))), refused);
        }
        const tiny = n => Array(n).fill({ x: 0, y: 0, w: 1, h: 1 });
        assert.equal((await metadata(make(16, 16, tiny(1000)))).frames, 1000);
        await assert.rejects(metadata(make(16, 16, tiny(1001))), refused);
    });
}

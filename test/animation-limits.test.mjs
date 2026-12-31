// Animations with exactly as many pixels as allowed convert, and those with one more don't. docs/api.md has the rule:
// each frame counts with what it changes, and with a sixteenth of the picture. All frames together can have 2^29 pixels
// before and 2^27 after they are resized.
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
    for (let high = 20; high < side; high++) {
        const count = Math.floor((n - side * side) / (share + high * side)) - 1;
        const rows = (n - side * side - count * (share + high * side)) / side - side / 16;
        if (rows < 1 || rows > side || !Number.isInteger(rows) || count > 1998) continue;
        const area = rows * side + 1;
        for (let h = 1; h <= side; h++) if (area % h === 0 && area / h <= side) return [
            whole(side), ...Array.from({ length: count }, (_, i) => ({ x: 0, y: 2 * (i % 50), w: side, h: high })),
            { x: 0, y: 0, ...more ? { w: area / h, h } : { w: side, h: rows } },
        ];
    }
    assert.fail("no such rectangle");
}

for (const [kind, make] of Object.entries(flatMovie)) {
    test(`${kind}: small changes count with their rectangles, up to 2^29 pixels`, async () => {
        const [last, next] = [0, 1].map(more => exactly(1024, 2 ** 29, more));
        // With whole frames, there could only be 512.
        assert(last.length > 1500 && last.length === next.length);
        assert.equal((await metadata(make(1024, 1024, last))).frames, last.length);
        await assert.rejects(metadata(make(1024, 1024, next)), refused);
        const bounds = { width: 64 };
        assert.equal((await convert(make(1024, 1024, last), bounds)).frames, last.length);
        await assert.rejects(convert(make(1024, 1024, next), bounds), refused);
    });

    test(`${kind}: the same up to 2^27 pixels in the result`, async () => {
        const [last, next] = [0, 1].map(more => make(1024, 1024, exactly(1024, 2 ** 27, more)));
        for (const format of ["webp", "png", "avif"]) {
            for (const quality of [undefined, 90]) assert((await convert(last, { format, quality })).frames > 128);
            await assert.rejects(convert(next, { format }), refused);
        }
        // It's fine with a smaller result.
        await convert(next, { width: 1000 });
    });

    test(`${kind}: reduced rectangles have all pixels that can change`, async () => {
        const [w, h, W, H] = [1120, 864, 840, 648], frames = [];
        let seed = 1;
        const random = n => (seed = seed * 48271 % 2147483647) % n;
        do {
            const x = 2 * random(w / 2), y = 2 * random(h / 2);
            frames.push({ x, y, w: 1 + random(w - x), h: 1 + random(h - y), gone: +!random(3) });
        } while (countFrames(w, h, W, H, frames)[1] <= 2 ** 27);
        assert(frames.length > 500 && frames.length <= 2000, String(frames.length));
        await convert(make(w, h, frames.slice(0, -1)), { width: W });
        await assert.rejects(convert(make(w, h, frames), { width: W }), refused);
    });

    test(`${kind}: a frame that goes away counts together with the next one`, async () => {
        for (const gone of kind === "webp" ? [1] : [1, 2]) {
            // Opposite corners: both together are the whole picture.
            const corners = (n, gone) => [whole(1024), ...Array.from({ length: n - 1 }, (_, i) => ({ x: 1022 * (i % 2), y: 1022 * (i % 2), w: 2, h: 2, gone }))];
            // The first of them replaces one that stays.
            const small = 4 + 65536, most = 2 + Math.floor((2 ** 29 - 2 ** 20 - small) / 2 ** 20);
            assert.equal((await metadata(make(1024, 1024, corners(most, gone)))).frames, most);
            await assert.rejects(metadata(make(1024, 1024, corners(most + 1, gone))), refused);
            // They count much less if they stay.
            assert.equal((await metadata(make(1024, 1024, corners(1900, 0)))).frames, 1900);
        }
    });

    test(`${kind}: whole frames count like before`, async () => {
        for (const gone of kind === "webp" ? [0, 1] : [0, 1, 2]) {
            const frames = n => Array(n).fill({ ...whole(1024), gone });
            assert.equal((await metadata(make(1024, 1024, frames(512)))).frames, 512);
            await assert.rejects(metadata(make(1024, 1024, frames(513))), refused);
        }
        const tiny = n => Array(n).fill({ x: 0, y: 0, w: 1, h: 1 });
        assert.equal((await metadata(make(16, 16, tiny(2000)))).frames, 2000);
        await assert.rejects(metadata(make(16, 16, tiny(2001))), refused);
    });

    test(`${kind}: random animations just below and just above each limit`, async () => {
        let seed = Number(process.env.SEED ?? 1);
        const random = n => (seed = seed * 48271 % 2147483647) % n, [mostFrames, before, after] = [2000, 2 ** 29, 2 ** 27];
        const reached = { fine: 0, frames: 0, before: 0, after: 0 };
        for (let round = 0; round < 24; round++) {
            // Which limit comes first depends on the sides, on how much changes, and on how much smaller the result is.
            const few = round % 4 === 3, [w, h] = few ? [20 + random(200), 20 + random(200)] : [900 + random(500), 900 + random(500)];
            const width = Math.ceil(w / [1, 1.3, 3, 1][round % 4]), height = Math.max(1, Math.floor(h * width / w)), part = round % 4 > 1 ? 1 : 1 + random(3), frames = [{ x: 0, y: 0, w, h }];
            let sums = [w * h, width * height];
            const next = () => {
                const [x, y] = [2 * random(w >> 2), 2 * random(h >> 2)];
                return { x, y, w: 1 + random(Math.ceil((w - x) / part)), h: 1 + random(Math.ceil((h - y) / part)), gone: +!random(5), other: random(2) };
            };
            // countFrames() counts the first one of two as a whole picture.
            const added = f => countFrames(w, h, width, height, [frames.at(-1), f]).map((n, i) => sums[i] + n - [w * h, width * height][i]);
            let over;
            for (;;) {
                const f = next(), then = added(f);
                over = frames.length === mostFrames ? "frames" : then[0] > before ? "before" : then[1] > after ? "after" : undefined;
                if (over) {
                    const bounds = { width }, options = { ...bounds, format: ["webp", "avif", "png"][random(3)] };
                    // One of these frames is too much. It's the last one, and all of the others are fine.
                    if (random(2)) {
                        const result = await convert(make(w, h, frames), options);
                        assert.deepEqual([result.frames, result.width], [frames.length, width], `${w} × ${h} to ${width}, ${frames.length} frames`);
                        reached.fine++;
                    } else await assert.rejects(convert(make(w, h, [...frames, f]), options), refused, `${over}: ${w} × ${h} to ${width}, ${frames.length + 1} frames`);
                    reached[over]++;
                    break;
                }
                frames.push(f);
                sums = then;
            }
        }
        for (const [name, count] of Object.entries(reached)) assert(count > 2, `${name}: ${count}`);
    });
}

test("each frame of an AVIF file counts as a whole picture, up to 2^26 pixels", async () => {
    const small = n => [whole(1024), ...Array.from({ length: n - 1 }, (_, i) => ({ x: 2 * i, y: 2 * i, w: 9, h: 9, other: 1 }))];
    const [last, next] = await Promise.all([64, 65].map(async n => (await convert(flatMovie.gif(1024, 1024, small(n)), { format: "avif" })).data));
    assert.equal((await metadata(last)).frames, 64);
    for (const format of ["webp", "avif"]) {
        assert.equal((await convert(last, { format, width: 100 })).frames, 64);
        await assert.rejects(convert(next, { format, width: 100 }), refused);
    }
    await assert.rejects(metadata(next), refused);
});

test("metadata() only reads the headers of an animation", async () => {
    // The pixels of the last frame aren't there.
    for (const [kind, make] of Object.entries(flatMovie)) {
        const file = make(300, 200, [{ x: 0, y: 0, w: 300, h: 200 }, { x: 10, y: 20, w: 200, h: 100 }]), at = { gif: file.length - 4, png: file.length - 30, webp: file.length - 6 }[kind];
        file.fill(255, at, at + 2);
        const { frames, originalWidth, originalHeight, width, height } = await metadata(file, { width: 30 });
        assert.deepEqual([frames, originalWidth, originalHeight, width, height], [2, 300, 200, 30, 20], kind);
    }
});

test("effort small is the usual one for AVIF animations with more than half of the pixels that they may have", async () => {
    // Something that moves, so that both efforts make other files
    const frames = n => [whole(512), ...Array.from({ length: n - 1 }, (_, i) => ({ x: 2 * (i * 3 % 100), y: 2 * (i * 7 % 90), w: 200, h: 150, other: i % 2 }))];
    const [most] = [2 ** 26], count = n => countFrames(512, 512, 512, 512, frames(n))[1];
    let n = 2;
    while (count(n + 1) <= most) n++;
    const sizes = [];
    for (const length of [n, n + 1]) {
        const file = flatMovie.gif(512, 512, frames(length)), results = [];
        for (const effort of ["small", "balanced"]) results.push(Buffer.from((await convert(file, { format: "avif", effort })).data));
        sizes.push(results[0].equals(results[1]));
    }
    assert.deepEqual(sizes, [false, true], `${n} frames`);
});

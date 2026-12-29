// A result has no color profile if it says the same as sRGB, and otherwise that of its source.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";
import { chunk, flat, png } from "./inputs.mjs";
import { others, profileIn, profileWith, same, withProfile } from "./properties/profiles.mjs";

const formats = ["webp", "png", "jpeg", "baseline-jpeg"];

/** The largest change of a channel by littlecms, from samples with this profile to sRGB, over many colors. Its sRGB has other rounding than the one of
 *  IEC 61966-2.1, and it rounds the result. So this can be two steps where the definition allows one. */
async function change(profile) {
    // Dark colors differ first, and the gray ones and the edges of the cube are there, too.
    const levels = [0, 1, 2, 3, 4, 5, 7, 9, 12, 16, 24, 40, 64, 100, 150, 200, 230, 250, 254, 255], n = levels.length;
    const raw = Buffer.from(levels.flatMap(r => levels.flatMap(g => levels.flatMap(b => [r, g, b]))));
    const file = await sharp(raw, { raw: { width: n * n, height: n, channels: 3 } }).png().toBuffer();
    const shown = await sharp(withProfile(file, profile)).toColorspace("srgb").raw().toBuffer();
    assert.equal(shown.length, raw.length);
    return shown.reduce((most, v, i) => Math.max(most, Math.abs(v - raw[i])), 0);
}

test("another program shows the same colors without a profile that is left out", async () => {
    for (const [name, how] of Object.entries(same)) assert(await change(profileWith(how)) <= 2, name);
    for (const name of ["Display P3", "Adobe RGB", "sRGB with a gamma of 2.2"]) assert(await change(profileWith(others[name])) > 5, name);
    // Random ones around the limit
    let seed = 7, left = 0, stay = 0;
    const some = n => (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) / 2 ** 32 * n;
    const file = flat.png(9, 7);
    for (let i = 0; i < 150; i++) {
        const far = 2 ** some(9), profile = profileWith({ ...Object.values(same)[i % 4], change: Array.from({ length: 9 }, () => Math.round(some(2 * far) - far)) });
        const found = profileIn(Buffer.from((await convert(withProfile(file, profile), { format: "png" })).data)), most = await change(profile);
        if (found) stay++, assert(found.equals(profile));
        else left++, assert(most <= 2, `profile ${i} is left out, but changes colors by ${most}`);
        if (most > 2) assert(found);
    }
    assert(left > 30 && stay > 30, `${left} are left out, and ${stay} stay`);
});

test("a profile from another program", async () => {
    const icc = async name => (await sharp(await sharp({ create: { width: 2, height: 2, channels: 3, background: "#888" } }).withIccProfile(name).png().toBuffer()).metadata()).icc;
    const [srgb, p3] = await Promise.all(["srgb", "p3"].map(icc));
    for (const format of formats) {
        assert.equal(profileIn(Buffer.from((await convert(withProfile(flat.jpeg(20, 10), srgb), { format })).data)), undefined);
        assert(profileIn(Buffer.from((await convert(withProfile(flat.jpeg(20, 10), p3), { format })).data)).equals(p3));
    }
});

test("a gamma value next to a profile doesn't count, also if the profile is left out", async () => {
    const file = png(), gamma = Buffer.concat([file.subarray(0, 33), chunk("gAMA", Buffer.from([0, 0, 200, 0])), file.subarray(33)]);
    const [plain, darker, both] = await Promise.all([file, gamma, withProfile(gamma, profileWith())].map(async file => Buffer.from((await convert(file, { quality: 100 })).data)));
    assert(both.equals(plain) && !darker.equals(plain));
});

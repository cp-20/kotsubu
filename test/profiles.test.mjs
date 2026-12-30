// A result has no color profile if it says the same as sRGB, and otherwise that of its source, or a shorter one that says the same.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";
import { colors as numbers, depth, fromStream, heif, profile as kept, rotated, size } from "../native/test/readers/writers/heif.mjs";
import { animated, apngOf, chunk, flat, hevc, png } from "./inputs.mjs";
import { others, profileIn, profileWith, same, withProfile } from "./properties/profiles.mjs";

const formats = ["webp", "png", "jpeg", "baseline-jpeg"];

/** The largest change of a channel by littlecms, from samples with this profile to sRGB, over many colors. Its sRGB has other rounding than the one of
 *  IEC 61966-2.1, and it rounds the result. So this can be two steps where the definition allows one. */
async function change(profile, from) {
    // Dark colors differ first, and the gray ones and the edges of the cube are there, too.
    const levels = [0, 1, 2, 3, 4, 5, 7, 9, 12, 16, 24, 40, 64, 100, 150, 200, 230, 250, 254, 255], n = levels.length;
    const raw = Buffer.from(levels.flatMap(r => levels.flatMap(g => levels.flatMap(b => [r, g, b]))));
    const file = await sharp(raw, { raw: { width: n * n, height: n, channels: 3 } }).png().toBuffer();
    const [shown, other = raw] = await Promise.all([profile, from].filter(Boolean).map(profile => sharp(withProfile(file, profile)).toColorspace("srgb").raw().toBuffer()));
    assert.equal(shown.length, raw.length);
    return shown.reduce((most, v, i) => Math.max(most, Math.abs(v - other[i])), 0);
}

/** The numbers and the profile that an AVIF file has for its colors */
function meaningOf(file) {
    const found = {};
    for (let at = file.indexOf("colr"); at >= 0; at = file.indexOf("colr", at + 4)) {
        const data = file.subarray(at + 8, at - 4 + file.readUInt32BE(at - 4)), kind = file.toString("latin1", at + 4, at + 8);
        if (kind === "nclx") found.numbers = [data.readUInt16BE(0), data.readUInt16BE(2)];
        if (kind === "prof") found.profile = data;
    }
    return found;
}
const shownAs = file => sharp(file, { pages: 1 }).toColorspace("srgb").removeAlpha().raw().toBuffer();
const result = async (...args) => Buffer.from((await convert(...args)).data);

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
        if (found) stay++, assert(found.length < 400 && await change(found, profile) <= 1);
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
        const found = profileIn(await result(withProfile(flat.jpeg(20, 10), p3), { format }));
        assert(found.length < 400 && found.length < p3.length && await change(found, p3) <= 1);
    }
});

test("a profile stays, or a shorter one says the same", async () => {
    const shorter = [], frame = color => ({ x: 0, y: 0, w: 4, h: 2, rows: Buffer.from(Array(2).fill([0, ...Array(4).fill(color).flat()]).flat()), delay: 1, unit: 20, gone: 0, blend: 0 });
    const film = apngOf(4, 2, { type: 2, frames: [frame([200, 30, 40]), frame([20, 130, 40])] });
    for (const [name, how] of Object.entries(others)) {
        const profile = profileWith(how), files = await Promise.all(formats.map(format => result(withProfile(png(), profile), { format }))), found = profileIn(files[0]);
        for (const file of files) assert(profileIn(file).equals(found), name);
        // Numbers cost nothing in an AVIF file, and a profile stays there, too.
        const meaning = meaningOf(await result(withProfile(png(), profile), { format: "avif" }));
        if (!found.equals(profile)) shorter.push(name), assert(found.length < 400 && found.length < profile.length && await change(found, profile) <= 1, name);
        if (name === "Display P3" || name === "Rec. 2020") assert(!meaning.profile && meaning.numbers.join() === (name === "Display P3" ? "12,13" : "9,13"));
        else assert(meaning.profile.equals(found) && meaning.numbers.join() === "2,2", name);
        // Without losses, FFmpeg only knows red, green and blue by the numbers of sRGB, so the profile has to be there.
        const exact = meaningOf(await result(withProfile(png(), profile), { format: "avif", quality: 100 }));
        assert(exact.profile.equals(found) && exact.numbers.join() === "1,13", name);
        // The same for an animation
        const moving = withProfile(film, profile);
        for (const [quality, still] of [[80, meaning], [100, exact]]) assert.deepEqual(meaningOf(await result(moving, { format: "avif", quality })), still, name);
    }
    // The other profiles here are already short, or have a tag that nobody knows.
    assert.deepEqual(shorter, ["Rec. 2020", "sRGB with a red that is 2 % brighter", "a screen of a Mac"]);
});

test("AVIF and HEIC files keep the meaning of their colors", async () => {
    const adobe = profileWith(others["Adobe RGB"]), p3 = profileWith(others["Display P3"]);
    const { data, decoder } = fromStream(hevc, 1, 8), heic = more => heif([{ type: "hvc1", data, properties: [size(64, 40), depth(3, 8), ...more, decoder, rotated(1)] }], "heic");
    const avif = Buffer.from(await result(png(), { format: "avif", quality: 100 })), at = avif.indexOf("nclx") + 5;
    const wide = Buffer.from(avif);
    wide[at] = 12;
    const sources = {
        "AVIF with numbers": [wide, 12], "HEIC with numbers": [heic([numbers(12, 13, 6, false)]), 12],
        "HEIC with a profile": [heic([numbers(12, 13, 6, false), kept(adobe)]), adobe], "HEIC with P3": [heic([kept(p3)]), 12],
        "HEIC with BT.2020": [heic([numbers(9, 1, 9, false)]), 9], "HEIC with sRGB": [heic([numbers(1, 13, 6, false), kept(profileWith())]), undefined],
        "AVIF with a profile": [await sharp(withProfile(png(), adobe)).keepIccProfile().avif({ lossless: true }).toBuffer(), adobe],
        "HEIC with a high dynamic range": [heic([numbers(9, 16, 9, false)]), undefined],
    };
    for (const [name, [file, wanted]] of Object.entries(sources)) {
        for (const format of formats) {
            const found = profileIn(await result(file, { format }));
            if (wanted === undefined) assert.equal(found, undefined, name);
            else if (wanted === 12) assert(await change(found, p3) <= 2, name);
            else if (wanted === 9) assert(await change(found, profileWith(others["Rec. 2020"])) <= 3, name);
            else assert(found.equals(wanted), name);
        }
        const again = meaningOf(await result(file, { format: "avif" }));
        assert.equal(again.numbers.join(), wanted === undefined ? "1,13" : wanted > 0 ? `${wanted},13` : "2,2", name);
        assert(wanted?.length ? again.profile.equals(wanted) : !again.profile, name);
    }
});

test("an animation keeps the meaning of its colors as AVIF, and back", async () => {
    const plain = animated(20, 10, [flat.webp(20, 10, 90), flat.webp(20, 10, 20)]);
    for (const [name, wanted] of [["Display P3", "12,13"], ["Adobe RGB", "2,2"]]) {
        const source = withProfile(plain, profileWith(others[name])), avif = await result(source, { format: "avif" });
        assert.equal(meaningOf(avif).numbers.join(), wanted);
        const [first, last] = await Promise.all([source, await result(avif, { format: "webp", quality: 100 })].map(shownAs));
        assert(first.every((v, i) => Math.abs(v - last[i]) <= 6), name);
        assert.equal(meaningOf(await result(avif, { format: "avif" })).numbers.join(), wanted);
        for (const file of [source, avif]) {
            const exact = meaningOf(await result(file, { format: "avif", quality: 100 }));
            assert(exact.profile && exact.numbers.join() === "1,13", name);
        }
    }
});

test("a gamma value next to a profile doesn't count, also if the profile is left out", async () => {
    const file = png(), gamma = Buffer.concat([file.subarray(0, 33), chunk("gAMA", Buffer.from([0, 0, 200, 0])), file.subarray(33)]);
    const [plain, darker, both] = await Promise.all([file, gamma, withProfile(gamma, profileWith())].map(async file => Buffer.from((await convert(file, { quality: 100 })).data)));
    assert(both.equals(plain) && !darker.equals(plain));
});

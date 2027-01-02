// Photos of phones become a picture while they come. Nobody can tell that from the results, whatever the pieces are like.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata, optimize } from "kotsubu";
import { createKotsubu } from "kotsubu/custom";
import readPng from "kotsubu/read/png";
import writeWebp from "kotsubu/write/webp";
import { hevc, phone, png } from "./inputs.mjs";
import { colors, depth, fromStream, grid, heif, rotated, size } from "../native/test/readers/writers/heif.mjs";

let state = 5;
const random = n => (state = state * 48271 % 2147483647) % n;
/** 2.2 megapixels from cells with data of their own, and with bytes that mean nothing, so that the file is as large as that of a phone. `behind`: so many bytes follow on them. */
function photo({ backwards, behind = 0, more = [] } = {}) {
    const { data, decoder } = fromStream(hevc, 1, 8), filler = Buffer.alloc(1700, 0xff), shared = [depth(3, 8), colors(1, 13, 6, false)], [across, down] = [24, 36], [w, h] = [64 * across - 10, 40 * down - 6];
    filler.writeUInt32BE(filler.length - 4);
    filler.writeUInt16BE(38 << 9 | 1, 4);
    filler[filler.length - 1] = 0x80;
    const cells = Array.from({ length: across * down }, (_, i) => i + 2);
    return Buffer.concat([heif([{ type: "grid", data: grid(down, across, w, h), properties: [size(w, h), ...shared, ...more], uses: { dimg: backwards ? cells.reverse() : cells } },
        ...cells.map(() => ({ type: "hvc1", data: Buffer.concat([filler, data]), properties: [size(64, 40), ...shared, decoder], hidden: true }))], "heic"), Buffer.alloc(behind)]);
}
/** `holds`: nothing comes after so many bytes. `breaks`: an error does. */
function pieces(file, most, { holds = Infinity, breaks = Infinity } = {}) {
    let at = 0;
    return new ReadableStream({
        pull(c) {
            if (at >= breaks) return c.error(new Error("transport"));
            if (at >= holds) return new Promise(() => {});
            if (at >= file.length) return c.close();
            c.enqueue(new Uint8Array(file.subarray(at, at += 1 + random(most))));
        },
    }, { highWaterMark: 0 });
}
const outcome = async promise => { try { return await promise; } catch (error) { return [error.name, error.code, error.message]; } };

test("the same files as from all bytes at once, in any pieces", async () => {
    const usual = photo(), turned = photo({ more: [rotated(1)] }), backwards = photo({ backwards: true });
    assert(usual.length > 1 << 20);
    for (const [file, options] of [[usual, { width: 200 }], [usual, {}], [turned, { width: 300, height: 100, fit: "cover", position: { y: 0.9 } }], [turned, { height: 700, format: "png" }], [backwards, { width: 90, format: "avif" }], [usual, { width: 400, accept: "image/avif,image/webp" }]])
        for (const most of [3000, 1 << 17, 1 << 21]) assert.deepEqual(await convert(pieces(file, most), options), await convert(file, options), `${JSON.stringify(options)} ${most}`);
    for (const other of [metadata, optimize]) assert.deepEqual(await other(pieces(usual, 1 << 17)), await other(usual));
});

test("the picture is ready as soon as its last cell is there", { timeout: 20_000 }, async () => {
    const behind = 300_000, file = photo({ behind }), options = { width: 100 };
    // The rest never comes.
    const body = pieces(file, 1 << 16, { holds: file.length - behind + 70_000 });
    assert.deepEqual(await convert(body, options), await convert(file, options));
    assert(!body.locked);
});

test("the same errors for files that are cut or damaged", async () => {
    const file = photo(), options = { width: 100 };
    for (let i = 0; i < 24; i++) {
        const bad = i % 2 ? file.subarray(0, 1 + random(file.length)) : Buffer.from(file), places = i % 2 ? 0 : 3;
        for (let k = 0; k < places; k++) bad[random(3) ? random(file.length) : random(60_000)] ^= 1 << random(8);
        // Something else can wait for the same modules meanwhile.
        const [got, small] = await Promise.all([outcome(convert(pieces(bad, 1 << 17), options)), convert(phone(), options)]);
        assert.deepEqual(got, await outcome(convert(bad, options)), `${i}`);
        assert.deepEqual(small, await convert(phone(), options));
    }
    await assert.rejects(convert(pieces(file, 1 << 16, { breaks: 1_200_000 }), options), { message: "transport" });
    assert.deepEqual(await convert(pieces(file, 1 << 16), options), await convert(file, options));
});

test("several at once, and entries that can't read them", async () => {
    const file = photo(), right = await convert(file, { width: 150 }), body = pieces(file, 1 << 16);
    const waits = convert(pieces(file, 1 << 16, { holds: 700_000 }), { width: 150 });
    for (const got of await Promise.all(Array.from({ length: 4 }, () => convert(pieces(file, 1 << 17), { width: 150 })))) assert.deepEqual(got, right);
    await assert.rejects(createKotsubu([readPng, writeWebp]).convert(body), { code: "UNSUPPORTED_FORMAT" });
    assert(!body.locked);
    assert.equal((await convert(png(50, 40))).width, 50);
    assert.equal(await Promise.race([waits, new Promise(done => setTimeout(done, 20, "still waits"))]), "still waits");
});

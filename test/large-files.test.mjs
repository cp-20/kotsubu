// Files above 8 MiB. There isn't always enough memory for them, but all of these are fine.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata, MAX_INPUT_BYTES } from "kotsubu";
import { kinds, MiB, png, setSide, sides, small } from "./large-files.mjs";

const other = png(90, 70, true), before = (await convert(other, { width: 50 })).data, known = new Set(["LIMIT_EXCEEDED", "DECODE_FAILED"]);
const options = { width: 300, format: "webp" };
const asBefore = async what => assert.deepEqual((await convert(other, { width: 50 })).data, before, what);

for (const [kind, [plain, make]] of Object.entries(kinds)) test(`${kind} files of up to 32 MiB`, async () => {
    for (const size of [12 * MiB, MAX_INPUT_BYTES - 70000]) {
        const file = make(size);
        assert(file.length > 8 * MiB && file.length <= MAX_INPUT_BYTES && Math.abs(file.length - size) < 70000, `${file.length}`);
        const { data, width } = await convert(file, options);
        assert.equal(width, 300);
        if (plain) assert.deepEqual(data, (await convert(plain, options)).data);
        assert.equal((await metadata(file)).byteLength, file.length);
    }
    const file = make(9 * MiB);
    for (const part of [.01, .3, .6, .99]) {
        const error = await convert(file.subarray(0, file.length * part), options).catch(error => error);
        // The picture comes first in some of them.
        assert(error.width === 300 || known.has(error.code), `${part}: ${error}`);
    }
    for (const value of [65535, 16384, 8193]) {
        const lie = Buffer.from(file);
        for (const place of sides[kind](file)) setSide(lie, place, value);
        await assert.rejects(convert(lie, options), error => known.has(error.code), `${value}`);
    }
    await asBefore(kind);
});

for (const [kind, make] of Object.entries(small)) test(`${kind} files stay at 8 MiB`, async () => {
    assert.equal((await convert(make(7.9 * MiB), { width: 10 })).width, 10);
    for (const size of [8 * MiB + 1, 20 * MiB]) {
        await assert.rejects(convert(make(size), { width: 10 }), { code: "LIMIT_EXCEEDED" });
        await assert.rejects(metadata(make(size)), { code: "LIMIT_EXCEEDED" });
    }
    await asBefore(kind);
});

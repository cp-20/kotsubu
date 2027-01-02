// Browsers that don't know relaxed SIMD get our modules with other instructions in their place, and make the same files.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";
import * as usual from "../dist/node.mjs";
import { creating, loading } from "../dist/engine/codec.mjs";
import { knows, withoutRelaxed } from "../dist/engine/relaxed.mjs";
import all from "../dist/parts/node/all.mjs";
import { heic, movie, phone, png, svg } from "./inputs.mjs";

const bytesOf = name => readFileSync(new URL(`../dist/wasm/${name}`, import.meta.url));
// Each of these has two bytes for its number, which begin at 0x100.
const relaxed = bytes => { let n = 0; for (let i = 0; i + 2 < bytes.length; i++) if (bytes[i] === 0xfd && bytes[i + 1] > 0x7f && bytes[i + 2] === 2) n++; return n; };

test("every module compiles without them, and its own bytes stay as they are", async () => {
    assert(knows());
    for (const name of readdirSync(new URL("../dist/wasm/", import.meta.url)).filter(name => name.endsWith(".wasm"))) {
        const bytes = bytesOf(name), before = Buffer.from(bytes), other = new Uint8Array(await withoutRelaxed(bytes));
        assert(before.equals(bytes), name);
        // Other bytes can look like one of them, for example in a table.
        assert(relaxed(bytes) > 5 && relaxed(other) < relaxed(bytes) / 5, `${name}: ${relaxed(bytes)} and ${relaxed(other)}`);
        const [a, b] = [await WebAssembly.compile(bytes), await WebAssembly.compile(other)];
        assert.deepEqual([WebAssembly.Module.imports(b), WebAssembly.Module.exports(b)], [WebAssembly.Module.imports(a), WebAssembly.Module.exports(a)]);
    }
});

test("the same files from all of them", async () => {
    const other = creating(loading(async name => WebAssembly.compile(await withoutRelaxed(bytesOf(`${name}.wasm`)))))(all), flower = name => readFileSync(new URL(`../docs/flower.${name}`, import.meta.url));
    for (const input of [flower("jpg"), flower("avif"), png(300, 200, true), movie(), svg, heic, phone()])
        for (const options of [{ width: 200 }, { width: 200, format: "avif" }, { format: "png" }, { width: 150, format: "jpeg" }, { width: 64, lossless: true }, { width: 90, format: "avif", effort: "small" }, { width: 333, colors: "fine", quality: 95 }]) {
            const [a, b] = await Promise.all([usual, other].map(api => api.convert(input, options).catch(error => error.code)));
            assert.deepEqual(b, a, JSON.stringify(options));
        }
});

test("an old version of Bun gets to know what it needs", async () => {
    const { compile } = WebAssembly;
    WebAssembly.compile = async () => { throw new WebAssembly.CompileError("unknown instruction"); };
    Object.defineProperty(process.versions, "bun", { value: "1.3.14", configurable: true });
    try {
        const { create } = await import("../dist/engine/node.mjs?again");
        await assert.rejects(create(all).convert(png(50, 40)), { code: "CODEC_ERROR", message: "Kotsubu needs Bun 1.5 or newer." });
    } finally {
        WebAssembly.compile = compile;
        delete process.versions.bun;
    }
});

// kotsubu/custom: an API with only some formats
import assert from "node:assert/strict";
import { cpSync, existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import sharp from "sharp";
import * as full from "kotsubu";
import { createKotsubu, KotsubuError } from "kotsubu/custom";
import { bundle, worker } from "../scripts/workerd.mjs";
import { names, read as readModule } from "./engine.mjs";
import { heic, movie, png, svg } from "./inputs.mjs";

const dist = fileURLToPath(new URL("../dist", import.meta.url)), readers = ["jpeg", "png", "gif", "webp", "tiff", "svg", "avif", "heic"], writers = ["webp", "jpeg", "png", "avif"];
const load = async (kind, names) => Object.fromEntries(await Promise.all(names.map(async name => [name, (await import(`kotsubu/${kind}/${name}`)).default])));
const read = await load("read", readers), write = await load("write", writers);
const image = png(160, 120, true), photo = sharp(image).flatten({ background: "#cab" });
const to = async format => Buffer.from((await full.convert(image, { format })).data);
const files = {
    jpeg: await to("jpeg"), png: image, gif: movie(), webp: await to("webp"), tiff: await photo.clone().tiff({ compression: "lzw" }).toBuffer(),
    svg: Buffer.from(svg), avif: await to("avif"), heic,
};
const code = wanted => error => error instanceof KotsubuError && error.code === wanted;

test("each part exists for Workers, for Node.js and as a type", () => {
    const names = [...readers.map(name => "read-" + name), ...writers.map(name => "write-" + name)];
    for (const name of names) for (const file of [`${name}.mjs`, `node/${name}.mjs`, `${name}.d.mts`]) assert(existsSync(join(dist, "parts", file)), file);
    const seen = readdirSync(join(dist, "parts")).filter(file => /^(read|write)-.*\.mjs$/.test(file));
    assert.deepEqual(seen.sort(), names.map(name => name + ".mjs").sort());
});

test("the documentation has the size of each part", () => {
    const text = readFileSync(new URL("../docs/api.md", import.meta.url), "utf8");
    for (const [kind, parts] of [["read", read], ["write", write]]) for (const [name, { file }] of Object.entries(parts)) {
        const said = Number(text.match(new RegExp(`^\\| \`kotsubu/${kind}/${name}\`[^|]*\\| (\\d+) KB`, "m"))?.[1]), size = gzipSync(readFileSync(join(dist, "wasm", file + ".wasm"))).length / 1000;
        assert(Math.abs(said / size - 1) < .04, `kotsubu/${kind}/${name} has ${size.toFixed(1)} KB, and not ${said}`);
    }
});

for (const reader of readers) for (const writer of writers) test(`only ${reader} to ${writer} gives the same file as the full entry`, async () => {
    const { convert, warmUp } = createKotsubu([read[reader], write[writer]]), options = { width: 70, format: writer };
    await warmUp();
    const run = api => api.convert(files[reader], options).then(({ data, frames }) => [frames, Buffer.from(data)], ({ code }) => code);
    const found = await run({ convert });
    // An animated PNG file also needs the writer for WebP. An animation cannot become a JPEG file, or an AVIF file without the full entry.
    if (reader === "gif" && writer !== "webp") return assert.equal(found, writer === "png" ? "UNSUPPORTED_FORMAT" : "UNSUPPORTED_CONVERSION");
    assert.equal(found[0], reader === "gif" ? 3 : 1);
    assert.deepEqual(found, await run(full));
});

for (const [name, reads] of Object.entries({ webp: ["jpeg", "png", "gif", "webp"], avif: ["jpeg", "png", "webp"] })) test(`kotsubu/${name} makes ${name} files of the common formats`, async () => {
    const entry = await import("kotsubu/" + name), options = { width: 70, quality: 75 };
    await entry.warmUp();
    for (const [format, file] of Object.entries(files)) {
        if (!reads.includes(format)) await assert.rejects(entry.convert(file), code("UNSUPPORTED_FORMAT"), format);
        else assert.deepEqual(await entry.convert(file, options), await full.convert(file, { ...options, format: name }), format);
    }
    assert.deepEqual(await entry.optimize(files.jpeg, options), await full.optimize(files.jpeg, { ...options, format: name }));
    assert.equal((await entry.metadata(files.png, { width: 70 })).width, 70);
});

test("without a format, the output is WebP, or the first of AVIF, JPEG and PNG that has a writer", async () => {
    for (const some of [["png", "webp", "avif"], ["png", "jpeg", "avif"], ["png", "jpeg"], ["png"]]) {
        const { convert, optimize } = createKotsubu([read.png, ...some.map(name => write[name])]), usual = some.includes("webp") ? "webp" : some.at(-1);
        assert.equal((await convert(files.png)).format, usual);
        assert.deepEqual(await optimize(files.png), await optimize(files.png, { format: usual }));
    }
    const { convert, metadata } = createKotsubu([read.png]);
    for (const call of [convert, metadata]) await assert.rejects(call(files.png), error => code("UNSUPPORTED_FORMAT")(error) && error.message.includes("kotsubu/write/webp"));
});

test("an animated PNG file comes with the writer for WebP", async () => {
    const { convert } = createKotsubu([read.gif, write.png, write.webp]);
    assert.deepEqual(await convert(files.gif, { format: "png" }), await full.convert(files.gif, { format: "png" }));
});

test("the error says which part is missing", async () => {
    const { convert, optimize, metadata } = createKotsubu([read.jpeg, write.webp]);
    await assert.rejects(convert(files.png), error => code("UNSUPPORTED_FORMAT")(error) && error.message.includes("kotsubu/read/png"));
    await assert.rejects(metadata(files.gif), error => error.message.includes("kotsubu/read/gif"));
    await assert.rejects(convert(files.jpeg, { format: "avif" }), error => code("UNSUPPORTED_FORMAT")(error) && error.message.includes("kotsubu/write/avif"));
    await assert.rejects(optimize(files.jpeg, { format: "baseline-jpeg" }), error => error.message.includes("kotsubu/write/jpeg,"));
    // BMP files need no part, and all of these leave the other conversions alone.
    assert.equal((await convert(files.jpeg)).format, "webp");
});

test("a file inside of another one needs its own reader", async () => {
    const inside = await photo.clone().tiff({ compression: "jpeg" }).toBuffer();
    const drawing = Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="40" height="30"><image width="40" height="30" href="data:image/png;base64,${image.toString("base64")}"/></svg>`);
    const some = createKotsubu([read.tiff, read.svg, write.webp]), more = createKotsubu([read.tiff, read.svg, read.jpeg, read.png, write.webp]);
    for (const file of [inside, drawing]) {
        await assert.rejects(some.convert(file), code("UNSUPPORTED_FORMAT"));
        assert.deepEqual(await some.convert(files.svg), await full.convert(files.svg), "after an error");
        assert.deepEqual(await more.convert(file), await full.convert(file));
    }
});

test("metadata works with any writer", async () => {
    for (const writer of writers) for (const reader of ["jpeg", "svg", "avif"]) {
        const { metadata } = createKotsubu([read[reader], write[writer]]);
        assert.deepEqual(await metadata(files[reader], { width: 50 }), await full.metadata(files[reader], { width: 50 }), `${reader} with ${writer}`);
    }
});

test("the functions of the parts have at most 8 arguments, as links.mjs says", () => {
    const parts = names.slice(1).map(name => new WebAssembly.Module(readModule(name))), memory = new WebAssembly.Memory({ initial: 100, maximum: 1024 });
    for (const part of parts) {
        const kinds = { memory: () => memory, global: () => new WebAssembly.Global({ value: "i32", mutable: true }, 1 << 20), function: () => () => 0 };
        const { exports } = new WebAssembly.Instance(part, { env: Object.fromEntries(WebAssembly.Module.imports(part).map(({ name, kind }) => [name, kinds[kind]()])) });
        const counts = Object.values(exports).filter(value => typeof value === "function").map(({ length }) => length);
        assert(counts.length > 0 && Math.max(...counts) <= 8);
    }
});

test("createKotsubu refuses everything that is no part", () => {
    for (const parts of [undefined, "jpeg", [undefined], ["jpeg"], [{}]]) assert.throws(() => createKotsubu(parts), code("INVALID_OPTIONS"));
});

test("a Worker only contains the modules that it imports", async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-custom-"));
    t.after(() => rmSync(folder, { recursive: true, force: true }));
    cpSync(dist, join(folder, "node_modules/kotsubu/dist"), { recursive: true });
    cpSync(join(dist, "../package.json"), join(folder, "node_modules/kotsubu/package.json"));
    writeFileSync(join(folder, "index.mjs"), `import { createKotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";
const { convert, warmUp } = createKotsubu([jpeg, png, webp]);
await warmUp();
export default { fetch: async request => new Response((await convert(request.body, { width: 70 })).data) };`);
    const build = bundle(folder);
    const names = build.parts.map(({ name }) => name.match(/(core|read-\w+|write-\w+)\.wasm$/)?.[1]).filter(Boolean);
    assert.deepEqual(names.sort(), ["core", "read-jpeg", "read-png", "write-webp"]);
    assert.equal(build.parts.length, 5);
    t.diagnostic(`${build.gzip} bytes after gzip`);
    const app = worker(build);
    t.after(() => app.dispose());
    for (const file of [files.jpeg, files.png]) {
        const response = await app.dispatchFetch("http://localhost/", { method: "POST", body: file });
        assert.deepEqual(Buffer.from(await response.arrayBuffer()), Buffer.from((await full.convert(file, { width: 70 })).data));
    }
});

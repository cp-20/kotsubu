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
import { Kotsubu, KotsubuError } from "kotsubu/custom";
import { node } from "kotsubu/node";
import { checkBorrowed } from "../native/borrowed.mjs";
import { bundle, worker } from "../scripts/workerd.mjs";
import { names, read as readModule } from "./engine.mjs";
import { movie, png, svg } from "./inputs.mjs";

const dist = fileURLToPath(new URL("../dist", import.meta.url)), readers = ["jpeg", "png", "gif", "webp", "tiff", "svg", "avif"], writers = ["webp", "jpeg", "png", "avif"];
const load = async (kind, names) => Object.fromEntries(await Promise.all(names.map(async name => [name, (await import(`kotsubu/${kind}/${name}`)).default])));
const read = await load("read", readers), write = await load("write", writers);
const image = png(160, 120, true), photo = sharp(image).flatten({ background: "#cab" });
const to = async format => Buffer.from((await full.convert(image, { format })).data);
const files = {
    jpeg: await to("jpeg"), png: image, gif: movie(), webp: await to("webp"), tiff: await photo.clone().tiff({ compression: "lzw" }).toBuffer(),
    svg: Buffer.from(svg), avif: await to("avif"),
};
const only = formats => new Kotsubu({ formats });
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
    const { convert, warmUp } = only([read[reader], write[writer]]), options = { width: 70, format: writer };
    await warmUp();
    const run = api => api.convert(files[reader], options).then(({ data, frames }) => [frames, Buffer.from(data)], ({ code }) => code);
    const found = await run({ convert });
    // An animated PNG file also needs the writer for WebP. An animation cannot become a JPEG file.
    if (reader === "gif" && (writer === "png" || writer === "jpeg")) return assert.equal(found, writer === "png" ? "UNSUPPORTED_FORMAT" : "UNSUPPORTED_CONVERSION");
    assert.equal(found[0], reader === "gif" ? 3 : 1);
    assert.deepEqual(found, await run(full));
});

test("no part needs another one, except for the documented ones", () => {
    checkBorrowed(Object.fromEntries(readdirSync(join(dist, "wasm")).filter(file => file.endsWith(".wasm")).map(file => [file.slice(0, -5), new WebAssembly.Module(readFileSync(join(dist, "wasm", file)))])));
});

// Files of other encoders have other parts of the formats than ours. Until 0.13.0, one without the writer for WebP refused all lossless WebP files and those with alpha, and nobody saw it
// with files of our own.
const wide = sharp(image).resize(120, 90, { kernel: "cubic" }), plain = () => wide.clone().flatten({ background: "#cab" }), moving = () => sharp(files.gif, { animated: true });
const others = {
    webp: {
        "lossy": plain().webp({ quality: 80 }), "lossless": plain().webp({ lossless: true }), "fewer colors": wide.clone().webp({ nearLossless: true, quality: 40 }), "lossy with alpha": wide.clone().webp({ quality: 80 }),
        "lossy with rough alpha": wide.clone().webp({ quality: 80, alphaQuality: 30 }), "lossless with alpha": wide.clone().webp({ lossless: true }), "lossy animation": moving().webp({ quality: 70 }), "lossless animation": moving().webp({ lossless: true }),
    },
    png: {
        "8 bits": wide.clone().png(), "16 bits": wide.clone().toColourspace("rgb16").png(), "interlaced": wide.clone().png({ progressive: true }), "interlaced with 16 bits": wide.clone().toColourspace("rgb16").png({ progressive: true }),
        "palette": wide.clone().png({ palette: true, colours: 60 }), "gray": plain().toColourspace("b-w").png(), "no filters": wide.clone().png({ adaptiveFiltering: false, compressionLevel: 0 }),
        "animation, from ours": Buffer.from((await full.convert(files.gif, { format: "png" })).data),
    },
    jpeg: {
        "baseline": plain().jpeg({ quality: 80 }), "progressive": plain().jpeg({ quality: 80, progressive: true }), "a color for each pixel": plain().jpeg({ quality: 95, chromaSubsampling: "4:4:4" }),
        "other tables": plain().jpeg({ quality: 70, mozjpeg: true }), "gray": plain().toColourspace("b-w").jpeg(), "CMYK": plain().toColourspace("cmyk").jpeg(),
    },
    gif: { "still": plain().gif(), "still with holes": wide.clone().gif(), "animation": moving().gif({ colours: 16 }) },
    tiff: {
        ...Object.fromEntries(["none", "lzw", "deflate", "packbits"].map(compression => [compression, plain().tiff({ compression })])), "alpha": wide.clone().tiff({ compression: "lzw" }), "tiles": plain().tiff({ compression: "deflate", tile: true, tileWidth: 64, tileHeight: 64 }),
        "differences": plain().tiff({ compression: "lzw", predictor: "horizontal" }), "16 bits": plain().toColourspace("rgb16").tiff({ compression: "lzw" }), "fax": plain().toColourspace("b-w").threshold(120).tiff({ compression: "ccittfax4", bitdepth: 1 }),
        "jpeg": plain().tiff({ compression: "jpeg" }), "webp": plain().tiff({ compression: "webp" }), "webp without losses": plain().tiff({ compression: "webp", lossless: true }),
    },
    svg: { "ours": Buffer.from(svg) },
    avif: { "lossy": plain().avif({ effort: 2 }), "lossless": plain().avif({ lossless: true, effort: 2 }), "alpha": wide.clone().avif({ effort: 2 }), "a color for each pixel": plain().avif({ chromaSubsampling: "4:4:4", effort: 2 }) },
};
assert.deepEqual(Object.keys(others).sort(), readers.toSorted());
for (const [reader, kinds] of Object.entries(others)) for (const writer of writers) test(`${reader} files of other encoders become ${writer} with only these two parts`, async () => {
    for (const [kind, source] of Object.entries(kinds)) {
        const file = Buffer.isBuffer(source) ? source : await source.clone().toBuffer(), options = { width: 70, format: writer }, moves = kind.includes("animation");
        const run = (...parts) => only([read[reader], write[writer], ...parts]).convert(file, options).then(result => result, error => error.code), whole = await full.convert(file, options).then(result => result, error => error.code);
        // Data of another format inside needs its reader, and an animated PNG file the writer for WebP.
        const also = reader === "tiff" && kind.startsWith("jpeg") ? read.jpeg : reader === "tiff" && kind.startsWith("webp") ? read.webp : moves && writer === "png" ? write.webp : undefined;
        if (moves && writer === "jpeg") assert.equal(whole, "UNSUPPORTED_CONVERSION", kind);
        else assert.equal(whole.format, writer, kind);
        if (also) assert.equal(await run(), "UNSUPPORTED_FORMAT", kind);
        assert.deepEqual(await run(...also ? [also] : []), whole, kind);
    }
});

test("without the writer for WebP, the files of other encoders can be read, too", async () => {
    const { convert } = only([read.jpeg, read.png, read.webp, write.avif]);
    for (const reader of ["jpeg", "png", "webp"]) for (const [kind, source] of Object.entries(others[reader])) {
        const file = Buffer.isBuffer(source) ? source : await source.clone().toBuffer();
        assert.deepEqual(await convert(file, { width: 70 }), await full.convert(file, { width: 70, format: "avif" }), `${reader}, ${kind}`);
    }
});

for (const [name, reads] of Object.entries({ webp: ["jpeg", "png", "gif", "webp"], avif: ["jpeg", "png", "webp"] })) test(`a Kotsubu only for ${name} makes such files of the common formats`, async () => {
    const entry = only([...reads.map(one => read[one]), write[name]]), options = { width: 70, quality: 75 };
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
        const { convert, optimize } = only([read.png, ...some.map(name => write[name])]), usual = some.includes("webp") ? "webp" : some.at(-1);
        assert.equal((await convert(files.png)).format, usual);
        assert.deepEqual(await optimize(files.png), await optimize(files.png, { format: usual }));
    }
    const { convert, metadata } = only([read.png]);
    for (const call of [convert, metadata]) await assert.rejects(call(files.png), error => code("UNSUPPORTED_FORMAT")(error) && error.message.includes("kotsubu/write/webp"));
});

test("an animated PNG file comes with the writer for WebP", async () => {
    const { convert } = only([read.gif, write.png, write.webp]);
    assert.deepEqual(await convert(files.gif, { format: "png" }), await full.convert(files.gif, { format: "png" }));
});

test("the error says which part is missing", async () => {
    const { convert, optimize, metadata } = only([read.jpeg, write.webp]);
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
    const some = only([read.tiff, read.svg, write.webp]), more = only([read.tiff, read.svg, read.jpeg, read.png, write.webp]);
    for (const file of [inside, drawing]) {
        await assert.rejects(some.convert(file), code("UNSUPPORTED_FORMAT"));
        assert.deepEqual(await some.convert(files.svg), await full.convert(files.svg), "after an error");
        assert.deepEqual(await more.convert(file), await full.convert(file));
    }
});

test("metadata works with any writer", async () => {
    for (const writer of writers) for (const reader of ["jpeg", "svg", "avif"]) {
        const { metadata } = only([read[reader], write[writer]]);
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

test("threads have the formats of each Kotsubu, too", async () => {
    const errors = [], few = new Kotsubu(node(), { formats: [read.jpeg, write.webp], onError: error => errors.push(error.code) }), all = new full.Kotsubu(node());
    assert.deepEqual(await few.convert(files.jpeg, { width: 50 }), await full.convert(files.jpeg, { width: 50 }));
    await assert.rejects(few.convert(files.png), code("UNSUPPORTED_FORMAT"));
    assert.equal((await all.convert(files.png)).format, "webp");
    const ask = async (images, file, type, more) => (await images.fetch(new Request("https://example.com/" + type, { headers: { Accept: "image/avif,image/webp" } }), { source: () => new Blob([file], { type }), width: 50, ...more })).headers.get("Content-Type");
    assert.deepEqual([await ask(few, files.jpeg, "image/jpeg"), await ask(all, files.jpeg, "image/jpeg", { format: "avif" })], ["image/webp", "image/avif"]);
    assert.deepEqual([await ask(few, files.png, "image/png"), errors], ["image/png", ["UNSUPPORTED_FORMAT"]]);
});

test("Kotsubu refuses everything that is no part", () => {
    for (const parts of [undefined, "jpeg", [undefined], ["jpeg"], [{}]]) assert.throws(() => only(parts), code("INVALID_OPTIONS"));
});

test("a Worker only contains the modules that it imports", async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-custom-"));
    t.after(() => rmSync(folder, { recursive: true, force: true }));
    cpSync(dist, join(folder, "node_modules/kotsubu/dist"), { recursive: true });
    cpSync(join(dist, "../package.json"), join(folder, "node_modules/kotsubu/package.json"));
    writeFileSync(join(folder, "index.mjs"), `import { Kotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";
const images = new Kotsubu({ formats: [jpeg, png, webp] });
await images.warmUp();
export default { fetch: async request => new Response((await images.convert(request.body, { width: 70 })).data) };`);
    const build = bundle(folder);
    const names = build.parts.map(({ name }) => name.match(/(core|read-\w+|write-\w+)\.wasm$/)?.[1]).filter(Boolean);
    assert.deepEqual(names.sort(), ["core", "read-jpeg", "read-png", "write-webp"]);
    assert.equal(build.parts.length, 5);
    // The same for JavaScript: what begins early with GIF files belongs to their reader.
    const script = readFileSync(build.modules[0].path, "utf8"), has = name => script.includes(name);
    assert.deepEqual(["_coming_start", "_gif_arrives"].map(has), [true, false]);
    t.diagnostic(`${build.gzip} bytes after gzip`);
    const app = worker(build);
    t.after(() => app.dispose());
    for (const file of [files.jpeg, files.png]) {
        const response = await app.dispatchFetch("http://localhost/", { method: "POST", body: file });
        assert.deepEqual(Buffer.from(await response.arrayBuffer()), Buffer.from((await full.convert(file, { width: 70 })).data));
    }
});

test("the objects of a Worker have the formats of each Kotsubu, in whatever order it imports them", async t => {
    for (const turn of [all => all, all => all.reverse()]) {
        const folder = mkdtempSync(join(tmpdir(), "kotsubu-custom-"));
        t.after(() => rmSync(folder, { recursive: true, force: true }));
        cpSync(dist, join(folder, "node_modules/kotsubu/dist"), { recursive: true });
        cpSync(join(dist, "../package.json"), join(folder, "node_modules/kotsubu/package.json"));
        const some = (name, entry, formats) => ({ imports: `import { Kotsubu as ${name}Kotsubu } from "kotsubu/${entry}";`, makes: `const ${name} = new ${name}Kotsubu(cloudflare(), { ${formats}onError: error => said.push(error.message) });` });
        const all = turn([{ imports: `import { cloudflare } from "kotsubu/cloudflare";\nexport { Images } from "kotsubu/cloudflare";`, makes: "const said = [];" }, some("few", "custom", "formats: [jpeg, webp], "), some("avif", "custom", "formats: [jpeg, png, avifWriter], ")]);
        writeFileSync(join(folder, "index.mjs"), `${all.map(({ imports }) => imports).join("\n")}
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";
import avifWriter from "kotsubu/write/avif";
${all.map(({ makes }) => makes).sort((a, b) => b.startsWith("const said") - a.startsWith("const said")).join("\n")}
export default { async fetch(request) {
    const { pathname } = new URL(request.url), images = pathname.startsWith("/few") ? few : avif, body = await request.arrayBuffer();
    if (pathname === "/said") return Response.json(said.splice(0));
    if (pathname.endsWith("convert")) return new Response((await images.convert(body, { width: 50 })).data);
    return await images.fetch(new Request(request.url, { headers: { Accept: "image/avif,image/webp" } }), { source: () => new Blob([body], { type: "image/png" }), width: 60 });
} };`);
        const app = worker(bundle(folder), { additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
        t.after(() => app.dispose());
        const ask = async (path, body) => { const answer = await app.dispatchFetch("http://localhost/" + path, { method: "POST", body }); return [answer.headers.get("Content-Type"), Buffer.from(await answer.arrayBuffer())]; };
        // At the same time, so that they have the same objects
        const [few, avif, one, other] = await Promise.all([ask("few.jpg", files.jpeg), ask("avif.jpg", files.jpeg), ask("few/convert", files.jpeg), ask("avif/convert", files.jpeg)]);
        assert.deepEqual([few[0], avif[0]], ["image/webp", "image/avif"]);
        assert.deepEqual([(await full.metadata(few[1])).format, (await full.metadata(avif[1])).width], ["webp", 60]);
        for (const [[, data], format] of [[one, "webp"], [other, "avif"]]) assert.deepEqual(data, Buffer.from((await full.convert(files.jpeg, { width: 50, format })).data));
        // Enough for each of the four objects to get both
        await Promise.all(Array.from({ length: 12 }, async (_, i) => assert.deepEqual([(await ask(`few${i}.jpg`, files.jpeg))[0], (await ask(`avif${i}.jpg`, files.jpeg))[0]], ["image/webp", "image/avif"])));
        // Only one of them reads PNG files. The other one leaves such a file as it is, and says what is missing.
        assert.deepEqual([(await ask("few.png", files.png))[0], (await ask("avif.png", files.png))[0]], ["image/png", "image/avif"]);
        const [message, ...more] = JSON.parse((await ask("said", ""))[1]);
        assert.match(message, /kotsubu\/read\/png/);
        assert.deepEqual(more, []);
    }
});

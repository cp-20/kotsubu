import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { deflateSync } from "node:zlib";
import sharp from "sharp";
import { convert } from "kotsubu";
import { bundle, compatibilityDate } from "../scripts/workerd.mjs";
import { chunk, movie, svg } from "./inputs.mjs";

// Rows of an opaque PNG file, with another filter in each one
function photo(w, h) {
    const rows = Buffer.alloc((3 * w + 1) * h);
    for (let y = 0, seed = 1; y < h; y++)
        for (let x = -1; x < 3 * w; x++) {
            seed = Math.imul(seed, 69069) + 1;
            rows[(3 * w + 1) * y + x + 1] = x < 0 ? y % 5 : y % 5 ? seed >>> 30 : 100 + 60 * Math.sin(x / 200 + y / 90);
        }
    const head = Buffer.alloc(13);
    head.writeUInt32BE(w);
    head.writeUInt32BE(h, 4);
    head.set([8, 2], 8);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

// A recording in which two small parts move over noise. It gets smaller by the same factor as the one of the
// warm-up, because the most common factors have loops of their own.
async function recording() {
    const w = 420, h = 240, frames = 12, pixels = Buffer.alloc(3 * w * h * frames);
    for (let i = 0, seed = 1; i < pixels.length; i++) {
        const frame = Math.floor(i / (3 * w * h)), at = i % (3 * w * h), x = Math.floor(at / 3) % w, y = Math.floor(at / (3 * w)), from = 40 + 6 * frame;
        const moves = frame && (x < 60 && y >= from && y < from + 40 || x > 340 && y >= from + 80 && y < from + 120);
        seed = Math.imul(seed, 69069) + 1;
        pixels[i] = moves || !frame ? 60 + (x >> 2) + (seed >>> 26) : pixels[at];
    }
    return sharp(pixels, { raw: { width: w, height: h * frames, channels: 3, pageHeight: h } }).gif({ dither: 0, delay: Array(frames).fill(50) }).toBuffer();
}

// The first conversions of an isolate take several times as long if V8 has to
// compile the code for them. So warmUp() has to reach what common pictures use.
// It misses that if a limit in the native code changes, such as the size from
// which PNG rows are resized on their own.
// Without the writer for PNG or the reader for SVG, it cannot make as many pictures.
const entries = {
    "kotsubu/lite": `import { convert, warmUp } from "kotsubu/lite";`,
    "kotsubu/custom": `import { Kotsubu } from "kotsubu/custom"; import jpeg from "kotsubu/read/jpeg"; import png from "kotsubu/read/png"; import gif from "kotsubu/read/gif"; import read from "kotsubu/read/webp"; import write from "kotsubu/write/webp"; const { convert, warmUp } = new Kotsubu({ formats: [jpeg, png, gif, read, write] });`,
};
for (const entry in entries) test(`after warmUp, common conversions with ${entry} find compiled code`, async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
    t.after(() => rmSync(folder, { recursive: true }));
    // At the default quality a small palette also takes the lossless WebP writer.
    const logo = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 128 128"><path fill="#38c" d="M8 8h112v112H8z"/><path fill="#fff" d="M16 16v96l96-48z"/></svg>');
    const icon = (await convert(logo, { width: 128, format: "png" })).data;
    const large = photo(1000, 700), files = {
        "icon-png": icon, "icon-webp": (await convert(icon)).data,
        "png": large, "gif": movie(), "recording": await recording(), ...entry === "kotsubu/lite" && { "svg": Buffer.from(svg) },
    };
    for (const [name, options] of Object.entries({
        "progressive": { format: "jpeg" }, "baseline": { format: "baseline-jpeg" }, "lossy": { quality: 80 }, "lossless": { quality: 100 },
    })) files[name] = (await convert(large, options)).data;
    for (const name in files) writeFileSync(join(folder, name), files[name]);
    const code = `
        import { readFileSync } from "node:fs";
        ${entries[entry]}
        const files = ${JSON.stringify(Object.keys(files))}.map(name => [name, readFileSync(${JSON.stringify(folder)} + "/" + name)]);
        await warmUp();
        for (const [name, file] of files) {
            console.log("=== " + name);
            await convert(file, name.startsWith("icon-") ? {} : { width: 300, quality: name === "recording" ? 90 : 80 });
        }`;
    // Into a file. After its first console.log, a child doesn't wait any more when a pipe is full, which happens at 64 KB if this process is slow to
    // read. Then lines of V8 get lost, and the names of the files come too late: on a busy machine, one of them had 6 more functions.
    const said = join(folder, "said.txt"), to = openSync(said, "w");
    execFileSync(process.execPath, ["--trace-wasm-compilation-times", "--input-type=module", "-e", code], { cwd: import.meta.dirname, stdio: ["ignore", to, "inherit"] });
    closeSync(to);
    const output = readFileSync(said, "utf8");
    const [before, ...parts] = output.split("=== ");
    const compiled = text => text.match(/using Liftoff/g)?.length ?? 0;
    assert.ok(compiled(before) > 100, "V8 has to tell which functions it compiles, or this test sees nothing");
    const rest = Object.fromEntries(parts.map(part => [part.slice(0, part.indexOf("\n")), compiled(part)]));
    assert.equal(parts.length, Object.keys(files).length);
    for (const [name, count] of Object.entries(rest)) {
        t.diagnostic(`${name}: ${count}`);
        assert.ok(count <= 4, `${name}: V8 compiles ${count} more functions`);
    }
});

// V8 collects garbage when about 1 MB of it is there. If warmUp() leaves nearly
// as much, one of the first requests has to wait for that, and which one is
// chance. Only workerd shows this: V8 stores numbers in another way in Node.js.
test("warmUp leaves little garbage in workerd", { skip: process.platform !== "linux" && "needs stdbuf" }, async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
    t.after(() => rmSync(folder, { recursive: true }));
    writeFileSync(join(folder, "index.mjs"), `import { warmUp } from ${JSON.stringify(fileURLToPath(new URL("../dist/worker.mjs", import.meta.url)))};
await warmUp();
export default { fetch: () => new Response("a") };`);
    const { root, parts } = bundle(folder);
    const modules = parts.map(({ name }) => `(name = "${name}", ${name.endsWith(".wasm") ? "wasm" : "esModule"} = embed "${name}")`);
    writeFileSync(join(root, "config.capnp"), `using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (v8Flags = ["--trace-gc"],
    services = [(name = "main", worker = (modules = [${modules}], compatibilityDate = "${compatibilityDate}"))],
    sockets = [(name = "http", address = "127.0.0.1:0", http = (), service = "main")]);`);
    // V8 writes to a buffer, which stdbuf takes away.
    const program = createRequire(import.meta.url)("workerd").default;
    const child = spawn("stdbuf", ["-o0", program, "serve", "--control-fd=3", "config.capnp"], { cwd: root, stdio: ["ignore", "pipe", "pipe", "pipe"] });
    t.after(() => child.kill("SIGKILL"));
    let output = "", control = "";
    for (const stream of [child.stdout, child.stderr]) stream.on("data", data => output += data);
    const port = await new Promise((resolve, reject) => {
        child.on("error", reject).on("exit", () => reject(new Error(output)));
        child.stdio[3].on("data", data => {
            const found = /"port":\s*(\d+)/.exec(control += data);
            if (found) resolve(found[1]);
        });
    });
    const collections = () => output.match(/(Scavenge|Mark-Compact).*/g) ?? [];
    const send = async count => {
        for (let i = 0; i < count; i++) await (await fetch(`http://127.0.0.1:${port}/`)).text();
        await new Promise(resolve => setTimeout(resolve, 20));
    };
    await send(60);
    assert.deepEqual(collections(), [], "V8 collected garbage in warmUp() or in the first 60 requests");
    for (let i = 0; i < 50 && !collections().length; i++) await send(100);
    assert.ok(collections().length, "V8 has to tell when it collects garbage, or this test sees nothing");
});

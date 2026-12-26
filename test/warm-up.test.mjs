import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import { convert } from "kotsubu";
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

// The first conversions of an isolate take several times as long if V8 has to
// compile the code for them. So warmUp() has to reach what common pictures use.
// It misses that if a limit in the native code changes, such as the size from
// which PNG rows are resized on their own.
test("after warmUp, common conversions find compiled code", async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
    t.after(() => rmSync(folder, { recursive: true }));
    // At the default quality a small palette also takes the lossless WebP writer.
    const logo = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 128 128"><path fill="#38c" d="M8 8h112v112H8z"/><path fill="#fff" d="M16 16v96l96-48z"/></svg>');
    const icon = (await convert(logo, { width: 128, format: "png" })).data;
    const large = photo(1000, 700), files = {
        "icon-png": icon, "icon-webp": (await convert(icon)).data,
        "png": large, "gif": movie(), "svg": Buffer.from(svg),
    };
    for (const [name, options] of Object.entries({
        "progressive": { format: "jpeg" }, "baseline": { format: "baseline-jpeg" }, "lossy": { quality: 80 }, "lossless": { quality: 100 },
    })) files[name] = (await convert(large, options)).data;
    for (const name in files) writeFileSync(join(folder, name), files[name]);
    const code = `
        import { readFileSync } from "node:fs";
        import { convert, warmUp } from "kotsubu/lite";
        const files = ${JSON.stringify(Object.keys(files))}.map(name => [name, readFileSync(${JSON.stringify(folder)} + "/" + name)]);
        await warmUp();
        for (const [name, file] of files) {
            console.log("=== " + name);
            await convert(file, name.startsWith("icon-") ? {} : { width: 300, quality: 80 });
        }`;
    const output = execFileSync(process.execPath, ["--trace-wasm-compilation-times", "--input-type=module", "-e", code],
        { cwd: import.meta.dirname, encoding: "utf8", maxBuffer: 1 << 26 });
    const [before, ...parts] = output.split("=== ");
    const compiled = text => text.match(/using Liftoff/g)?.length ?? 0;
    assert.ok(compiled(before) > 100, "V8 has to tell which functions it compiles, or this test sees nothing");
    const rest = Object.fromEntries(parts.map(part => [part.slice(0, part.indexOf("\n")), compiled(part)]));
    assert.equal(parts.length, Object.keys(files).length);
    for (const [name, count] of Object.entries(rest)) assert.ok(count <= 4, `${name}: V8 compiles ${count} more functions`);
});

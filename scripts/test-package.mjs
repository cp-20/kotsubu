import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { convert, MAX_INPUT_BYTES, metadata } from "kotsubu";
import { files } from "./assets.mjs";
import { bundle, worker } from "./workerd.mjs";
import { movie, png, svg } from "../test/inputs.mjs";

const cwd = mkdtempSync(join(tmpdir(), "kotsubu-"));
const run = (cmd, args, dir = cwd) => execFileSync(cmd, args, {
    cwd: dir, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});
try {
    const [pack] = JSON.parse(run("npm", ["pack", "--json", "--pack-destination", cwd], process.cwd()));
    assert.equal(pack.name, "kotsubu");
    const expected = ["README.md", "README.ja.md", "LICENSE", "package.json", ...files("dist")].sort();
    assert.deepEqual(pack.files.map(f => f.path).sort(), expected);
    for (const entry of pack.files) {
        if (entry.path.startsWith("dist/"))
            assert.equal(entry.mode, entry.path.endsWith(".sh") ? 0o755 : 0o644,
                "Unexpected permissions in the archive: " + entry.path);
    }
    console.log("npm archive: " + pack.size + " bytes, " + expected.length + " files");
    writeFileSync(join(cwd, "package.json"), '{"type":"module","private":true}');
    run("npm", ["install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund", "./" + pack.filename]);
    const install = join(cwd, "node_modules/kotsubu");
    for (const file of expected) {
        assert(readFileSync(join(install, file)).equals(readFileSync(file)), "Packed bytes differ: " + file);
    }

    // Test the tarball outside the checkout. Package self-resolution must not
    // hide missing exports, assets or accidental dependency on a devDependency.
    writeFileSync(join(cwd, "input.png"), png(320, 240));
    writeFileSync(join(cwd, "input.gif"), movie());
    writeFileSync(join(cwd, "input.svg"), svg);
    cpSync("examples/node.mjs", join(cwd, "node.mjs"));
    run(process.execPath, ["node.mjs", "input.png", "thumb.webp"]);
    run(process.execPath, ["--input-type=module", "-e", `
        import assert from "node:assert/strict";
        import { readFileSync as read } from "node:fs";
        import * as full from "kotsubu";
        import * as lite from "kotsubu/lite";
        import * as webpOnly from "kotsubu/webp";
        import * as avifOnly from "kotsubu/avif";
        import { createKotsubu, KotsubuError } from "kotsubu/custom";
        import png from "kotsubu/read/png";
        import webp from "kotsubu/write/webp";
        const { convert, metadata } = full;
        const names = ["KotsubuError", "MAX_INPUT_BYTES", "accepted", "convert", "metadata", "optimize", "warmUp"];
        for (const entry of [full, lite, webpOnly, avifOnly]) {
            assert.deepEqual(Object.keys(entry).sort(), names);
            assert.equal(entry.MAX_INPUT_BYTES, 8388608);
            assert.equal(entry.KotsubuError, KotsubuError);
        }
        assert.deepEqual(await createKotsubu([png, webp]).convert(read("input.png")), await full.convert(read("input.png")));
        assert.equal((await metadata(read("thumb.webp"))).width, 256);
        assert.equal((await lite.convert(read("input.gif"))).frames, 3);
        assert.equal((await convert(read("input.svg"))).format, "webp");
        assert.deepEqual(await convert(read("input.png"), { format: "avif" }), await avifOnly.convert(read("input.png")));
    `]);

    // What both READMEs say about the size of a Worker, for each entry
    const said = (file, entry) => Number(readFileSync(file, "utf8").match(new RegExp(`^\\| \`${entry}\` \\|[^|]*\\|[^|]*\\| ([\\d,]+) KB \\|$`, "m"))?.[1].replace(",", "") ?? assert.fail(`${file} doesn't give the size of a Worker with ${entry}`));

    for (const [entry, modules] of [["kotsubu/webp", 7], ["kotsubu/lite", 11], ["kotsubu", 14]]) {
        const source = readFileSync("examples/worker/src/index.ts", "utf8");
        writeFileSync(join(cwd, "index.ts"), source.replace("kotsubu/lite", entry));
        const build = bundle(cwd, "index.ts");
        const kb = build.upload.gzip / 1000;
        assert.equal(build.parts.length, modules);
        for (const file of ["README.md", "README.ja.md"])
            assert(Math.abs(said(file, entry) / kb - 1) < 0.02, `${file} says ${said(file, entry)} KB for ${entry}. It has ${kb.toFixed(0)}. Run node bench/bundle.mjs bench/results/bundle.json.`);
        assert(!readFileSync(build.modules[0].path, "utf8").includes("node:fs"));
        console.log(entry + ": " + build.bytes + " bytes, " + build.gzip + " gzip");
        const app = worker(build);
        try {
            const send = body => app.dispatchFetch("http://localhost/", { method: "POST", body });
            const get = await app.dispatchFetch("http://localhost/");
            assert.equal(get.status, 405);
            assert.equal(get.headers.get("allow"), "POST");
            assert.equal((await send()).status, 400);
            for (const bytes of [png(320, 240), movie(), ...entry === "kotsubu/webp" ? [] : [svg]]) {
                const response = await send(bytes);
                const out = Buffer.from(await response.arrayBuffer());
                assert.equal(response.status, 200, out.toString("utf8", 0, 100));
                assert.equal(response.headers.get("content-type"), "image/webp");
                assert.equal(response.headers.get("x-content-type-options"), "nosniff");
                assert.equal(out.toString("ascii", 8, 12), "WEBP");
                assert.deepEqual(out, Buffer.from((await convert(bytes, { width: 128, height: 128 })).data));
                if (bytes[0] === 71) assert(out.includes(Buffer.from("ANIM")));
            }
            for (const [input, status, code] of [
                [new Uint8Array([1, 2]), 415, "UNSUPPORTED_FORMAT"],
                [png().subarray(0, 18), 422, "DECODE_FAILED"],
                [new Uint8Array(MAX_INPUT_BYTES + 1), 413, "LIMIT_EXCEEDED"],
            ]) {
                const invalid = await send(input);
                assert.equal(invalid.status, status);
                assert.equal(await invalid.text(), code);
            }
        } finally {
            await app.dispose();
        }
    }

    // The examples in docs/limits.md, by their headings: another part can get an example, too.
    const guide = readFileSync("docs/limits.md", "utf8"), example = (heading, language) => {
        const code = guide.split(`\n## ${heading}\n`)[1]?.split("\n## ")[0].split("```" + language + "\n")[1]?.split("```")[0];
        assert(code, `docs/limits.md has no example in ${language} below "${heading}"`);
        return code;
    };
    // It's the inside of a function.
    const refuse = new (async () => {}).constructor("convert", "metadata", "input", example("Long animations", "js").replace(/^import .*\n/, ""));
    assert.equal(await refuse(convert, metadata, movie()), undefined);
    assert.equal((await refuse(convert, metadata, Buffer.concat([movie(), Buffer.alloc(200_000)]))).status, 413);

    // The Durable Object, with its configuration
    const block = language => example("More time in a Durable Object", language);
    const { durable_objects: { bindings: [binding] }, migrations: [{ new_sqlite_classes: classes }] } = JSON.parse(block("json"));
    assert.deepEqual(classes, [binding.class_name]);
    writeFileSync(join(cwd, "object.mjs"), block("js"));
    const objects = worker(bundle(cwd, "object.mjs"), { durableObjects: { [binding.name]: { className: binding.class_name, useSQLite: true } } });
    try {
        const photo = png(900, 600), avif = await convert(photo, { format: "avif", width: 600 });
        for (const body of [photo, movie(), avif.data]) {
            const response = await objects.dispatchFetch("http://localhost/", { method: "POST", body });
            const out = Buffer.from(await response.arrayBuffer());
            assert.equal(response.status, 200, out.toString("utf8", 0, 200));
            assert.equal(response.headers.get("content-type"), "image/webp");
            assert.deepEqual(out, Buffer.from((await convert(body, { format: "webp", width: 360 })).data));
        }
    } finally {
        await objects.dispose();
    }

    const { default: node } = await import("../test/entries.mjs");
    cpSync("test/entries.mjs", join(cwd, "entries.mjs"));
    const both = worker(bundle(cwd, "entries.mjs"));
    try {
        const url = "http://localhost/";
        const photo = png(60, 40), avif = await convert(photo, { format: "avif" });
        for (const body of [photo, movie(), svg, avif.data, Uint8Array.of(1, 2, 3)]) {
            const init = { method: "POST", body };
            const expected = await node.fetch(new Request(url, init));
            const actual = await both.dispatchFetch(url, init);
            assert.equal(actual.status, 200);
            assert.deepEqual(await actual.json(), await expected.json());
        }
    } finally {
        await both.dispose();
    }
} finally {
    rmSync(cwd, { recursive: true, force: true });
}

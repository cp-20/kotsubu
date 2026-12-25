import { strict as assert } from "node:assert";
import { chmodSync, copyFileSync, mkdirSync, readFileSync, rmSync, statSync } from "node:fs";
import { dirname, join } from "node:path";
import { digest, files, heicSources, manifest, notices, wasm } from "./assets.mjs";

const check = process.argv.includes("--check");
if (readFileSync("build/manifest.json", "utf8") !== manifest())
    throw new Error("Native files changed. Run npm run build before packing.");
const entries = new Map();
// npm records mode bits. Downloads may come from a private build cache
// and emcc can mark a Wasm data file executable. Only ship executable scripts.
const mode = target => target.endsWith(".sh") ? 0o755 : 0o644;
function include(source, target) {
    assert(!entries.has("dist/" + target));
    entries.set("dist/" + target, source);
}
for (const file of files("src")) {
    assert(/\.(?:mjs|d\.mts)$/.test(file), "Unexpected source: " + file);
    include(file, file.slice(4));
}
for (const name of wasm) {
    const input = "build/wasm/" + name;
    if (name.endsWith(".wasm")) assert(WebAssembly.validate(readFileSync(input)), "Invalid " + name);
    include(input, "wasm/" + name);
}
for (const name of notices) include("build/wasm/" + name, name);
for (const name of heicSources) include("build/native/heic/" + name, "relink/archives/" + name);
// The scripts that build the HEIC module, and all files that they and those files name
const relink = new Set(["native/complete/heic-deps.sh", "native/complete/heic-link.sh"]);
for (const path of relink) {
    include(path, "relink/" + path);
    for (const [, build, header] of readFileSync(path, "utf8").matchAll(/\$here\/([\w./-]+\.(?:cpp|c|patch)\b)|^#include "(.+)"/gm))
        relink.add(build ? "native/" + build : join(dirname(path), header));
}
include("docs/relink.md", "relink/README.md");
if (!check) {
    rmSync("dist", { recursive: true, force: true });
    for (const [target, source] of entries) {
        mkdirSync(dirname(target), { recursive: true });
        copyFileSync(source, target);
        chmodSync(target, mode(target));
    }
}
assert.deepEqual(files("dist").sort(), [...entries.keys()].sort(), "Run npm run assemble to refresh dist/");
for (const [target, source] of entries) {
    assert.equal(digest(target), digest(source), "Outdated file: " + target);
    assert.equal(statSync(target).mode & 0o7777, mode(target), "Run npm run assemble to refresh " + target);
}
console.error("Verified " + entries.size + " distribution files.");

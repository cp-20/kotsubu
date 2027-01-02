import { strict as assert } from "node:assert";
import { chmodSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { dirname, matchesGlob } from "node:path";
import { files, manifest, notices, wasm } from "./assets.mjs";
import { edge } from "./edge.mjs";

const check = process.argv.includes("--check");
if (readFileSync("build/manifest.json", "utf8") !== manifest())
    throw new Error("Native files changed. Run npm run build before packing.");
const entries = new Map();
// npm records mode bits. Downloads may come from a private build cache
// and emcc can mark a Wasm data file executable. Only ship executable scripts.
const mode = target => target.endsWith(".sh") ? 0o755 : 0o644;
function include(content, target) {
    assert(!entries.has("dist/" + target));
    entries.set("dist/" + target, content);
}
for (const file of files("src")) {
    assert(/\.(?:mjs|d\.mts)$/.test(file), "Unexpected source: " + file);
    include(readFileSync(file), file.slice(4));
}
for (const name of wasm) {
    const content = readFileSync("build/wasm/" + name);
    if (name.endsWith(".wasm")) assert(WebAssembly.validate(content), "Invalid " + name);
    include(content, "wasm/" + name);
}
for (const name of notices) include(readFileSync("build/wasm/" + name), name);
// What package.json names for the edge runtime of Next.js
const { version, exports } = JSON.parse(readFileSync("package.json", "utf8")), named = Object.values(exports).flatMap(one => one["edge-light"] ?? []).map(path => {
    assert(path.startsWith("./dist/edge/"), path);
    return path.slice("./dist/edge/".length);
});
assert(entries.get("dist/engine/version.mjs").includes(`"${version}"`), `Write version ${version} of package.json into src/engine/version.mjs, too.`);
const workers = named.flatMap(path => path.includes("*") ? [...entries.keys()].map(file => file.slice(5)).filter(file => matchesGlob(file, path)) : path);
for (const [target, content] of edge(workers, file => entries.get("dist/" + file).toString())) include(Buffer.from(content), target);
if (!check) {
    rmSync("dist", { recursive: true, force: true });
    for (const [target, content] of entries) {
        mkdirSync(dirname(target), { recursive: true });
        writeFileSync(target, content);
        chmodSync(target, mode(target));
    }
}
assert.deepEqual(files("dist").sort(), [...entries.keys()].sort(), "Run npm run assemble to refresh dist/");
for (const [target, content] of entries) {
    assert(readFileSync(target).equals(content), "Outdated file: " + target);
    assert.equal(statSync(target).mode & 0o7777, mode(target), "Run npm run assemble to refresh " + target);
}
console.error("Verified " + entries.size + " distribution files.");

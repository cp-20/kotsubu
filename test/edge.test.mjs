// What each entry of the package gives to whom, and the copies for the edge runtime of Next.js
import assert from "node:assert/strict";
import { existsSync, globSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path/posix";
import { test } from "node:test";

const root = join(import.meta.dirname, ".."), read = name => readFileSync(join(root, name), "utf8"), { exports } = JSON.parse(read("package.json"));
/** The first one of the conditions that somebody has, as all of them resolve it */
const resolve = (entry, conditions) => typeof entry === "string" ? entry : Object.entries(entry).find(([name]) => name === "default" || conditions.includes(name))?.[1];
const worker = name => `./dist/${name}worker.mjs`, node = name => `./dist/${name}node.mjs`;
const right = {
    ".": [worker(""), node("")], "./lite": [worker("lite-"), node("lite-")], "./webp": [worker("webp-"), node("webp-")], "./avif": [worker("avif-"), node("avif-")], "./custom": [worker("custom-"), node("custom-")],
    "./read/*": ["./dist/parts/read-*.mjs", "./dist/parts/node/read-*.mjs"], "./write/*": ["./dist/parts/write-*.mjs", "./dist/parts/node/write-*.mjs"],
};

test("everybody gets the same file as without the copies", () => {
    for (const [name, [forWorkers, forNode]] of Object.entries(right)) {
        for (const conditions of [["workerd", "worker", "module", "browser", "import"], ["workerd"], ["deno", "import"], ["bun", "import"], ["import"], []]) assert.equal(resolve(exports[name], conditions), forWorkers, `${name} ${conditions}`);
        for (const conditions of [["node", "import"], ["node", "import", "module-sync"], ["deno", "node", "import"], ["bun", "node", "import"]]) assert.equal(resolve(exports[name], conditions), forNode, `${name} ${conditions}`);
        // Only the package itself has threads for web pages.
        assert.equal(resolve(exports[name], ["browser", "module", "import"]), name === "." ? "./dist/browser.mjs" : forWorkers, name);
        assert.equal(resolve(exports[name], ["edge-light", "worker", "browser", "module", "import"]), forWorkers.replace("./dist/", "./dist/edge/"), name);
    }
    for (const [name, entry] of Object.entries(exports)) if (!right[name]) assert(typeof entry === "string" || !("edge-light" in entry), name);
});

test("the copies only differ in what they import, and lead to all modules", () => {
    const imports = /(?:from|import)\s*\(?"(\.[^"]+)"/g, seen = new Set, modules = new Set;
    function follow(file) {
        if (seen.has(file)) return;
        seen.add(file);
        assert(existsSync(join(root, file)), file);
        const text = read(file), plain = text => text.replace(imports, "");
        if (file.startsWith("dist/edge/")) assert.equal(plain(text), plain(read(file.replace("/edge/", "/"))), file);
        for (const [, name] of text.matchAll(imports)) {
            const target = join(dirname(file), name);
            if (!target.includes(".wasm")) { follow(target); continue; }
            assert(target.endsWith(".wasm?module") && file.startsWith("dist/edge/"), `${file} imports ${name}`);
            assert(existsSync(join(root, target.slice(0, -7))), target);
            modules.add(target.slice(0, -7));
        }
    }
    for (const entry of Object.values(exports)) if (entry["edge-light"]) for (const file of globSync(entry["edge-light"].slice(2), { cwd: root })) follow(file);
    assert.deepEqual([...modules].sort(), globSync("dist/wasm/*.wasm", { cwd: root }).sort());
    assert.deepEqual([...seen].filter(file => file.startsWith("dist/edge/")).sort(), globSync("dist/edge/**/*.mjs", { cwd: root }).sort());
});

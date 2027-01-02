import assert from "node:assert/strict";
import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { test } from "node:test";
import { png } from "../test/inputs.mjs";
import { bundle } from "../scripts/workerd.mjs";
import { memoryWorker } from "./heap.mjs";

// Kotsubu has modules without a memory of their own, and the other package has one module for everything.
for (const [name, code] of Object.entries({
    "kotsubu": `import { convert, warmUp } from "kotsubu";\nawait warmUp();\nconst make = image => convert(image, { width: 90 });`,
    "wasm-image-optimization": `import { optimizeImage } from "wasm-image-optimization/workerd";\nconst make = image => optimizeImage({ image, width: 90, format: "webp" });`,
})) test(`the benchmark sees the memory of ${name}`, async t => {
    const folder = "bench/local/heap-" + name;
    mkdirSync(folder, { recursive: true });
    t.after(() => rmSync(folder, { recursive: true, force: true }));
    writeFileSync(folder + "/index.mjs", `${code}\nexport default { async fetch(request) { return new Response((await make(new Uint8Array(await request.arrayBuffer()))).data); } };`);
    const app = memoryWorker(bundle(folder));
    t.after(() => app.dispose());
    const sizes = [];
    for (const side of [40, 1200]) {
        const response = await app.dispatchFetch("http://localhost/", { method: "POST", body: png(side, side, true) });
        assert.equal(response.status, 200);
        assert((await response.arrayBuffer()).byteLength > 0);
        sizes.push(Number(response.headers.get("x-linear-bytes")));
    }
    t.diagnostic(sizes.join(", "));
    assert(sizes.every(size => size > 0 && size % 65536 === 0));
    assert(sizes[1] > sizes[0], "a large picture needs more memory than a small one");
});

test("the benchmark counts an instance that a conversion lets go", async t => {
    const folder = "bench/local/heap-again";
    mkdirSync(folder, { recursive: true });
    t.after(() => rmSync(folder, { recursive: true, force: true }));
    // A module with nothing but a memory of one page
    writeFileSync(folder + "/memory.wasm", Buffer.from("0061736d010000000503010001070a01066d656d6f72790200", "hex"));
    writeFileSync(folder + "/index.js", `import wasm from "./memory.wasm";
        const make = pages => { new WebAssembly.Instance(wasm).exports.memory.grow(pages); };
        make(9), make(0);
        export default { async fetch() { make(3), make(1); return new Response("ok"); } };`);
    const app = memoryWorker({ root: folder, modules: [{ type: "ESModule", path: folder + "/index.js" }, { type: "CompiledWasm", path: folder + "/memory.wasm" }] });
    t.after(() => app.dispose());
    const pages = [];
    for (let i = 0; i < 2; i++) pages.push((await app.dispatchFetch("http://localhost/")).headers.get("x-linear-bytes") / 65536);
    // The newest one from before, and the two of the conversion
    assert.deepEqual(pages, [1 + 4 + 2, 2 + 4 + 2]);
});

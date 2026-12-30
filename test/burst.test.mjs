// How many instances many calls at the same time make in workerd. Node.js can't show this, because its entry waits for a file first.
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { bundle, worker } from "../scripts/workerd.mjs";
import { flat, heic, png } from "./inputs.mjs";

const source = entry => `import { convert } from "./dist/${entry}.mjs";
// The modules with a memory of their own, and how often each part of the common module was there
let instances = 0;
const parts = new Map();
WebAssembly.Instance = new Proxy(WebAssembly.Instance, { construct(create, values) {
    const [module] = values;
    if (WebAssembly.Module.exports(module).some(({ name }) => name === "memory")) instances++;
    else parts.set(module, (parts.get(module) ?? 0) + 1);
    return new create(...values);
} });
export default { async fetch(request) {
    const file = new Uint8Array(await request.arrayBuffer()), count = Number(new URL(request.url).pathname.slice(1));
    const options = JSON.parse(request.headers.get("options"));
    const results = await Promise.all(Array.from({ length: count }, () => convert(file, options)));
    return Response.json({ instances, parts: Math.max(...parts.values()), sizes: results.map(({ width, height, frames }) => [width, height, frames].join()) });
} };`;

const small = png(40, 30, true), large = flat.movie(2000, 1200, 3);

for (const entry of ["lite-worker", "worker"]) test(`calls at the same time share one instance of each module in ${entry}.mjs`, async t => {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-burst-"));
    t.after(() => rmSync(folder, { recursive: true, force: true }));
    cpSync(fileURLToPath(new URL("../dist", import.meta.url)), join(folder, "dist"), { recursive: true });
    writeFileSync(join(folder, "index.mjs"), source(entry));
    const app = worker(bundle(folder));
    t.after(() => app.dispose());
    async function run(count, body, size, options = { quality: 100 }) {
        const response = await app.dispatchFetch("http://localhost/" + count, { method: "POST", body, headers: { options: JSON.stringify(options) } });
        const { instances, parts, sizes } = await response.json();
        assert.deepEqual(sizes, Array(count).fill(size));
        assert(parts <= Math.min(instances, 2), `${parts} instances of a part for the common module`);
        return instances;
    }
    assert.equal(await run(12, small, "40,30,1"), 1, "the first calls");
    const requests = await Promise.all(Array.from({ length: 8 }, () => run(3, small, "40,30,1")));
    assert.deepEqual(requests, Array(8).fill(1), "more requests");
    // This one needs more than 32 MiB, so its instance doesn't stay.
    assert.equal(await run(1, large, "2000,1200,3"), 1);
    assert.equal(await run(12, small, "40,30,1"), 2, "after a large picture");
    if (entry !== "worker") return;
    assert.equal(await run(12, small, "40,30,1", { format: "avif" }), 3, "to AVIF");
    assert.equal(await run(12, heic, "40,64,1"), 4, "from HEIC");
});

// How long a visitor waits for a photo of an iPhone that takes a second to arrive: with a Worker that converts it afterwards, and with one that converts it meanwhile.
// This is for the front page. node bench/waiting.mjs PHOTO [RUNS] writes bench/results/waiting.json, and docs/lake.avif, which is the result. The photo is the one of front.mjs.
import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { cpus } from "node:os";
import { placeholder } from "kotsubu";
import { bundle, worker } from "../scripts/workerd.mjs";

const [path, runs = 9] = process.argv.slice(2), photo = readFileSync(path), arrives = 1000, piece = 16 << 10, middle = list => list.toSorted((a, b) => a - b)[list.length >> 1];
const folder = "bench/local/waiting", shape = { width: 760, height: 760, fit: "cover" };
mkdirSync(folder, { recursive: true });
writeFileSync(folder + "/index.mjs", `import { convert, warmUp } from "kotsubu";
await warmUp();
export default { async fetch(request) {
    const { pathname, searchParams } = new URL(request.url), { body } = await fetch(searchParams.get("from"));
    const { data, contentType } = await convert(pathname === "/afterwards" ? await new Response(body).arrayBuffer() : body, ${JSON.stringify({ ...shape, format: "avif" })});
    return new Response(data, { headers: { "Content-Type": contentType } });
} };`);

// Every piece comes at its time, and the last one after `arrives` ms. It tells when that really was.
let last;
const origin = createServer((_, answer) => {
    const began = performance.now();
    let at = 0;
    // Like a server of pictures, it says how many bytes come.
    answer.writeHead(200, { "Content-Length": photo.length });
    const next = () => {
        const due = Math.min(photo.length, Math.ceil(photo.length * (performance.now() - began) / arrives));
        if (due > at) answer.write(photo.subarray(at, at = due));
        if (at < photo.length) return setTimeout(next, piece / photo.length * arrives);
        last = performance.now() - began;
        answer.end();
    };
    next();
});
await new Promise(done => origin.listen(0, "127.0.0.1", done));
const app = worker(bundle(folder)), from = `http://127.0.0.1:${origin.address().port}/`, times = { afterwards: [], meanwhile: [] }, files = new Set();
try {
    for (let i = -1; i < runs; i++) for (const way in times) {
        const began = performance.now(), answer = await app.dispatchFetch(`http://localhost/${way}?from=${from}`), data = Buffer.from(await answer.arrayBuffer());
        assert.equal(answer.status, 200, String(data).slice(0, 200));
        assert(last > arrives - 1 && last < arrives + 60, `The last piece came after ${last} ms.`);
        files.add(data.toString("base64"));
        writeFileSync("docs/lake.avif", data);
        // The first one of each also compiles code.
        if (i >= 0) times[way].push(performance.now() - began);
    }
} finally {
    await app.dispose();
    origin.close();
}
assert.equal(files.size, 1, "Both have to make the same file.");
const result = { date: new Date().toISOString().slice(0, 10), cpu: cpus()[0].model, bytes: photo.length, arrives, afterwards: Math.round(middle(times.afterwards)), meanwhile: Math.round(middle(times.meanwhile)), blur: (await placeholder(photo, shape)).dataURL };
writeFileSync("bench/results/waiting.json", JSON.stringify(result, null, 4) + "\n");
console.log(JSON.stringify(result), JSON.stringify(times, (_, v) => typeof v === "number" ? Math.round(v) : v));

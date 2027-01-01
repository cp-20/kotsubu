// The same server on every platform, and the same checks. Bun and Deno only if this computer has them, or from scripts/runtimes.sh, as in CI. Then they have to be there.
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { kept } from "../dist/engine/kept.mjs";
import { light } from "../dist/engine/light.mjs";
import { inLine } from "../dist/engine/line.mjs";
import { serve } from "../dist/serve.mjs";
import { bundle, worker } from "../scripts/workerd.mjs";
import { flatJpeg } from "./inputs.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), folder = mkdtempSync(join(tmpdir(), "kotsubu-serve-"));
cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
cpSync(here("serve"), folder, { recursive: true });

const [W, H] = [1200, 900], noise = Buffer.alloc(3 * W * H, 0).map((_, i) => 128 + 100 * Math.sin(i / 997) + i * 7919 % 31);
const photo = await sharp(noise, { raw: { width: W, height: H, channels: 3 } }).jpeg({ quality: 92 }).toBuffer(), small = await sharp(photo).resize(300).jpeg().toBuffer();
const film = await sharp(Buffer.concat(Array.from({ length: 6 }, (_, n) => Buffer.alloc(3 * 200 * 150, 0).map((_, i) => (i + 9000 * n) % 251))), { raw: { width: 200, height: 900, channels: 3, pageHeight: 150 } }).gif({ delay: 100 }).toBuffer();
// The same photo with 9 MB of segments that nobody needs
const heavy = Buffer.concat([photo.subarray(0, 2), ...Array(144).fill(Buffer.concat([Buffer.from([0xff, 0xef, 0xff, 0xff]), Buffer.alloc(65533, 7)])), photo.subarray(2)]);
const files = {
    "panorama.jpg": ["image/jpeg", flatJpeg(10000, 400, {})], "heavy.jpg": ["image/jpeg", heavy], "heavy-large.jpg": ["image/jpeg", heavy],
    "photo.jpg": ["image/jpeg", photo], "small.jpg": ["image/jpeg", small], "film.gif": ["image/gif", film], "broken.png": ["image/png", Buffer.from("\x89PNG\r\n\x1a\nno", "latin1")],
    "bad.svg": ["image/svg+xml", Buffer.from("<svg xmlns='http://www.w3.org/2000/svg'><script>alert(1)</script>")], "page.html": ["text/html", Buffer.from("<script>alert(1)</script>")],
    "large.bmp": ["image/bmp", Buffer.alloc(9 << 20, "BM")], "huge.bmp": ["image/bmp", Buffer.alloc(9 << 20, 1)], "private.jpg": ["image/jpeg", small, { "Cache-Control": "private, max-age=60" }],
};
const got = {}, origin = createServer((request, response) => {
    const name = request.url.slice(1), [type, data, more] = files[name] ?? [];
    got[name] = (got[name] ?? 0) + 1;
    if (!data) return response.writeHead(404).end();
    response.writeHead(200, { "Content-Type": type, ...request.url.includes("large") ? {} : { "Content-Length": data.length }, ...more }).end(data);
});
await new Promise(done => origin.listen(0, "127.0.0.1", done));
const ORIGIN = `http://127.0.0.1:${origin.address().port}/`, ends = [() => origin.close(), () => rmSync(folder, { recursive: true, force: true })];
after(async () => { for (const end of ends.reverse()) await end(); });

/** Another program that says its port */
async function program(command, ...args) {
    const run = spawn(command, [...args, "node.mjs"], { cwd: folder, env: { ...process.env, ORIGIN }, stdio: ["ignore", "pipe", "inherit"] });
    ends.push(() => run.kill());
    let said = "";
    const port = await new Promise((done, fail) => { run.on("error", fail).on("exit", code => fail(new Error(`${command} ended with ${code}`))); run.stdout.on("data", data => { const found = /port (\d+)/.exec(said += data); if (found) done(found[1]); }); });
    return (path, more) => fetch(`http://127.0.0.1:${port}/${path}`, more);
}
// Wasm with relaxed SIMD needs these versions.
const has = (command, needed) => { const [a, b] = (/\d+\.\d+/.exec(spawnSync(command, ["--version"], { encoding: "utf8" }).stdout ?? "")?.[0] ?? "0.0").split(".").map(Number), [c, d] = needed; return a > c || a === c && b >= d; };
const bun = process.env.BUN ?? "bun", deno = process.env.DENO ?? "deno";
const platforms = {
    "Node.js": () => program(process.execPath),
    Bun: has(bun, [1, 5]) && (() => program(bun)),
    Deno: has(deno, [2, 0]) && (() => program(deno, "run", "-A")),
    workerd: () => {
        const app = worker(bundle(folder, "worker.mjs"), { bindings: { ORIGIN }, additionalUnboundDurableObjects: ["Images", "Dying", "Dead"].map(className => ({ className, useSQLite: true })) });
        ends.push(() => app.dispose());
        return (path, more) => app.dispatchFetch("http://localhost/" + path, more);
    },
};
const all = "image/avif,image/webp,*/*", bytes = async response => Buffer.from(await response.arrayBuffer());

for (const [name, start] of Object.entries(platforms)) test(`pictures from ${name}`, { skip: start || process.env.ALL_PLATFORMS ? false : "not on this computer" }, async t => {
    assert(start, `${name} isn't here, or it's too old.`);
    const send = await start(), ask = (server, file, options = {}, headers = { Accept: all }, method = "GET") => send(`${server}/${file}?${new URLSearchParams({ n: name, options: JSON.stringify(options) })}`, { method, headers });
    await t.test("each browser gets its format, with the bytes of convert()", async () => {
        for (const [accept, type] of [[all, "avif"], ["image/webp,*/*", "webp"], ["*/*", "jpeg"]]) {
            // An object has the time for smaller files.
            const usual = { width: 640, accept, cpuMs: Infinity }, right = await convert(photo, name === "workerd" ? { ...usual, effort: "small" } : usual), answer = await ask("usual", "photo.jpg", { width: 640 }, { Accept: accept });
            assert.equal(answer.status, 200);
            assert.equal(answer.headers.get("Content-Type"), "image/" + type);
            assert.match(answer.headers.get("Vary"), /\bAccept\b/);
            assert.equal(answer.headers.get("X-Content-Type-Options"), "nosniff");
            assert.deepEqual(await bytes(answer), Buffer.from(right.data));
        }
    });
    await t.test("animations, and a source that is a function", async () => {
        for (const own of [false, true]) {
            const answer = await ask("usual", "film.gif", { width: 100, own }), { frames } = await metadata(await bytes(answer));
            assert.deepEqual([answer.status, frames], [200, 6]);
        }
        assert.equal((await ask("usual", "none", { own: "none" })).status, 404);
        // One frame of it is another picture with a name of its own in the cache, and takes so little time that it can stay here.
        for (const server of ["usual", "both"]) for (const frame of [0, 4]) {
            const before = await (await send("log")).json(), answer = await ask(server, "film.gif", { width: 48, frame }), shown = await bytes(answer), now = await (await send("log")).json();
            assert.deepEqual([answer.status, (await metadata(shown)).frames], [200, 1]);
            const right = await convert(film, { width: 48, accept: ["avif", "webp", "jpeg", "png"], ...server === "both" && !frame ? {} : { cpuMs: Infinity, ...name === "workerd" && { effort: "small" } }, frame });
            assert.deepEqual(shown, Buffer.from(right.data));
            if (server === "both") assert.deepEqual([now.light - before.light, now.heavy - before.heavy], frame ? [0, 1] : [1, 0]);
        }
    });
    await t.test("only light pictures stay here", async () => {
        const before = await (await send("log")).json();
        await ask("both", "small.jpg", { width: 64 });
        await ask("both", "photo.jpg", { width: 800 });
        const now = await (await send("log")).json();
        assert.deepEqual([now.light - before.light, now.heavy - before.heavy], [1, 1]);
    });
    await t.test("sizes from the address and the screen", async () => {
        const width = async (query, headers) => (await metadata(await bytes(await send(`here/photo.jpg?${query}&options=${encodeURIComponent(JSON.stringify({ widths: [100, 200, 400], dpr: "auto" }))}`, { headers })))).width;
        for (const [query, hint, right] of [["w=90", 1, 100], ["w=101", 1, 200], ["w=5000", 1, 400], ["", 1, 400], ["w=-1", 1, 400], ["w=x", 1, 400], ["w=100", "1.5", 200], ["w=100&dpr=3", 1, 300]]) assert.equal(await width(query, { Accept: all, "Sec-CH-DPR": String(hint) }), right, query);
        // The shape of a part stays for each width.
        for (const [query, options, right] of [["w=90", { width: 200, height: 100 }, [100, 50]], ["", { width: 200, height: 100 }, [200, 100]], ["", { height: 100 }, [400, 100]], ["w=200", { height: 100 }, [200, 50]], ["w=100&dpr=2", { width: 200, height: 100 }, [200, 100]]]) {
            const { width, height } = await metadata(await bytes(await send(`here/photo.jpg?${query}&options=${encodeURIComponent(JSON.stringify({ widths: [100, 200, 400], dpr: "auto", fit: "cover", position: { y: 0.2 }, ...options }))}`)));
            assert.deepEqual([width, height], right, query);
        }
        // Less quality is enough on a dense screen.
        const size = async options => (await bytes(await send(`here/photo.jpg?options=${encodeURIComponent(JSON.stringify(options))}`))).length;
        assert(await size({ width: 150, dpr: 2 }) < await size({ width: 300 }));
        const answer = await ask("here", "photo.jpg", { width: 100, dpr: "auto" });
        assert.deepEqual([answer.headers.get("Vary"), answer.headers.get("Accept-CH")].map(s => /Sec-CH-DPR/.test(s)), [true, true]);
        await bytes(answer);
    });
    await t.test("a browser that has the file gets 304, and HEAD no file", async () => {
        const first = await ask("usual", "small.jpg", { width: 50 }), tag = first.headers.get("ETag");
        await bytes(first);
        assert.match(tag, /^"\w+"$/);
        for (const known of [tag, `W/${tag}, "other"`]) assert.equal((await ask("usual", "small.jpg", { width: 50 }, { Accept: all, "If-None-Match": known })).status, 304);
        const other = await ask("usual", "small.jpg", { width: 50 }, { Accept: all, "If-None-Match": '"other"' });
        assert.equal(other.status, 200);
        await bytes(other);
        const head = await ask("usual", "small.jpg", { width: 50 }, { Accept: all }, "HEAD");
        assert.deepEqual([head.status, head.headers.get("ETag"), (await bytes(head)).length], [200, tag, 0]);
        assert.equal((await ask("usual", "small.jpg", {}, {}, "POST")).status, 405);
    });
    await t.test("the cache answers the second time, unless the source is private", async () => {
        for (const server of ["usual", "memory"]) for (const [file, more] of [["photo.jpg", 1], ["private.jpg", 2]]) {
            const before = got[file] ?? 0, width = server === "usual" ? 333 : 334;
            const [a, b] = [await bytes(await ask(server, file, { width })), (await new Promise(done => setTimeout(done, 100)), await bytes(await ask(server, file, { width })))];
            assert.deepEqual(a, b);
            assert.equal(got[file] - before, more, `${server} ${file}`);
        }
    });
    await t.test("files above 8 MiB, also if nobody says their size, and only with heavy", async () => {
        const right = await bytes(await ask("usual", "photo.jpg", { width: 210 }));
        for (const answer of await Promise.all(["heavy.jpg", "heavy-large.jpg", "heavy.jpg", "heavy-large.jpg", "photo.jpg"].map((file, i) => ask("usual", file, { width: 210, height: 1000 + i })))) {
            assert.equal(answer.headers.get("X-Kotsubu-Error"), null);
            assert.deepEqual(await bytes(answer), right);
        }
        const same = await ask("here", "heavy.jpg", { width: 210 });
        assert.deepEqual([same.headers.get("X-Kotsubu-Error"), (await bytes(same)).length], ["LIMIT_EXCEEDED", heavy.length]);
    });
    await t.test("a panorama only becomes at most half as wide, or stays as it is", async () => {
        assert.equal((await metadata(await bytes(await ask("usual", "panorama.jpg", { width: 5000 })))).width, 5000);
        for (const width of [5001, undefined]) {
            const same = await ask("usual", "panorama.jpg", { width });
            assert.deepEqual([same.headers.get("X-Kotsubu-Error"), await bytes(same)], ["LIMIT_EXCEEDED", files["panorama.jpg"][1]]);
        }
    });
    await t.test("what can't be converted comes as it is, and harmless", async () => {
        for (const [file, code] of [["broken.png", "DECODE_FAILED"], ["large.bmp", "LIMIT_EXCEEDED"], ["bad.svg", "DECODE_FAILED"]]) for (const again of [false, true]) {
            const answer = await ask("usual", file, { width: 70 });
            assert.deepEqual([answer.status, answer.headers.get("X-Kotsubu-Error"), answer.headers.get("Content-Type")], [200, code, files[file][0]], `${file} ${again}`);
            assert.match(answer.headers.get("Content-Security-Policy"), /sandbox/);
            assert.deepEqual(await bytes(answer), files[file][1]);
            await new Promise(done => setTimeout(done, 50));
        }
        const broken = await ask("broken", "small.jpg");
        assert.deepEqual([broken.headers.get("Cache-Control"), (await bytes(broken)).length], ["public, max-age=60", small.length]);
        const flaky = await ask("flaky", "small.jpg", { width: 60 });
        assert.deepEqual([flaky.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(flaky))).width], [null, 60]);
        for (const [file, status] of [["page.html", 415], ["nothing.jpg", 404]]) assert.equal((await ask("usual", file)).status, status);
        assert.equal(await (await ask("usual", "small.jpg", { width: -3 })).text(), "INVALID_OPTIONS");
    });
    if (name === "workerd") await t.test("an object that ends in the middle gets a second chance", async () => {
        // Each width is another picture, and so the first call of another one
        const widths = Array.from({ length: 20 }, (_, i) => 40 + i), kinds = { converted: 0, original: 0 };
        for (const width of widths) {
            const answer = await send(`Dying/photo.jpg?w=${width}`, { headers: { Accept: all } }), data = await bytes(answer);
            assert.equal(answer.status, 200);
            if (answer.headers.get("X-Kotsubu-Error")) kinds.original++; else { kinds.converted++; assert.equal((await metadata(data)).width, width); }
        }
        assert.deepEqual([kinds, await (await send("said")).json()], [{ converted: 20, original: 0 }, []]);
        const dead = await send("Dead/photo.jpg?w=500", { headers: { Accept: all } });
        assert.deepEqual([dead.status, dead.headers.get("X-Kotsubu-Error"), dead.headers.get("Cache-Control"), (await bytes(dead)).length], [200, "CODEC_ERROR", "public, max-age=60", photo.length]);
        assert.match((await (await send("said")).json()).join(), /^[^,]*no memory left[^,]*$/);
    });
    await t.test("many at once get the right ones", async () => {
        const widths = Array.from({ length: 24 }, (_, i) => 41 + 10 * (i % 12)), answers = await Promise.all(widths.map(width => ask("usual", "photo.jpg", { width }).then(bytes)));
        for (const [i, answer] of answers.entries()) assert.equal((await metadata(answer)).width, widths[i]);
    });
});

test("nothing of one platform is in the common part", () => {
    const seen = new Set, look = file => { if (seen.has(file)) return; seen.add(file); for (const [, name] of readFileSync(file, "utf8").matchAll(/(?:from|import)\s*\(?\s*"([^"]+)"/g)) { assert.match(name, /^\.\.?\//, `${file} imports ${name}`); look(join(dirname(file), name)); } };
    look(here("../src/serve.mjs"));
    const said = [...seen].map(file => readFileSync(file, "utf8").replace(/^\s*(?:\/\/|\*|\/\*).*$/gm, "")).join("\n");
    for (const word of [/cloudflare/i, /\bcaches\b/, /\benv\b/, /\bprocess\b/, /\bBuffer\b/, /waitUntil/, /\.cf\b/, /\bDeno\b/, /\bBun\b/, /\.wasm/]) assert.doesNotMatch(said, word);
    assert(seen.size >= 4);
});

test("the prices of light pictures are those of the C code", () => {
    const code = readFileSync(here("../native/format-choice.c"), "utf8"), [, table] = /prices\[\] = \{([^]+?)\n\};/.exec(code), own = readFileSync(here("../src/engine/light.mjs"), "utf8");
    const numbers = text => [...text.matchAll(/[\d.]+(?=f?\b)/g)].map(Number), rows = [...table.matchAll(/\{ (?:0x\w+|'R'), \{ ([^}]+) \}, \{ ([^}]+) \} \}/g)].map(([, a, b]) => [a, b].map(part => part.split(", ").map(parseFloat)));
    assert.equal(rows.length, 3);
    assert.deepEqual([...own.matchAll(/webp: \[([^\]]+)\], avif: \[([^\]]+)\]/g)].map(([, a, b]) => [numbers(a), numbers(b)]), rows);
});

test("light pictures", async () => {
    for (const [format, options] of [["jpeg", {}], ["png", {}], ["webp", {}], ["webp", { lossless: true }]]) {
        const make = (w, h) => sharp({ create: { width: w, height: h, channels: 4, background: "#8040c080" } })[format](options).toBuffer(), file = await make(300, 200);
        assert(light(file, { width: 100 }), format);
        // Without numbers, the result is as large as the source. So this finds its size.
        assert(!light(await make(1100, 1000), {}), format);
        assert(!light(file, { width: 100, lossless: true }));
        assert(!light(file.subarray(0, 12), { width: 100 }));
    }
    assert(!light(film, { width: 10 }));
});

test("somebody hears about a picture that stays as it is", async t => {
    const error = t.mock.method(console, "error", () => {}), ask = (server, file) => server(new Request("https://example.com/" + file), { source: ORIGIN + file });
    const image = await ask(serve({ convert }), "broken.png");
    assert.deepEqual([image.status, error.mock.callCount()], [200, 1]);
    assert.match(String(error.mock.calls[0].arguments[0]), /example\.com\/broken\.png/);
    assert.equal(error.mock.calls[0].arguments[1].code, "DECODE_FAILED");
    const own = [];
    await ask(serve({ convert, onError: (problem, request) => own.push([problem.code, request.url]) }), "huge.bmp");
    assert.deepEqual([own, error.mock.callCount()], [[["LIMIT_EXCEEDED", "https://example.com/huge.bmp"]], 1]);
    assert.throws(() => serve(), { code: "INVALID_OPTIONS" });
    await assert.rejects(serve({ convert })(new Request("https://example.com"), { source: 5 }), { code: "INVALID_OPTIONS" });
});

test("the same work only once", async () => {
    let count = 0, cancelled = 0;
    const work = kept(async body => { count++; await null; if (body === "bad") throw new Error("bad"); return { data: new Uint8Array(body.size ?? 1) }; }, { files: 2, bytes: 100, ms: 50 }), body = { size: 9, cancel: async () => { cancelled++; } };
    await Promise.all([work("a", body), work("a", body), work("a", body)]);
    assert.deepEqual([count, cancelled], [1, 2]);
    await new Promise(done => setTimeout(done, 70));
    await work("a", body);
    assert.equal(count, 2);
    await assert.rejects(work("b", "bad"));
    await assert.rejects(work("b", "bad"));
    assert.equal(count, 4);
    await work("c", { ...body, size: 101 });
    await work("c", { ...body, size: 101 });
    assert.equal(count, 6);
});

test("files above 8 MiB wait for each other, and nobody reads them before", async () => {
    const MiB = 1 << 20, log = [], ends = {}, pause = () => new Promise(done => setTimeout(done, 20));
    const body = (name, size) => {
        let left = size;
        return new ReadableStream({ pull(c) { if (left === size) log.push("reads " + name); if (!left) return c.close(); const n = Math.min(left, MiB); left -= n; c.enqueue(new Uint8Array(n)); }, cancel() { log.push("cancels " + name); } }, { highWaterMark: 0 });
    };
    const make = inLine((bytes, name) => { log.push(`makes ${name} with ${bytes.length / MiB}`); return new Promise((done, fail) => { ends[name] = { done, fail }; }); });
    const all = [["a", 9, 9], ["b", 9, 9], ["small", 2, 2], ["unknown", 10, 0], ["wrong", 9, 1], ["c", 9, 20]].map(([name, size, says]) => make(body(name, size * MiB), name, says * MiB).catch(error => error));
    await pause();
    // Those who haven't said that they are large only stop after 8 MiB.
    assert.deepEqual(log.splice(0).sort(), ["makes a with 9", "makes small with 2", "reads a", "reads small", "reads unknown", "reads wrong"]);
    ends.small.done("small");
    await pause();
    assert.deepEqual(log.splice(0), []);
    const broken = new Error("broken");
    ends.a.fail(broken);
    await pause();
    assert.deepEqual(log.splice(0), ["reads b", "makes b with 9"]);
    for (const [name, next, size] of [["b", "c", 9], ["c", "unknown", 10], ["unknown", "wrong", 9]]) {
        ends[name].done(name);
        await pause();
        assert.deepEqual(log.splice(0).filter(line => line.startsWith("makes")), [`makes ${next} with ${size}`]);
    }
    ends.wrong.done("wrong");
    assert.deepEqual(await Promise.all(all), [broken, "b", "small", "unknown", "wrong", "c"]);
    // The line is free again after a file that is too large, and after one that breaks off.
    await assert.rejects(make(body("huge", 33 * MiB), "huge", 33 * MiB), { code: "LIMIT_EXCEEDED" });
    await assert.rejects(make(new ReadableStream({ pull() { throw broken; } }), "cut", 9 * MiB), broken);
    const last = make(body("last", 9 * MiB), "last", 9 * MiB);
    await pause();
    ends.last.done("last");
    assert.equal(await last, "last");
});

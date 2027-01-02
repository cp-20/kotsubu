// The same server on every platform, and the same checks. Bun and Deno only if this computer has them, or from scripts/runtimes.sh, as in CI. Then they have to be there.
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { convert as convertGiven, metadata } from "kotsubu";
import { convertV4MiniflareOptions, Miniflare } from "miniflare";
import sharp from "sharp";
import { kept } from "../dist/engine/kept.mjs";
import { later } from "../dist/engine/later.mjs";
import { quiet } from "../dist/engine/quiet.mjs";
import { light } from "../dist/engine/light.mjs";
import { long } from "../dist/engine/long.mjs";
import { inLine } from "../dist/engine/line.mjs";
import { usual } from "../dist/engine/patience.mjs";
import { threads } from "../dist/nodejs.mjs";
import { memory, serve } from "../dist/serve.mjs";
import { bundle, compatibilityDate, worker } from "../scripts/workerd.mjs";
import { flatJpeg } from "./inputs.mjs";
import { avif, size } from "../native/test/readers/writers/avif.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven);

const here = name => fileURLToPath(new URL(name, import.meta.url)), folder = mkdtempSync(join(tmpdir(), "kotsubu-serve-"));
cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
cpSync(here("serve"), folder, { recursive: true });

const [W, H] = [1200, 900], noise = Buffer.alloc(3 * W * H, 0).map((_, i) => 128 + 100 * Math.sin(i / 997) + i * 7919 % 31);
const photo = await sharp(noise, { raw: { width: W, height: H, channels: 3 } }).jpeg({ quality: 92 }).toBuffer(), small = await sharp(photo).resize(300).jpeg().toBuffer();
const film = await sharp(Buffer.concat(Array.from({ length: 6 }, (_, n) => Buffer.alloc(3 * 200 * 150, 0).map((_, i) => (i + 9000 * n) % 251))), { raw: { width: 200, height: 900, channels: 3, pageHeight: 150 } }).gif({ delay: 100 }).toBuffer();
// The same photo with segments that nobody needs, 9 MB of them and fewer
const padded = count => Buffer.concat([photo.subarray(0, 2), ...Array(count).fill(Buffer.concat([Buffer.from([0xff, 0xef, 0xff, 0xff]), Buffer.alloc(65533, 7)])), photo.subarray(2)]), heavy = padded(144);
// One with more than 32 MiB, as some cameras make them
const huge = await sharp(Buffer.alloc(3 * 6000 * 4500, Buffer.alloc(1_000_003).map((_, i) => i * i % 251)), { raw: { width: 6000, height: 4500, channels: 3 } }).jpeg({ quality: 99 }).toBuffer();
// With a place in front, and a second photo behind it
const SECRET = "35.0116N-135.7681E", place = Buffer.concat([photo.subarray(0, 2), Buffer.from([0xff, 0xe1, 0, 8 + SECRET.length]), Buffer.from("Exif\0\0" + SECRET), photo.subarray(2), photo, Buffer.from(SECRET)]);
// As iPhones make them: the place is in a file with boxes.
const heic = Buffer.from(avif([{ type: "hvc1", data: Buffer.alloc(900, 5), properties: [size(40, 40)] }, { type: "Exif", data: Buffer.from(SECRET), hidden: true }]).toString("latin1").replaceAll("avif", "heic"), "latin1");
// Frames that take a while, in more than 1 MiB
const wall = Buffer.alloc(3 * (480 * 360 + 90 * 4000), 0).map((_, i) => 128 + 90 * Math.sin(i / 991) + i * 7919 % 31);
const recording = await sharp(Buffer.concat(Array.from({ length: 90 }, (_, n) => wall.subarray(3 * 4000 * n, 3 * (4000 * n + 480 * 360)))), { raw: { width: 480, height: 360 * 90, channels: 3, pageHeight: 360 } }).gif({ delay: 100, dither: 0, effort: 1 }).toBuffer();
const files = {
    "halting.gif": ["image/gif", recording],
    // With comments in front of its end, 7 MiB of them
    "recording.gif": ["image/gif", Buffer.concat([recording.subarray(0, -1), ...Array(28).fill(Buffer.concat([Buffer.from([0x21, 0xfe]), ...Array(1024).fill(Buffer.alloc(256, 255)), Buffer.from([0])])), recording.subarray(-1)])],
    // Their names don't say which one moves.
    "moving.webp": ["image/webp", Buffer.from((await convert(recording, { format: "webp", quality: 90, cpuMs: Infinity })).data)], "still.webp": ["image/webp", await sharp(noise, { raw: { width: W, height: H, channels: 3 } }).webp({ quality: 95 }).toBuffer()],
    "place.jpg": ["image/jpeg", place], "scan.tiff": ["image/tiff", Buffer.from("II*\0" + SECRET.repeat(9), "latin1")],
    "full.jpg": ["image/jpeg", padded(Math.round(((6.5 * 2 ** 20) - photo.length) / 65537))],
    "panorama.jpg": ["image/jpeg", flatJpeg(10000, 400, {})], "heavy.jpg": ["image/jpeg", heavy], "heavy-large.jpg": ["image/jpeg", heavy],
    "huge.jpg": ["image/jpeg", huge], "huge.webp": ["image/webp", huge],
    "phone.heic": ["image/heic", heic], "photo.jpg": ["image/jpeg", photo], "small.jpg": ["image/jpeg", small], "small-large.jpg": ["image/jpeg", small], "photo-large.jpg": ["image/jpeg", photo], "film.gif": ["image/gif", film], "broken.png": ["image/png", Buffer.from("\x89PNG\r\n\x1a\nno", "latin1")],
    "bad.svg": ["image/svg+xml", Buffer.from("<svg xmlns='http://www.w3.org/2000/svg'><script>alert(1)</script>")], "page.html": ["text/html", Buffer.from("<script>alert(1)</script>")],
    "large.bmp": ["image/bmp", Buffer.alloc(9 << 20, "BM")], "huge.bmp": ["image/bmp", Buffer.alloc(9 << 20, 1)], "private.jpg": ["image/jpeg", small, { "Cache-Control": "private, max-age=60" }],
};
// These only get their last tenth when a test says so, and then all at once.
const unfinished = [];
let halting = true;
const got = {}, origin = createServer((request, response) => {
    // The same picture has several addresses, so that no test gets one that another test has in the cache.
    const name = request.url.slice(1).replace(/\?for=.*/, ""), [type, data, more] = files[name] ?? [];
    got[name] = (got[name] ?? 0) + 1;
    if (!data) return response.writeHead(404).end();
    if (name.startsWith("halting")) {
        const most = Math.floor(0.9 * data.length);
        response.writeHead(200, { "Content-Type": type, "Content-Length": data.length }).write(data.subarray(0, most));
        const end = () => response.end(data.subarray(most));
        if (halting) unfinished.push(end); else end();
        return;
    }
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
    workerd: more => {
        const app = worker(bundle(folder, "worker.mjs"), { bindings: { ORIGIN }, additionalUnboundDurableObjects: ["Images", "Early", "Dying", "Dead", "Idle", "Named", "Tired", "Slow", "Stuck", "Late", "Never", "Quiet", "Often", "Broken", "Simple", "Mute"].map(className => ({ className, useSQLite: true })), ...more });
        ends.push(() => app.dispose());
        // Miniflare hands on the body of an answer that it then forgets, and the garbage collector ends such a body if nobody has read it yet. So this reads it at once.
        return async (path, more) => { const answer = await app.dispatchFetch("http://localhost/" + path, more); return new Response(answer.body && await answer.arrayBuffer(), { status: answer.status, headers: [...answer.headers] }); };
    },
};
const all = "image/avif,image/webp,*/*", bytes = async response => Buffer.from(await response.arrayBuffer());
/** For whole files: if they differ, deepEqual() needs gigabytes to say where. */
const alike = (a, b, what) => assert(a.equals(b), `${what ?? "the bytes differ"}: ${a.length} and ${b.length}`);
/** One Worker for the pictures, and another one that only has a binding for its objects */
test("large animations have objects of their own in another Worker, too", async () => {
    const { root, modules } = bundle(folder, "worker.mjs"), same = { compatibilityDate, modulesRoot: root, modules, bindings: { ORIGIN } };
    const both = new Miniflare(convertV4MiniflareOptions({ workers: [
        { ...same, name: "shop", durableObjects: { PICTURES: { className: "Named", scriptName: "pictures", useSQLite: true } } },
        { ...same, name: "pictures", additionalUnboundDurableObjects: [{ className: "Named", useSQLite: true }] },
    ] }));
    try {
        for (const file of ["recording.gif", "moving.webp", "photo.jpg", "still.webp"]) {
            const answer = await both.dispatchFetch(`http://localhost/Elsewhere/${file}?w=50`, { headers: { Accept: all } });
            assert.deepEqual([answer.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(answer))).width], [null, 50]);
        }
        const places = await (await (await both.getWorker("pictures")).fetch("http://localhost/places")).json();
        assert.deepEqual(places.map(place => place.slice(0, 2)), [["recording.gif", "animations "], ["moving.webp", "animations "], ["photo.jpg", ""], ["still.webp", ""]]);
        assert.deepEqual(await (await both.dispatchFetch("http://localhost/places")).json(), []);
    } finally { await both.dispose(); }
});
/** The first answer with another ETag */
async function changed(look, tag) {
    for (let i = 0; i < 200; i++) {
        const answer = await look();
        if (answer.headers.get("ETag") !== tag) return answer;
        await bytes(answer);
        await new Promise(done => setTimeout(done, 100));
    }
    assert.fail("Nothing has changed after 20 s.");
}

for (const [name, start] of Object.entries(platforms)) test(`pictures from ${name}`, { skip: start || process.env.ALL_PLATFORMS ? false : "not on this computer" }, async t => {
    assert(start, `${name} isn't here, or it's too old.`);
    const send = await start(), ask = (server, file, options = {}, headers = { Accept: all }, method = "GET") => send(`${server}/${file}?${new URLSearchParams({ n: name, options: JSON.stringify(options) })}`, { method, headers });
    /** What was made in which order, when nobody waits for second files any more. Those of the tests before can come seconds later. */
    const settled = async () => {
        for (let i = 0; i < 300; i++) {
            const { late, order } = await (await send("log")).json();
            if (!late) return order;
            await new Promise(done => setTimeout(done, 100));
        }
        assert.fail("Second files are still missing after 30 s.");
    };
    await t.test("each browser gets its format, with the bytes of convert()", async () => {
        for (const [accept, type] of [[all, "avif"], ["image/webp,*/*", "webp"], ["*/*", "jpeg"]]) {
            // Only the search for a small AVIF file takes long, so that one comes later.
            const right = await convert(photo, { width: 640, accept, cpuMs: Infinity, effort: type === "avif" ? "balanced" : "small" }), answer = await ask("usual", "photo.jpg", { width: 640 }, { Accept: accept });
            assert.equal(answer.status, 200);
            assert.equal(answer.headers.get("Content-Type"), "image/" + type);
            assert.match(answer.headers.get("Vary"), /\bAccept\b/);
            assert.equal(answer.headers.get("X-Content-Type-Options"), "nosniff");
            alike(await bytes(answer), Buffer.from(right.data));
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
            const right = await convert(film, { width: 48, accept: ["avif", "webp", "jpeg", "png"], ...server === "both" && !frame ? {} : { cpuMs: Infinity }, frame });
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
        const still = { width: 50, effort: "balanced" };
        const first = await ask("usual", "small.jpg", still), tag = first.headers.get("ETag");
        await bytes(first);
        assert.match(tag, /^"\w+"$/);
        for (const known of [tag, `W/${tag}, "other"`]) assert.equal((await ask("usual", "small.jpg", still, { Accept: all, "If-None-Match": known })).status, 304);
        const other = await ask("usual", "small.jpg", still, { Accept: all, "If-None-Match": '"other"' });
        assert.equal(other.status, 200);
        await bytes(other);
        const head = await ask("usual", "small.jpg", still, { Accept: all }, "HEAD");
        assert.deepEqual([head.status, head.headers.get("ETag"), (await bytes(head)).length], [200, tag, 0]);
        assert.equal((await ask("usual", "small.jpg", {}, {}, "POST")).status, 405);
    });
    await t.test("the cache answers the second time, unless the source is private", async () => {
        for (const server of ["usual", "memory"]) for (const [file, more] of [["photo.jpg", 1], ["private.jpg", 2]]) {
            const before = got[file] ?? 0, width = server === "usual" ? 333 : 334;
            const [a, b] = [await bytes(await ask(server, file, { width, effort: "balanced" })), (await new Promise(done => setTimeout(done, 100)), await bytes(await ask(server, file, { width, effort: "balanced" })))];
            alike(a, b);
            assert.equal(got[file] - before, more, `${server} ${file}`);
        }
    });
    await t.test("the first visitor gets a file soon, and all later ones a smaller one", async () => {
        const before = got["photo.jpg"] ?? 0, options = { width: 500 }, look = more => ask("usual", "photo.jpg", options, { Accept: all, ...more });
        const usual = { width: 500, accept: all }, [first, second] = await Promise.all([{ cpuMs: Infinity }, { effort: "small", cpuMs: 2000 }].map(async more => Buffer.from((await convert(photo, { ...usual, ...more })).data)));
        assert(second.length < first.length);
        const old = await look(), tag = old.headers.get("ETag");
        alike(await bytes(old), first);
        // Another visitor in between is no reason to do it twice.
        const now = await changed(look, tag), newer = now.headers.get("ETag");
        alike(await bytes(now), second);
        for (const header of ["Content-Type", "Cache-Control", "Vary", "X-Content-Type-Options"]) assert.equal(now.headers.get(header), old.headers.get(header), header);
        // A browser with the first file gets the new one, and not that nothing has changed.
        const again = await look({ "If-None-Match": tag });
        assert.deepEqual([again.status, again.headers.get("ETag")], [200, newer]);
        alike(await bytes(again), second);
        assert.equal((await look({ "If-None-Match": newer })).status, 304);
        // On Cloudflare, a file only gets into the cache once, and the object has the answer until then.
        if (name !== "workerd") assert.equal(got["photo.jpg"] - before, 1, "the source is only read once");
    });
    await t.test("the second file has the same part of the picture", async () => {
        const seen = new Set;
        for (const y of [0, 1]) {
            const options = { width: 480, height: 160, fit: "cover", position: { y } }, look = more => ask("usual", "photo.jpg", options, { Accept: all, ...more }), old = await look(), tag = old.headers.get("ETag");
            alike(await bytes(old), Buffer.from((await convert(photo, { ...options, accept: all, cpuMs: Infinity })).data), `the first one at ${y}`);
            const now = await changed(look, tag), file = await bytes(now), { width, height } = await metadata(file);
            assert.deepEqual([width, height], [480, 160]);
            alike(file, Buffer.from((await convert(photo, { ...options, accept: all, effort: "small", cpuMs: 2000 })).data), `the second one at ${y}`);
            seen.add(now.headers.get("ETag"));
        }
        assert.equal(seen.size, 2);
    });
    await t.test("nothing converts HEIC files, and nobody gets to know their place", async () => {
        assert(heic.includes(SECRET));
        for (const server of ["both", "usual"]) {
            const answer = await ask(server, "phone.heic", { width: 20 }), data = await bytes(answer);
            assert.deepEqual([answer.status, answer.headers.get("Content-Type"), answer.headers.get("X-Kotsubu-Error"), data.length, data.includes(SECRET)], [200, "image/heic", "UNSUPPORTED_FORMAT", heic.length, false]);
        }
    });
    await t.test("no second file if somebody has set the effort, or nobody needs it", async () => {
        const order = async () => (await (await send("log")).json()).order.length, before = (await settled()).length;
        // Larger with effort "small"? Then it isn't the answer. WebP files and animations are small at once.
        const asked = [["photo.jpg", { width: 510, effort: "balanced" }], ["photo.jpg", { width: 510, effort: "small" }], ["photo.jpg", { width: 510, format: "webp" }], ["film.gif", { width: 110 }], ["private.jpg", { width: 110 }]];
        const tags = [];
        for (const [file, options] of asked) { const answer = await ask("usual", file, options); tags.push(answer.headers.get("ETag")); await bytes(answer); }
        await new Promise(done => setTimeout(done, 1500));
        assert.equal(await order() - before, asked.length);
        for (const [i, [file, options]] of asked.entries()) { const answer = await ask("usual", file, options); assert.equal(answer.headers.get("ETag"), tags[i]); await bytes(answer); }
    });
    await t.test("visitors come before second files", async () => {
        const order = async () => (await (await send("log")).json()).order, before = (await settled()).length, widths = Array.from({ length: 8 }, (_, i) => 601 + i);
        await Promise.all(widths.map(async width => bytes(await ask("usual", "photo.jpg", { width }))));
        let now;
        for (let i = 0; i < 300 && (now = (await order()).slice(before)).length < 16; i++) await new Promise(done => setTimeout(done, 100));
        assert.deepEqual([now.length, now.slice(0, 7).every(what => what === "first")], [16, true], now.join());
    });
    await t.test("files above 8 MiB, also if nobody says their size, and only with heavy", async () => {
        const right = await bytes(await ask("usual", "photo.jpg", { width: 210 }));
        for (const answer of await Promise.all(["heavy.jpg", "heavy-large.jpg", "heavy.jpg", "heavy-large.jpg", "photo.jpg"].map((file, i) => ask("usual", file, { width: 210, height: 1000 + i })))) {
            assert.equal(answer.headers.get("X-Kotsubu-Error"), null);
            alike(await bytes(answer), right);
        }
        const same = await ask("here", "heavy.jpg", { width: 210 });
        assert.equal(same.headers.get("X-Kotsubu-Error"), "LIMIT_EXCEEDED");
        // Without the 9 MB that nobody needs
        alike(await bytes(same), photo);
    });
    await t.test("files above maxBytes stay as they are, also if nobody says their size", async () => {
        assert(small.length < 1e5 && photo.length > 1e5);
        for (const [file, code] of [["small.jpg", null], ["small-large.jpg", null], ["photo.jpg", "LIMIT_EXCEEDED"], ["photo-large.jpg", "LIMIT_EXCEEDED"]]) {
            const answer = await ask("limited", file, { width: 90 }), data = await bytes(answer);
            assert.deepEqual([answer.status, answer.headers.get("X-Kotsubu-Error")], [200, code], file);
            if (code) alike(data, photo); else assert.equal((await metadata(data)).width, 90);
        }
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
    if (name === "workerd") await t.test("JPEG files can have more than 32 MiB, also several at the same time", async () => {
        const all = await Promise.all([211, 212, 213, 214, 215, 216].map(width => ask("usual", "huge.jpg", { width })));
        for (const [i, answer] of all.entries()) assert.deepEqual([answer.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(answer))).width], [null, 211 + i]);
        // By its name, nobody would expect one.
        const same = await ask("usual", "huge.webp", { width: 211 });
        assert.deepEqual([same.headers.get("X-Kotsubu-Error"), (await bytes(same)).length], ["LIMIT_EXCEEDED", huge.length]);
    });
    // They take so long that others wait too long for the object, and then Cloudflare ends it. workerd never does that, and a busy computer makes its clock late. So this asks who begins early.
    if (name === "workerd") await t.test("an object doesn't begin with GIF files that are still on their way", async () => {
        const begins = []; for (const file of [recording, huge]) begins.push(await (await send("begins", { method: "POST", body: file.subarray(0, 4096) })).json());
        assert.deepEqual(begins, [false, true], "GIF, JPEG");
        assert(recording.length > 1.2 * 2 ** 20, `${recording.length}`);
        const answers = [];
        for (let i = 0; i < 4; i++) {
            answers.push(ask("usual", "halting.gif", { width: 300 + i }));
            while (unfinished.length <= i) await new Promise(done => setTimeout(done, 20));
        }
        // An object that starts slowly makes the Worker ask for the same file again, also later.
        halting = false;
        for (const end of unfinished) end();
        for (const [i, answer] of (await Promise.all(answers)).entries()) assert.deepEqual([answer.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(answer))).width], [null, 300 + i]);
    });
    // On Cloudflare, each object mostly has a thread of its own. Here, all 20 of them share one, which would have 128 MB there.
    if (name === "workerd") await t.test("10 recordings and 20 photos at once fit into one thread", async () => {
        const answers = await Promise.all(Array.from({ length: 30 }, (_, i) => send(`Named/${i % 3 ? "full.jpg" : "recording.gif"}?w=${320 + i}`, { headers: { Accept: all } })));
        for (const [i, answer] of answers.entries()) assert.deepEqual([answer.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(answer))).width], [null, 320 + i]);
        const most = await (await send("most")).json(), used = new Set((await (await send("places")).json()).map(place => place[2])).size;
        t.diagnostic(`${used} objects, ${JSON.stringify(most)}`);
        // More than one of them alone may read, or this says nothing about all of them.
        assert(used > 10 && most.together > 16 * 2 ** 20 && most.wasm > 0, JSON.stringify(most));
        assert(most.all < 128e6, JSON.stringify(most));
    });
    if (name === "workerd") await t.test("large animations have objects of their own, and everything else has the others", async () => {
        const names = ["recording.gif", "film.gif", "photo.jpg", "moving.webp", "still.webp"];
        for (const width of [30, 31, 32, 33]) {
            const answers = names.map(file => send(`Named/${file}?w=${width}`, { headers: { Accept: all } }));
            for (const answer of await Promise.all(answers)) assert.deepEqual([answer.headers.get("X-Kotsubu-Error"), (await metadata(await bytes(answer))).width], [null, width]);
        }
        const places = await (await send("places")).json(), of = group => new Set(places.filter(place => place[1] === group).map(place => place[0]));
        assert.deepEqual([[...of("animations ")].sort(), [...of("")].sort()], [["moving.webp", "recording.gif"], ["film.gif", "photo.jpg", "still.webp"]]);
        // The same picture always goes to the same object, and not all of them to one.
        assert.equal(places.length, 4 * names.length);
        assert(new Set(places.filter(place => place[1]).map(place => place[2])).size > 2);
        // Whoever chooses their number gets just these.
        for (const width of [30, 31]) await bytes(await send(`Chosen/recording.gif?w=${width}`, { headers: { Accept: all } }));
        assert.deepEqual((await (await send("places")).json()).map(place => place[1]), ["", ""]);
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
        // Without the second file, the first one stays, and nobody hears about it.
        const ask = () => send("Tired/photo.jpg?w=480", { headers: { Accept: all } }), first = await bytes(await ask());
        for (let i = 0; i < 5; i++) { await new Promise(done => setTimeout(done, 100)); const answer = await ask(); assert.equal(answer.headers.get("X-Kotsubu-Error"), null); alike(await bytes(answer), first); }
        assert.deepEqual(await (await send("said")).json(), []);
        const dead = await send("Dead/photo.jpg?w=490", { headers: { Accept: all } });
        assert.deepEqual([dead.status, dead.headers.get("X-Kotsubu-Error"), dead.headers.get("Cache-Control"), (await bytes(dead)).length], [200, "CODEC_ERROR", "public, max-age=60", photo.length]);
        assert.match((await (await send("said")).json()).join(), /^[^,]*no memory left[^,]*$/);
    });
    await t.test("originals don't tell where a photo was taken", async () => {
        const check = async answer => { const data = await bytes(answer); assert.deepEqual([answer.status, answer.headers.get("Content-Type"), !!answer.headers.get("X-Kotsubu-Error"), data.includes(SECRET)], [200, "image/jpeg", true, false]); alike(data, photo); };
        for (const server of ["broken", "limited"]) await check(await ask(server, "place.jpg", { width: 77 }));
        assert.equal((await ask("broken", "scan.tiff")).status, 415);
        // Who wants to keep it only has to say so.
        const kept = await ask("whole", "place.jpg", { width: 77 });
        alike(await bytes(kept), place);
        assert.equal((await ask("whole", "scan.tiff")).status, 200);
        if (name !== "workerd") return;
        for (const kind of ["Dead", "Mute", "Simple"]) await check(await send(`${kind}/place.jpg?w=78`, { headers: { Accept: all } }));
        assert.equal(await (await send("stripped")).json(), 1);
        await (await send("said")).json();
    });
    if (name === "workerd") await t.test("nobody waits long for an object that is slow or stuck", async () => {
        const headers = { headers: { Accept: all } }, began = Date.now(), firsts = await Promise.all(["Slow", "Stuck"].map(name => send(`${name}/photo.jpg?w=470`, headers)));
        for (const first of firsts) { assert.deepEqual([first.status, first.headers.get("X-Kotsubu-Error"), first.headers.get("Cache-Control"), first.headers.get("Content-Type")], [200, "TOO_SLOW", "public, max-age=60", "image/jpeg"]); alike(await bytes(first), photo); }
        assert(Date.now() - began < 1750, `${Date.now() - began} ms`);
        // The next one doesn't wait at all.
        const again = Date.now(), next = await send("Stuck/photo.jpg?w=470", headers);
        alike(await bytes(next), photo);
        assert(Date.now() - again < 500);
        let later;
        for (let left = 40; left; left--) { later = await send("Slow/photo.jpg?w=470", headers); const data = await bytes(later); if (!later.headers.get("X-Kotsubu-Error")) { assert.deepEqual([(await metadata(data)).width, later.headers.get("Content-Type")], [470, "image/avif"]); break; } await new Promise(done => setTimeout(done, 100)); }
        assert.equal(later.headers.get("X-Kotsubu-Error"), null);
        assert.match((await (await send("said")).json()).join(), /^(?:[^,]*more than 1000 ms[^,]*,?){2}$/);
    });
    if (name === "workerd") await t.test("an object hears of a picture before its source is there, if it may have to start", async () => {
        const look = async (file, width) => { const answer = await send(`Early/${file}?w=${width}`, { headers: { Accept: all } }), data = await bytes(answer); assert.deepEqual([answer.status, answer.headers.get("X-Kotsubu-Error")], [200, null]); return data; };
        const right = await convert(photo, { width: 431, accept: all, cpuMs: Infinity });
        alike(await look("photo.jpg", 431), Buffer.from(right.data));
        assert.deepEqual(await (await send("soon")).json(), ["soon", "convert"]);
        // Each of the four objects hears of it until it has answered for the first time.
        for (let width = 432; width < 448; width++) await look("photo.jpg", width);
        const then = (await (await send("soon")).json()).filter(what => what === "soon");
        assert(then.length > 0 && then.length <= 3, String(then.length));
        assert.deepEqual(await (await send("alone")).json(), []);
    });
    if (name === "workerd") await t.test("another object makes the picture if the first one doesn't start", async () => {
        const look = async (path, width) => {
            const began = Date.now(), answer = await send(path, { headers: { Accept: all } }), data = await bytes(answer), ms = Date.now() - began;
            assert.deepEqual([answer.status, answer.headers.get("X-Kotsubu-Error"), (await metadata(data)).width], [200, null, width]);
            return { ms };
        };
        const events = async () => { const all = await (await send("events")).json(), by = {}; for (const [object, what] of all) (by[object] ??= []).push(what); return Object.values(by).map(list => list.sort().join()).sort(); };
        const made = "disposed,made,wanted";
        await events();
        // It makes the picture once, and the one that comes too late does nothing. This one starts while the other one is done for long.
        const late = await look("Late/photo.jpg?w=471", 471);
        assert(late.ms > 650 && late.ms < 2900, `${late.ms} ms`);
        await new Promise(done => setTimeout(done, 2600));
        const both = await events();
        assert.equal(both.length, 2);
        assert(both.includes(made), both.join(" "));
        assert(both.some(list => /^disposed,nothing(,not wanted)?$/.test(list)), both.join(" "));
        const never = await look("Never/photo.jpg?w=472", 472);
        assert(never.ms > 650 && never.ms < 2900, `${never.ms} ms`);
        assert.deepEqual(await events(), [made]);
        // One that has started has the picture, also if it takes long.
        const quiet = await look("Quiet/photo.jpg?w=473", 473);
        assert(quiet.ms > 1450, `${quiet.ms} ms`);
        assert.deepEqual(await events(), [made]);
        // Those that fail before they start get no second call, so the last of the four makes the picture.
        const broken = await look("Broken/photo.jpg?w=474", 474);
        assert(broken.ms < 700, `${broken.ms} ms`);
        assert.deepEqual(await events(), [made]);
        // Nobody watches an object that has answered just before.
        for (let width = 601; width < 613; width++) await look(`Often/photo.jpg?w=${width}`, width);
        const often = (await (await send("events")).json()).map(([, what]) => what), times = what => often.filter(one => one === what).length;
        assert.equal(times("made"), 12);
        assert(times("wanted") > 0 && times("wanted") <= 4, often.join());
        assert.deepEqual(await (await send("said")).json(), []);
        assert.deepEqual(await (await send("alone")).json(), []);
    });
    await t.test("many at once get the right ones", async () => {
        const widths = Array.from({ length: 24 }, (_, i) => 41 + 10 * (i % 12)), answers = await Promise.all(widths.map(width => ask("usual", "photo.jpg", { width }).then(bytes)));
        for (const [i, answer] of answers.entries()) assert.equal((await metadata(answer)).width, widths[i]);
    });
});

test("the log of a Worker has no errors that somebody has seen already", async () => {
    // As with a compatibility date before 2026-03-03. Later ones only report what nobody has seen in the end.
    const send = platforms.workerd({ compatibilityFlags: ["no_unhandled_rejection_after_microtask_checkpoint"] });
    for (const server of ["broken", "flaky"]) for (const width of [61, 62]) await bytes(await send(`${server}/small.jpg?${new URLSearchParams({ options: JSON.stringify({ width }) })}`, { headers: { Accept: all } }));
    assert.deepEqual(await (await send("alone")).json(), []);
});

test("all objects of a thread on Cloudflare together have at most 24 MiB of sources for second files", async () => {
    // Another program, where no sources of other tests are left
    const send = platforms.workerd(), answers = await Promise.all(Array.from({ length: 8 }, (_, i) => send(`Idle/full.jpg?w=${100 + i}`, { headers: { Accept: all } })));
    for (const answer of answers) { assert.equal(answer.headers.get("X-Kotsubu-Error"), null); await bytes(answer); }
    await new Promise(done => setTimeout(done, 300));
    assert.equal(await (await send("held")).json(), 3, "three of 6.5 MiB fit, whichever objects have them");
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

test("maxBytes", async () => {
    const jobs = [], said = [], heavy = async ({ body, size }) => { jobs.push([body instanceof Uint8Array, size, body.buffer?.byteLength]); return { data: new Uint8Array(3), contentType: "image/webp" }; };
    const ask = async (maxBytes, source, more) => (await serve({ heavy, maxBytes, onError: error => said.push(error.code), ...more })(new Request("https://example.com/a"), { source })).headers.get("X-Kotsubu-Error");
    const n = photo.length, headers = { "Content-Type": "image/jpeg" }, limit = "LIMIT_EXCEEDED";
    // With the size, without it, and with that of the compressed bytes, which fetch() has taken apart already
    const known = ORIGIN + "photo.jpg", unknown = ORIGIN + "photo-large.jpg", packed = () => new Response(photo, { headers: { ...headers, "Content-Length": 10, "Content-Encoding": "gzip" } });
    for (const source of [known, unknown, packed]) assert.deepEqual([await ask(n - 1, source), await ask(n, source)], [limit, null]);
    // Only who doesn't know the size reads the file here, and no more memory than that goes along.
    assert.deepEqual([jobs.splice(0), said.splice(0)], [[[false, n, undefined], [true, n, n], [true, n, n]], []]);
    // Without it, and with more than there is, the usual limit stays, and somebody hears about that one.
    for (const maxBytes of [undefined, 1e9]) assert.deepEqual([await ask(maxBytes, unknown), await ask(maxBytes, ORIGIN + "huge.bmp", { heavy: undefined, convert: heavy })], [null, limit]);
    assert.deepEqual([jobs.splice(0), said.splice(0)], [[[false, 0, undefined], [false, 0, undefined]], [limit, limit]]);
    // Nobody tries it again while the cache knows it.
    const cache = memory(), before = got["photo-large.jpg"];
    for (let i = 0; i < 2; i++) assert.equal(await ask(n - 1, unknown, { cache }), limit);
    assert.deepEqual([got["photo-large.jpg"] - before, jobs, said], [3, [], []]);
    for (const wrong of [0, -1, NaN, "a", null]) assert.throws(() => serve({ convert, maxBytes: wrong }), { code: "INVALID_OPTIONS" });
});

test("a visitor waits for a conversion about as long as the original takes, and the next one gets the result", async t => {
    for (const [bytes, ms] of [[0, 2000], [1e5, 1000], [1e6, 1000], [4e6, 3200], [3e7, 8000]]) assert.equal(usual(bytes), ms);
    const made = { data: new Uint8Array(3).fill(5), contentType: "image/webp" }, wait = ms => new Promise(done => setTimeout(done, ms)), address = ORIGIN + "photo.jpg", LATE = "TOO_SLOW";
    /** A server whose conversions end when the test says so */
    function slow({ type = "image/jpeg", accept = "image/webp", source, serve: more, ...options } = {}) {
        const jobs = [], said = [], works = [], heavy = () => new Promise((resolve, reject) => jobs.push({ resolve, reject })), images = serve({ heavy, cache: memory(), after: work => works.push(work), onError: error => said.push(error.code ?? error.message), ...more });
        let asked = 0;
        const from = source ?? (() => { asked++; return new Response(photo, { headers: { "Content-Type": type, "Content-Length": photo.length, "Cache-Control": "public, max-age=999" } }); });
        return { jobs, said, works, count: () => asked, ask: async () => { const answer = await images(new Request("https://example.com/a", { headers: { Accept: accept } }), { source: from, patience: 30, ...options }); return { code: answer.headers.get("X-Kotsubu-Error"), life: answer.headers.get("Cache-Control"), type: answer.headers.get("Content-Type"), data: await bytes(answer) }; } };
    }
    const asIs = { code: LATE, life: "public, max-age=60", type: "image/jpeg", data: photo }, done = { code: null, life: "public, max-age=999", type: "image/webp", data: Buffer.from(made.data) };
    const same = (a, b) => { alike(a.data, b.data); assert.deepEqual({ ...a, data: 0 }, { ...b, data: 0 }); };
    await t.test("the first one gets the original, the second one the result", async () => {
        const { ask, jobs, said, works, count } = slow();
        same(await ask(), asIs);
        // Until then, nobody waits again, and nobody converts it twice.
        same(await ask(), asIs);
        assert.deepEqual([jobs.length, said, count()], [1, [LATE], 3]);
        jobs[0].resolve(made);
        await Promise.all(works);
        same(await ask(), done);
        assert.deepEqual([jobs.length, said], [1, [LATE]]);
    });
    await t.test("a result in time changes nothing", async () => {
        const { ask, jobs, said, count } = slow({ patience: 5000 }), answer = ask();
        await wait(40);
        jobs[0].resolve(made);
        same(await answer, done);
        assert.deepEqual([said, count()], [[], 1]);
    });
    await t.test("the smaller file comes after that, too", async () => {
        const { ask, jobs, works } = slow();
        same(await ask(), asIs);
        jobs[0].resolve({ ...made, held: true, improve: async () => ({ ...made, data: new Uint8Array(2) }) });
        await Promise.all(works);
        assert.equal((await ask()).data.length, 2);
    });
    await t.test("somebody hears of a failure after that", async () => {
        const { ask, jobs, said, works } = slow();
        same(await ask(), asIs);
        jobs[0].reject(Object.assign(new Error("broken"), { code: "DECODE_FAILED" }));
        await Promise.all(works);
        same(await ask(), { ...asIs, code: "DECODE_FAILED", life: "public, max-age=999" });
        assert.deepEqual([said, jobs.length], [[LATE, "DECODE_FAILED"], 1]);
    });
    await t.test("who can't show the original waits, and so does who would get another picture", async () => {
        for (const options of [{ type: "image/heic" }, { type: "image/tiff" }, { type: "image/avif" }, { type: "image/webp", accept: "image/avif" }, { type: "text/plain" }, { fit: "cover", width: 9, height: 9, patience: "auto" }, { frame: 0, patience: "auto" }, { patience: undefined }, { patience: Infinity }, { serve: { cache: undefined } }, { cacheControl: "private" }]) {
            const { ask, jobs, said } = slow(options), answer = ask();
            await wait("patience" in options ? 1100 : 60);
            jobs[0].resolve(made);
            const { code, data } = await answer;
            assert.deepEqual([code, data.length, said], [null, 3, []], JSON.stringify(options));
        }
        assert.equal((await slow({ fit: "cover", width: 9, height: 9 }).ask()).code, LATE, "a number also counts for these");
        for (const type of ["image/png", "image/gif", "image/webp", "image/svg+xml"]) assert.equal((await slow({ type }).ask()).code, LATE, type);
        for (const [type, format, code] of [["image/webp", "webp", LATE], ["image/jpeg", "webp", LATE]]) assert.equal((await slow({ type, format, accept: undefined }).ask()).code, code);
    });
    await t.test("the result also counts if it's sooner there than the original, or if there is none any more", async () => {
        for (const second of [() => wait(3000).then(() => new Response(photo)), () => new Response(null, { status: 503 }), () => { throw new Error("gone"); }]) {
            let first = true;
            const source = () => first ? (first = false, new Response(photo, { headers: { "Content-Type": "image/jpeg", "Content-Length": photo.length, "Cache-Control": "public, max-age=999" } })) : second(), { ask, jobs, said } = slow({ source }), answer = ask();
            await wait(80);
            jobs[0].resolve(made);
            same(await answer, done);
            assert.deepEqual(said, []);
        }
    });
    await t.test("nobody asks for bytes that are here already", async () => {
        let asked = 0;
        const source = () => { asked++; return new Response(photo, { headers: { "Content-Type": "image/jpeg" } }); }, { ask } = slow({ source, serve: { maxBytes: 1e6 } });
        alike((await ask()).data, photo);
        assert.equal(asked, 1);
    });
    for (const patience of [-1, NaN, "a", null]) await assert.rejects(serve({ convert })(new Request("https://example.com"), { source: address, patience }), { code: "INVALID_OPTIONS" });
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

test("a second file only where it helps, and never in the way", async () => {
    const answer = async (server, more) => { const found = await server(new Request("https://example.com/a", { headers: more }), { source: () => new Response(small, { headers: { "Content-Length": small.length, "Content-Type": "image/jpeg" } }), ...more }); return [found.headers.get("ETag"), new TextDecoder().decode(await found.arrayBuffer())]; };
    const made = (text, more) => ({ data: new TextEncoder().encode(text), contentType: "image/avif", tag: text, ...more }), work = [], after = one => { work.push(one); };
    const all = async () => { for (let one; one = work.shift();) await one; };
    for (const [second, right] of [[async () => made("new"), "new"], [async () => {}, "old"], [async () => { throw new Error("no memory left"); }, "old"], [undefined, "old"]]) {
        // With `held`, the cache gets one file, and only from the one who waits for the second.
        for (const held of [false, true]) {
            const cache = memory(), puts = [], server = serve({ heavy: async ({ improve }) => (assert.equal(improve, true), made("old", { improve: second, held: held && !!second })), cache: { match: cache.match, put: (key, one) => (puts.push(one.headers.get("ETag")), cache.put(key, one)) }, after });
            assert.deepEqual(await answer(server), ['"old"', "old"]);
            await all();
            assert.deepEqual(await answer(server), [`"${right}"`, right]);
            assert.deepEqual(puts, [...held && second ? [] : ['"old"'], ...right === "new" || held && second ? [`"${right}"`] : []]);
        }
    }
    const puts = [];
    await answer(serve({ heavy: async () => made("old", { held: true }), cache: { match() {}, put: key => puts.push(key) }, after }));
    await all();
    assert.deepEqual(puts, [], "somebody else waits for the second one");
    // Nobody could see another file for these.
    let asked = 0;
    for (const [cache, more] of [[memory(), { cacheControl: "private, max-age=60" }], [memory(), { cacheControl: "no-store" }], [undefined, {}]]) await answer(serve({ heavy: async ({ improve }) => { asked++; assert.equal(improve, false); return made("old"); }, cache, after }), more);
    await all();
    assert.equal(asked, 3);
    // A cache that is broken harms nobody if the answer doesn't wait for it.
    assert.deepEqual(await answer(serve({ heavy: async () => made("old"), cache: { match() {}, put: async () => { throw new Error("full"); } }, after })), ['"old"', "old"]);
    await all();
});

test("ten minutes later, a smaller file takes the place of one that wasn't finished, and nobody waits for it", { timeout: 20_000 }, async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const minutes = n => t.mock.timers.tick(n * 60_000), made = (text, more) => ({ data: new TextEncoder().encode(text), contentType: "image/avif", tag: text, ...more });
    for (const [what, right, most] of [["new", "new", 1], ["larger than that", "older", 1], [undefined, "older", 2], [new Error("no memory left"), "older", 2]]) {
        const late = [], work = [], said = [], shared = [], cache = memory(), share = (key, one) => { shared.push([one.headers.get("ETag"), one.headers.has("X-Kotsubu-Again")]); };
        const server = serve({ cache: { ...cache, share }, after: one => { work.push(one); }, onError: error => said.push(error), heavy: job => job.late ? new Promise((resolve, reject) => late.push(() => what instanceof Error ? reject(what) : resolve(what && made(what)))) : made("older", { unfinished: true }) });
        const ask = async () => { const found = await server(new Request("https://example.com/a"), { source: () => new Response(small, { headers: { "Content-Length": small.length, "Content-Type": "image/jpeg" } }) }); assert.deepEqual([found.headers.has("X-Kotsubu-Again"), found.headers.get("Cache-Control")], [false, "public, max-age=86400"]); return new TextDecoder().decode(await found.arrayBuffer()); };
        const settled = async () => { await new Promise(setImmediate); for (const one of late.splice(0)) one(); for (let one; one = work.shift();) await one; };
        assert.equal(await ask(), "older");
        await settled();
        minutes(9);
        assert.equal(await ask(), "older");
        assert.equal(work.length, 0);
        minutes(2);
        // Three at once, and the smaller file isn't there yet.
        assert.deepEqual(await Promise.all([ask(), ask(), ask()]), ["older", "older", "older"]);
        await new Promise(setImmediate);
        assert.equal(late.length, 1, "only once");
        await settled();
        assert.equal(await ask(), right);
        let more = 1;
        for (const wait of [9, 2, 11, 60]) { minutes(wait); await ask(); await new Promise(setImmediate); more += late.length; await settled(); }
        assert(most === 1 ? more === 1 : more === 4, `${what}: ${more} times`);
        assert.deepEqual(shared, [['"older"', true], ...right === "new" ? [['"new"', false]] : []]);
        assert.deepEqual(said, [], "nobody gets a picture as it is");
    }
});

test("threads make the smallest file at once if nobody waits for it", async () => {
    const options = { width: 100, format: "avif" }, job = { key: "late", body: new Uint8Array(small), size: small.length, options, late: true }, made = await threads(1)(job);
    assert.deepEqual(Buffer.from(made.data), Buffer.from((await convert(small, { ...options, effort: "small", cpuMs: 2000 })).data));
});

test("sources stay for a second file, but only few", async () => {
    const calls = [], make = kind => async (bytes, { effort, _ }) => { calls.push(`${kind} ${effort} ${_?.cpuMs}`); return { kind, data: new Uint8Array(kind === "first" ? 50 : bytes.length) }; };
    const { make: first, find, improve } = later({ first: make("first"), second: make("second"), most: 100 }), ask = async (key, size, options = { format: "avif", _: { cpuMs: Infinity } }, want = true) => { await first(size.length ? size : new Uint8Array(size), { key, options, improve: want }); return find(key)?.mine; };
    assert.deepEqual([await ask("a", 40), await ask("b", 60), await ask("c", 1)], [true, true, undefined], "there is room for 100 bytes");
    assert.deepEqual([find("a").mine, find("a").made.kind], [false, "first"], "only one has to ask for it");
    assert.equal((await improve("a")).data.length, 40);
    assert.deepEqual([find("a").made.kind, await improve("a"), await improve("b"), find("b").made.kind, await improve("c")], ["second", null, undefined, "first", null], "only once, and only a smaller one");
    assert.deepEqual(calls.splice(0), ["first balanced Infinity", "first balanced Infinity", "first balanced Infinity", "second small 2000", "second small 2000"]);
    const other = later({ first: make("first"), second: make("second"), most: 9 << 20 });
    for (const [size, options, want, right, effort] of [[10, { accept: ["webp"] }, true, undefined, "small"], [10, { accept: ["avif", "webp"], effort: "balanced" }, true, undefined, "balanced"], [10, { accept: ["avif", "webp"] }, false, undefined, "balanced"], [new TextEncoder().encode("GIF89a"), { format: "avif" }, true, undefined, "small"], [new TextEncoder().encode("GIF89a"), { format: "avif", frame: 0 }, true, true, "balanced"], [(8 << 20) + 1, { format: "avif" }, true, undefined, "balanced"], [8 << 20, { accept: ["avif"] }, true, true, "balanced"]]) {
        const key = "e" + (options.frame ?? "");
        await other.make(size.length ? size : new Uint8Array(size), { key, options, improve: want });
        assert.deepEqual([other.find(key)?.mine, calls.pop()], [right, `first ${effort} undefined`]);
    }
    // Only without room or time, somebody else may still find a smaller one.
    const full = later({ first: make("first"), second: async () => undefined, most: 10 }), put = async (key, size, options = { format: "avif" }, improve = true) => (await full.make(new Uint8Array(size), { key, options, improve })).unfinished;
    assert.deepEqual([await put("a", 10), await put("b", 1), await put("c", 1, { format: "webp" }), await put("d", 1, { format: "avif" }, false), await put("e", (8 << 20) + 1), await full.improve("a")], [undefined, true, undefined, undefined, undefined, null]);
    calls.splice(0);
    await ask("x", 1);
    await other.improve("e");
    assert.equal(calls.pop(), "second small 2000");
});

test("a source whose second file nobody wants makes room again", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const { make, find } = later({ first: async () => ({ data: new Uint8Array(5) }), second: () => assert.fail(), most: 10 }), put = key => make(new Uint8Array(10), { key, options: { format: "avif" }, improve: true });
    await put("a");
    await put("b");
    assert.deepEqual([!!find("a"), !!find("b")], [true, false]);
    t.mock.timers.tick(31_000);
    await put("b");
    assert.deepEqual([!!find("a"), !!find("b")], [false, true]);
});

test("several share the room for sources, also with one that has ended", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const stock = new Set, one = () => later({ first: async () => ({ data: new Uint8Array(5) }), second: async () => ({ data: new Uint8Array(4) }), most: 100, stock });
    const put = (to, key, size) => to.make(new Uint8Array(size), { key, options: { format: "avif" }, improve: true }), [a, b] = [one(), one()];
    await put(a, "a", 60);
    await put(b, "b", 41);
    assert.deepEqual([!!a.find("a"), !!b.find("b")], [true, false]);
    await put(b, "b", 40);
    assert.deepEqual([!!a.find("b"), !!b.find("b")], [false, true], "each one only knows its own");
    await b.improve("b");
    await put(b, "c", 37);
    await put(b, "d", 36);
    assert.deepEqual([!!b.find("c"), !!b.find("d")], [false, true], "only the file of b is left");
    // Nobody asks the first one any more, but its source goes after 30 s.
    t.mock.timers.tick(29_000);
    await put(b, "e", 50);
    assert.equal(b.find("e"), undefined);
    t.mock.timers.tick(2000);
    await put(b, "e", 100);
    assert.deepEqual([!!b.find("e"), stock.size], [true, 1]);
});

test("a source makes room for the next one as soon as its second file is ready", async () => {
    for (const fails of [false, true]) {
        const { make, find, improve } = later({ first: async () => ({ data: new Uint8Array(5) }), second: async () => { if (fails) throw new Error("no memory left"); return { data: new Uint8Array(4) }; }, most: 100 }), put = (key, size) => make(new Uint8Array(size), { key, options: { format: "avif" }, improve: true });
        await put("a", 90);
        await put("b", 90);
        assert.equal(find("b"), undefined);
        await improve("a").catch(() => {});
        // The file of the first one stays for a while, and counts.
        await put("b", fails ? 96 : 97);
        assert.equal(find("b"), undefined);
        await put("b", fails ? 95 : 96);
        assert.deepEqual([find("a").made.data.length, find("b").mine], [fails ? 5 : 4, true]);
    }
});

test("a thread makes second files when nobody waits", async () => {
    const heavy = threads(1), order = [], job = key => heavy({ key, body: new Uint8Array(small), size: small.length, options: { width: 100, format: "avif" }, improve: true });
    const first = await job("a"), others = ["b", "c", "d"].map(key => job(key).then(() => order.push(key))), second = first.improve().then(() => order.push("second"));
    await Promise.all([...others, second]);
    assert.deepEqual(order, ["b", "c", "d", "second"]);
});

test("whoever comes while a second file is made waits for that one, and not for all", async () => {
    const pause = ms => new Promise(done => setTimeout(done, ms)), compute = ms => { for (const end = performance.now() + ms; performance.now() < end;); };
    const { visit, spare } = quiet({ rest: 120, patience: 5000, gone: 400 }), log = [], spares = (...names) => names.map(name => spare(() => { log.push(name); compute(160); }));
    // Like four objects that share a thread. Somebody comes while the first file is made, so all others wait, also after that.
    let done, came;
    const all = [spare(() => { log.push("a"); setImmediate(() => { came = visit(async () => { log.push("visitor"); await pause(150); compute(150); done = performance.now(); }); }); compute(160); }), ...spares("b", "c", "d")];
    await pause(0);
    await Promise.all(all.slice(1, 2));
    await came;
    assert.deepEqual(log.slice(0, 2), ["a", "visitor"]);
    assert(performance.now() - done >= 120, `The next one came ${performance.now() - done} ms after the visitor.`);
    await Promise.all(all);
    assert.equal(log.length, 5);
    // An object that has ended never says so. The others go on after a while.
    await Promise.race([new Promise(started => { spare(() => { started(); return new Promise(() => {}); }); }), pause(3000).then(() => assert.fail())]);
    visit(() => new Promise(() => {}));
    const start = performance.now();
    await Promise.all(spares("e"));
    assert(performance.now() - start >= 350);
    assert.equal(log[5], "e");
    // If visitors come all the time, the first file stays.
    const busy = quiet({ rest: 100, patience: 200 });
    for (let i = 0; i < 12; i++) setTimeout(() => busy.visit(() => {}), 30 * i);
    assert.equal(await busy.spare(() => assert.fail()), undefined);
    await assert.rejects(busy.visit(() => { throw new Error("broken"); }), /broken/);
});

test("who needs seconds, by the type or the first bytes", async () => {
    const animations = await Promise.all(["webp", "png", "avif"].map(async format => [`image/${format}`, Buffer.from((await convert(film, { format, cpuMs: Infinity })).data)])), still = await sharp(photo).resize(200).toBuffer();
    const stills = await Promise.all(["webp", "png", "avif"].map(async format => [`image/${format}`, await sharp(still).toFormat(format).toBuffer()]));
    const stream = data => new ReadableStream({ start(c) { c.enqueue(new Uint8Array(data.subarray(0, 100))); c.enqueue(new Uint8Array(data.subarray(100))); c.close(); } }), size = 300 << 10;
    const cases = [[true, "image/gif", film], ...animations.map(one => [true, ...one]), ...stills.map(one => [false, ...one]), [false, "image/jpeg", photo], [false, "image/heic", heic]];
    for (const [right, type, data] of cases) for (const said of [type, "application/octet-stream", undefined]) {
        const body = stream(data), [answer, source] = await long({ body, size, type: said });
        assert.equal(answer, right, `${type} as ${said}`);
        alike(await bytes(new Response(source)), data, type);
        assert.equal((await long({ body: new Uint8Array(data), size, type: said }))[0], right);
        // Small ones are soon done, and nobody knows that of one that doesn't say its size.
        assert.equal((await long({ body: stream(data), size: 200 << 10, type: said }))[0], false);
        assert.equal((await long({ body: stream(data), size: 0, type: said }))[0], right);
    }
    // Nobody looks into a photo. Streams that are empty or break off go on to whoever reads them.
    const body = stream(photo);
    assert.equal((await long({ body, size, type: "image/jpeg" }))[1], body);
    const [empty, none] = await long({ body: new ReadableStream({ start(c) { c.close(); } }), size }), [broken, cut] = await long({ body: new ReadableStream({ start(c) { c.error(new Error("cut")); } }), size });
    assert.deepEqual([empty, broken, (await bytes(new Response(none))).length], [false, false, 0]);
    await assert.rejects(bytes(new Response(cut)), /cut/);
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
    // Those who haven't said that they are large only stop after 8 MiB, or after what they have said.
    assert.deepEqual(log.splice(0).sort(), ["makes a with 9", "makes small with 2", "reads a", "reads small", "reads unknown", "reads wrong"]);
    ends.small.done("small");
    await pause();
    assert.deepEqual(log.splice(0), []);
    const broken = new Error("broken");
    ends.a.fail(broken);
    await pause();
    assert.deepEqual(log.splice(0), ["reads b", "makes b with 9"]);
    for (const [name, next, size] of [["b", "c", 9], ["c", "wrong", 9], ["wrong", "unknown", 10]]) {
        ends[name].done(name);
        await pause();
        assert.deepEqual(log.splice(0).filter(line => line.startsWith("makes")), [`makes ${next} with ${size}`]);
    }
    ends.unknown.done("unknown");
    assert.deepEqual(await Promise.all(all), [broken, "b", "small", "unknown", "wrong", "c"]);
    // The line is free again after a file that is too large, and after one that breaks off.
    await assert.rejects(make(body("huge", 33 * MiB), "huge", 33 * MiB), { code: "LIMIT_EXCEEDED" });
    await assert.rejects(make(new ReadableStream({ pull() { throw broken; } }), "cut", 9 * MiB), broken);
    const last = make(body("last", 9 * MiB), "last", 9 * MiB);
    await pause();
    ends.last.done("last");
    assert.equal(await last, "last");
});

test("objects that share a thread also share the turn for large files, but not for ever", async t => {
    const large = {}, ends = [], of = () => inLine(() => new Promise(done => ends.push(done)), { large }), body = () => new ReadableStream({ start(c) { c.enqueue(new Uint8Array(9 << 20)); c.close(); } }), wait = () => new Promise(done => setTimeout(done, 60));
    const all = [of(), of(), of()].map(make => make(body(), {}, 9 << 20));
    await wait();
    assert.equal(ends.length, 1);
    ends[0]();
    await wait();
    assert.equal(ends.length, 2);
    // As if its object had ended
    const now = Date.now();
    t.mock.method(Date, "now", () => now + 31_000);
    await wait();
    assert.equal(ends.length, 3);
    for (const end of ends) end();
    await Promise.all(all);
});

/** Bodies that know how many bytes of them are in memory: from when somebody reads them until their work has ended */
function reservoir() {
    const now = { all: 0, most: 0, read: [], done: [] }, held = new Map, set = (name, n) => { now.all += n - (held.get(name) ?? 0); held.set(name, n); now.most = Math.max(now.most, now.all); };
    const body = (name, size, { breaks = Infinity, part = 1 << 18, pause = 0 } = {}) => {
        let at = 0;
        return new ReadableStream({ async pull(c) {
            if (!at) now.read.push(name);
            if (pause) await new Promise(done => setTimeout(done, pause));
            if (at >= breaks) { set(name, 0); throw new Error("cut"); }
            if (at >= size) return c.close();
            const n = Math.min(part, size - at);
            at += n;
            set(name, at);
            c.enqueue(new Uint8Array(n));
        } }, { highWaterMark: 0 });
    };
    return { now, body, end: name => { now.done.push(name); set(name, 0); } };
}
const MiB = 1 << 20, wait = ms => new Promise(done => setTimeout(done, ms));

test("sources that are read at once have at most 16 MiB, and everybody gets in, one after another", async () => {
    let seed = 7;
    const random = n => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0) / 2 ** 32 * n | 0, { now, body, end } = reservoir();
    const make = inLine(async (bytes, name) => { await wait(random(8)); end(name); if (name % 5 === 2) throw new Error("no memory left"); return bytes.length; });
    const sizes = Array.from({ length: 60 }, () => (1 + random(8 * 64)) * (MiB >> 6)), results = await Promise.allSettled(sizes.map((size, i) => make(body(i, size, i % 7 === 3 ? { breaks: size >> 1 } : {}), i, i % 4 === 1 ? 0 : size)));
    // Work that fails and connections that break off give their room back, or the last ones would never come.
    for (const [i, { status, value, reason }] of results.entries()) if (i % 7 === 3) assert.match(String(reason), /cut/); else if (i % 5 === 2) assert.match(String(reason), /memory/); else assert.deepEqual([status, value], ["fulfilled", sizes[i]]);
    assert.deepEqual(now.read, sizes.map((_, i) => i), "nobody overtakes");
    assert(now.most <= 16 * MiB, `${now.most / MiB} MiB at once`);
    assert(now.most > 8 * MiB, `only ${now.most / MiB} MiB at once`);
    assert.equal(now.all, 0);
    // All of the room is there again.
    const again = reservoir();
    await Promise.all([0, 1].map(i => make(again.body(i, 8 * MiB), i, 8 * MiB).catch(() => {})));
    assert.equal(again.now.most, 16 * MiB);
});

test("20 objects that share a thread have at most 32 MiB of sources together, and one that has ended doesn't count for ever", async t => {
    const large = {}, { now, body, end } = reservoir(), lines = Array.from({ length: 20 }, () => inLine(async (bytes, name) => { await wait(3); end(name); return bytes.length; }, { large }));
    const sizes = Array.from({ length: 80 }, (_, i) => (1 + i * 7 % 8) * MiB);
    assert.deepEqual(await Promise.all(sizes.map((size, i) => lines[i % 20](body(i, size), i, size))), sizes);
    assert(now.most <= 32 * MiB && now.most > 24 * MiB, `${now.most / MiB} MiB at once`);
    // Four with 8 MiB each that never end
    for (let i = 0; i < 4; i++) lines[i](new ReadableStream({ pull: () => new Promise(() => {}) }), "", 8 * MiB);
    const next = lines[9](body("next", 2 * MiB), "next", 2 * MiB);
    await wait(100);
    assert(!now.read.includes("next"));
    const before = Date.now();
    t.mock.method(Date, "now", () => before + 31_000);
    assert.equal(await next, 2 * MiB);
});

test("a source without a size counts as 8 MiB, and only one at a time may be larger than it says", async () => {
    const open = new Map, { now, body, end } = reservoir(), make = inLine((bytes, name) => new Promise(done => open.set(name, () => { end(name); done(bytes.length); })));
    const unknown = ["a", "b", "c"].map(name => make(body(name, MiB), name, 0));
    await wait(30);
    assert.deepEqual(now.read, ["a", "b"]);
    open.get("a")();
    await wait(30);
    assert.deepEqual(now.read, ["a", "b", "c"]);
    open.get("b")(); open.get("c")();
    assert.deepEqual(await Promise.all(unknown), [MiB, MiB, MiB]);
    // These all say 1 MiB, and have 6. Twelve fit in by what they say, and eleven of them stop there.
    now.most = 0;
    const wrong = Array.from({ length: 12 }, (_, i) => make(body(i, 6 * MiB), i, MiB));
    await wait(60);
    assert.equal(now.read.length, 15);
    for (let i = 0; i < 12; i++) { assert(open.has(i) && !open.has(i + 1), `only ${i}`); open.get(i)(); await wait(30); }
    assert.deepEqual(await Promise.all(wrong), Array(12).fill(6 * MiB));
    assert(now.most < 24 * MiB, `${now.most / MiB} MiB at once`);
    // Less than they say, and nothing at all
    const short = make(body("short", 5), "short", 8 * MiB);
    await wait(20);
    open.get("short")();
    assert.equal(await short, 5);
    await assert.rejects(make(body("empty", 0), "empty", 3 * MiB), { code: "INVALID_INPUT" });
});

test("the bytes of a stream are gone when the work has ended, and those of somebody else stay", async () => {
    const seen = [], { body, end } = reservoir(), make = inLine(async (bytes, name) => { seen.push(bytes); end(name); if (name === "bad") throw new Error("bad"); }), own = new Uint8Array(3);
    await make(body("a", MiB), "a", MiB);
    await assert.rejects(make(body("bad", MiB), "bad", MiB), /bad/);
    await make(own, "own", 3);
    assert.deepEqual([...seen.map(bytes => bytes.length), own.length], [0, 0, 3, 3]);
});

test("a connection that hangs doesn't stop the others", async t => {
    const { now, body, end } = reservoir(), make = inLine(async (bytes, name) => { end(name); return bytes.length; }), hangs = () => new ReadableStream({ pull: () => new Promise(() => {}) });
    t.mock.timers.enable({ apis: ["setTimeout"] });
    const turns = async () => { for (let i = 0; i < 200; i++) await new Promise(done => setImmediate(done)); };
    make(hangs(), "x", 8 * MiB); make(hangs(), "y", 8 * MiB);
    const all = [1, 2, 3].map(i => make(body(i, 4 * MiB), i, 4 * MiB));
    await turns();
    t.mock.timers.tick(9_000);
    await turns();
    assert.deepEqual(now.read, []);
    for (let i = 0; i < 3; i++) { t.mock.timers.tick(10_000); await turns(); }
    assert.deepEqual([now.read, await Promise.all(all)], [[1, 2, 3], Array(3).fill(4 * MiB)]);
});

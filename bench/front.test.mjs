import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { heic } from "../test/inputs.mjs";
import { prepare, start } from "./report.mjs";
import { pictures } from "./pictures.mjs";

const data = prepare(JSON.parse(readFileSync(new URL("results/reference.json", import.meta.url), "utf8"))), page = start(data), wall = JSON.parse(readFileSync(new URL("results/wall.json", import.meta.url), "utf8"));

/** Open the page with a clock that only the test turns, and run its script. */
async function open(look, { calm = false, more = {} } = {}) {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        const { document } = window, frames = [], threads = [], all = selector => [...document.querySelectorAll(selector)], text = selector => document.querySelector(selector).textContent;
        let now = 0;
        document.write(page);
        class Worker { constructor() { this.got = []; threads.push(this); } postMessage(data) { this.got.push(data); } }
        runInNewContext(document.querySelector('script[type="module"]').textContent, {
            document, Worker, Blob, Uint8Array, performance: { now: () => now }, requestAnimationFrame: run => frames.push(run), setTimeout: run => run(), getComputedStyle: window.getComputedStyle.bind(window),
            addEventListener: window.addEventListener.bind(window), matchMedia: () => ({ matches: calm }), ...more, URL: { createObjectURL: () => "blob:this", revokeObjectURL() {} }, Image: class { set src(_) { this.onload(); } },
        });
        await look({ window, document, threads, all, text, at: time => { now = time; for (const run of frames.splice(0)) run(now); } });
    } finally {
        await window.happyDOM.close();
    }
}

test("the front page has few words, and everything that it shows is there", () => {
    const shown = page.replace(/<(style|script|pre)[^]*?<\/\1>/g, "").replace(/<[^>]+>/g, " ");
    assert.doesNotMatch(shown, /undefined|NaN|\bnull\b|\[object|Infinity/);
    assert(shown.trim().split(/\s+/).length <= 210, "details belong to the page with the numbers");
    for (const [, file] of page.matchAll(/(?:href|src)="((?!https:|#)[^"]+)"/g)) assert(existsSync(new URL(`../docs/${file}`, import.meta.url)), file);
    for (const [, file] of page.matchAll(/url\(((?!data:)[^)]+)\)/g)) assert(existsSync(new URL(`../docs/${file}`, import.meta.url)), file);
    // The README has the same code, and test:pack runs it there.
    const readme = readFileSync("README.md", "utf8"), lines = page.match(/<pre>([^]*?)<\/pre>/)[1].replace(/<[^>]+>/g, "").replaceAll("&quot;", '"').split("\n").filter(line => /^(import|export \{|const)/.test(line));
    assert.equal(lines.length, 4); for (const line of lines) assert(readme.includes(line), line);
    // Only the package itself comes from another server. It's the one of this commit, because the page may offer what the version with the numbers can't do yet.
    assert.deepEqual([...new Set(page.match(/https:\/\/[^/"`]+\/(?:npm\/[^/]+\/)?/g))].filter(url => !/^https:\/\/(github|www\.flickr|example)\.com\/$/.test(url)), ["https://cdn.jsdelivr.net/", `https://cdn.jsdelivr.net/npm/kotsubu@${JSON.parse(readFileSync("package.json", "utf8")).version}/`]);
    assert.match(page, /cdn\.jsdelivr\.net\/gh\/NeverMendel\/heif-convert@[0-9a-f]{40}\//, "the photo of the iPhone is always the same file");
    assert.match(readFileSync("docs/third-party.md", "utf8"), new RegExp(`\\[${wall.length} others\\]`));
    // The list of authors has every picture of the wall.
    const known = new Set(data.pictures.map(p => p.id)), from = new Map(pictures.map(p => [p.id, p]));
    for (const id of wall) assert(known.has(id) || from.get(id)?.author, `${id} has no author`);
});

test("after a second, each package has as many pictures as it can make in one", () => open(({ all, text, at, document }) => {
    const on = () => all(".wall").map(wall => wall.querySelectorAll(".on").length), rate = all(".wall").map(wall => Number(wall.dataset.n));
    assert(rate[0] > rate[1]);
    at(0); assert.deepEqual(on(), [0, 0]);
    at(500); assert.deepEqual(on(), rate.map(n => Math.floor(n / 2)));
    at(5000); assert.deepEqual(on(), rate);
    assert.deepEqual(all(".count .n").map(e => Number(e.textContent)), rate);
    document.querySelector("#again").click(); assert.deepEqual(on(), [0, 0]);
    at(5000); at(6000); assert.deepEqual(on(), rate);
    assert.match(text("h1"), /One second/);
}));

test("without motion, all pictures are there at once", () => open(({ all }) => assert.deepEqual([all(".wall i:not(.on)").length, all(".side.there").length], [0, 2]), { calm: true }));

test("two photos arrive at the same time, and each is there when its conversion is done", async () => {
    const w = JSON.parse(readFileSync(new URL("results/waiting.json", import.meta.url), "utf8")), seconds = ms => `${(ms / 1000).toFixed(1)} s`, ours = Math.max(w.arrives, w.meanwhile);
    assert(w.afterwards > w.meanwhile && Math.abs(w.meanwhile / w.arrives - 1) < .1, "what the heading says");
    let sees;
    class IntersectionObserver { constructor(run) { sees = on => run([{ isIntersecting: on }], this); } observe() {} disconnect() {} }
    await open(({ all, at, document }) => {
        const now = () => all(".side").map(side => [side.classList.contains("there"), side.querySelector(".n").textContent]);
        assert.deepEqual(now(), [[false, "0.0 s"], [false, "0.0 s"]]);
        sees(false); at(9000); assert.deepEqual(now(), [[false, "0.0 s"], [false, "0.0 s"]]);
        sees(true); at(9500); assert.deepEqual(now(), [[false, "0.5 s"], [false, "0.5 s"]]);
        at(9000 + ours); assert.deepEqual(now(), [[false, seconds(ours)], [true, seconds(ours)]]);
        at(20000); assert.deepEqual(now(), [[true, seconds(w.afterwards)], [true, seconds(ours)]]);
        document.querySelector(".sides").click(); assert.deepEqual(now(), [[false, "0.0 s"], [false, "0.0 s"]]);
    }, { more: { IntersectionObserver } });
});

test("a picture of a visitor goes to the thread, and the result onto the page", () => open(async ({ window, document, threads, all, text }) => {
    const input = document.querySelector(".drop input"), file = Object.assign(new Blob([new Uint8Array(200_000)]), { name: "holiday.photo.jpg" });
    Object.defineProperty(input, "files", { value: [file], configurable: true });
    input.dispatchEvent(new window.Event("change")); await new Promise(setImmediate); await new Promise(setImmediate);
    assert.equal(threads.length, 1); assert.equal(threads[0].got[0].length, 200_000);
    threads[0].onmessage({ data: { error: "Input exceeds 8 MiB." } });
    assert.equal(text(".drop b"), "Input exceeds 8 MiB"); assert(!document.querySelector(".result").classList.contains("on"));
    document.querySelector(".result").scrollIntoView = () => {};
    threads[0].onmessage({ data: { data: new Uint8Array(20_100), contentType: "image/avif", width: 300, height: 200, took: 12.3 } });
    assert(document.querySelector(".result").classList.contains("on"));
    assert.deepEqual([text("#less"), text("#what"), text("#took"), document.querySelector("#save").download], ["89%", "smaller, as AVIF with 300 × 200 pixels", "12 ms", "holiday.photo.avif"]);
    assert.deepEqual(all(".result b > i").map(e => e.textContent), ["200 KB", "20 KB"]);
    // A browser that can't show the source gets it from the thread, as a picture without losses.
    document.querySelector(".result img").dispatchEvent(new window.Event("error")); await new Promise(setImmediate); await new Promise(setImmediate);
    assert.equal(threads[0].got.at(-1).show.length, 200_000);
    threads[0].onmessage({ data: { seen: new Uint8Array(9) } });
    assert.equal(text("#less"), "89%");
    // For a HEIC file, it does that at once.
    Object.defineProperty(input, "files", { value: [Object.assign(new Blob([new Uint8Array(3000)], { type: "image/heic" }), { name: "phone.heic" })] });
    input.dispatchEvent(new window.Event("change")); await new Promise(setImmediate); await new Promise(setImmediate);
    threads[0].onmessage({ data: { data: new Uint8Array(200), contentType: "image/avif", width: 30, height: 40, took: 12.3 } }); await new Promise(setImmediate); await new Promise(setImmediate);
    assert.equal(threads[0].got.at(-1).show.length, 3000); assert(!document.querySelector(".result img").hasAttribute("src"));
}));

// Safari doesn't know some instructions of our modules, so the thread puts others in their place. The pictures are the same.
for (const knows of [true, false]) test(`the thread converts pictures of each kind with the files of this package, ${knows ? "with" : "without"} relaxed SIMD`, { skip: !existsSync("dist/wasm") && "no package was built" }, async () => {
    // In the page, the files come from jsDelivr. Here, they are those in dist/, so that a file with another name or place shows up before a release.
    const code = page.match(/const thread = `([^]*?\n\};)`;/)[1], own = code.replace(/const at = "[^"]*"/, `const at = ${JSON.stringify(new URL("../dist/", import.meta.url).href)}`);
    assert.notEqual(own, code);
    const answers = [], { validate, compile } = WebAssembly, changed = [], scope = { fetch, postMessage: globalThis.postMessage, onmessage: globalThis.onmessage };
    Object.assign(globalThis, { onmessage: null, postMessage: answer => answers.push(answer), fetch: async url => new Response(readFileSync(new URL(url)), { headers: { "content-type": "application/wasm" } }) });
    try {
        if (!knows) Object.assign(WebAssembly, { validate: () => false, compile: bytes => { changed.push(bytes.byteLength); return compile(bytes); } });
        await import(`data:text/javascript,${encodeURIComponent(own)}#${knows}`);
        const svg = new TextEncoder().encode('<svg xmlns="http://www.w3.org/2000/svg" width="40" height="30"><circle cx="20" cy="15" r="9" fill="red"/></svg>');
        for (const bytes of [new Uint8Array(readFileSync("docs/flower.jpg")), new Uint8Array(readFileSync("docs/flower.avif")), svg, new Uint8Array(9), new Uint8Array(heic), { show: new Uint8Array(heic) }]) await globalThis.onmessage({ data: bytes });
        assert.deepEqual(answers.slice(0, 2).map(a => [a.width, a.height, a.contentType]), [[1024, 1024, "image/avif"], [1024, 1024, "image/avif"]]);
        assert.equal(answers[0].data.length, readFileSync("docs/flower.avif").length, "docs/flower.avif is what the package makes now");
        assert.equal(changed.length, knows ? 0 : 10);
        assert(answers[0].took > 0); assert.match(answers[2].contentType, /^image\//); assert.match(answers[3].error, /\S/);
        assert.deepEqual([answers[4].width, answers[4].height], [40, 64]); assert.equal(Buffer.from(answers[5].seen).toString("latin1", 0, 4), "RIFF");
    } finally {
        Object.assign(globalThis, scope);
        Object.assign(WebAssembly, { validate, compile });
    }
});

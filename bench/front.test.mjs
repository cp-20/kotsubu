import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { heic } from "../test/inputs.mjs";
import { prepare, start } from "./report.mjs";
import { pictures } from "./pictures.mjs";

const data = prepare(JSON.parse(readFileSync(new URL("results/reference.json", import.meta.url), "utf8"))), page = start(data), wall = JSON.parse(readFileSync(new URL("results/wall.json", import.meta.url), "utf8"));

/** Open the page with a clock that only the test turns, and run its script. `kotsubu` takes the place of the package that it imports. */
async function open(look, { calm = false, more = {}, kotsubu } = {}) {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        const { document } = window, frames = [], all = selector => [...document.querySelectorAll(selector)], text = selector => document.querySelector(selector).textContent;
        let now = 0;
        document.write(page);
        runInNewContext(document.querySelector('script[type="module"]').textContent.replaceAll("import(kotsubu)", "imported(kotsubu)"), {
            document, imported: async () => kotsubu(), Blob, Uint8Array, performance: { now: () => now }, requestAnimationFrame: run => frames.push(run), setTimeout: run => run(), getComputedStyle: window.getComputedStyle.bind(window),
            addEventListener: window.addEventListener.bind(window), matchMedia: () => ({ matches: calm }), ...more, URL: { createObjectURL: () => "blob:this", revokeObjectURL() {} }, Image: class { set src(_) { this.onload(); } },
        });
        await look({ window, document, all, text, at: time => { now = time; for (const run of frames.splice(0)) run(now); } });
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

test("a picture of a visitor goes through the package, and the result onto the page", async () => {
    const asked = [], settled = async () => { for (let i = 0; i < 9; i++) await new Promise(setImmediate); };
    let answer = { data: new Uint8Array(20_100), contentType: "image/avif", width: 300, height: 200 }, warm = 0, offline = true;
    const convert = async (file, options) => { asked.push([file.size, options]); if (answer instanceof Error) throw answer; return options.lossless ? { data: new Uint8Array(9) } : answer; };
    await open(async ({ window, document, all, text }) => {
        const input = document.querySelector(".drop input"), done = () => document.querySelector(".result").classList.contains("on");
        const choose = async (size, name, type) => { Object.defineProperty(input, "files", { value: [Object.assign(new Blob([new Uint8Array(size)], { type }), { name })], configurable: true }); input.dispatchEvent(new window.Event("change")); await settled(); };
        document.querySelector(".result").scrollIntoView = () => {};
        document.querySelector(".drop").dispatchEvent(new window.Event("pointerenter")); await choose(200_000, "holiday.photo.jpg");
        assert.equal(text(".drop b"), "Kotsubu didn't load"); assert(!done());
        offline = false; document.querySelector(".drop").dispatchEvent(new window.Event("focusin")); await settled(); assert.equal(warm, 1);
        answer = Object.assign(new Error("Input exceeds 8 MiB."), { name: "KotsubuError" }); await choose(200_000, "holiday.photo.jpg");
        assert.equal(text(".drop b"), "Input exceeds 8 MiB"); assert(!done());
        // Once to start, and once for the time. Both have to become the best file, whatever it takes.
        answer = { data: new Uint8Array(20_100), contentType: "image/avif", width: 300, height: 200 }; asked.length = 0; await choose(200_000, "holiday.photo.jpg"); assert(done());
        assert.deepEqual(asked.map(([size, { accept, cpuMs }]) => [size, accept, cpuMs]), Array(2).fill([200_000, "image/avif,image/webp", Infinity]));
        assert.deepEqual([text("#less"), text("#what"), text("#took"), document.querySelector("#save").download], ["89%", "smaller, as AVIF with 300 × 200 pixels", "0.0 ms", "holiday.photo.avif"]);
        assert.deepEqual(all(".result b > i").map(e => e.textContent), ["200 KB", "20 KB"]);
        // A browser that can't show the source gets a picture of it without losses.
        document.querySelector(".result img").dispatchEvent(new window.Event("error")); await settled();
        assert.equal(asked.length, 3); assert.equal(asked[2][0], 200_000); assert.equal(asked[2][1].lossless, true); assert.equal(text("#less"), "89%");
        // For a HEIC file, it does that at once.
        await choose(3000, "phone.heic", "image/heic");
        assert.equal(asked.length, 6); assert.equal(asked[5][0], 3000); assert.equal(asked[5][1].lossless, true); assert.equal(document.querySelector(".result img").getAttribute("src"), "blob:this");
    }, { kotsubu: () => { if (offline) throw new TypeError("Failed to fetch"); return { convert, warmUp: async () => { warm++; } }; } });
});

// npm run test:browser looks at the same file in real browsers.
test("the page imports a file of this package, and what it asks for works with each kind of picture", { skip: !existsSync("dist/wasm") && "no package was built" }, async () => {
    const file = page.match(/const kotsubu = "https:\/\/cdn\.jsdelivr\.net\/npm\/kotsubu@[^/"]+\/([^"]+)"/)[1];
    assert.equal(file, JSON.parse(readFileSync("package.json", "utf8")).exports["./browser"].default.slice(2)); assert(existsSync(file));
    const { convert } = await import("../dist/node.mjs"), [usual, exact] = [/options = (\{[^}]+\})/, /convert\(now, (\{[^}]+\})/].map(part => runInNewContext(`(${page.match(part)[1]})`)), svg = new TextEncoder().encode('<svg xmlns="http://www.w3.org/2000/svg" width="40" height="30"><circle cx="20" cy="15" r="9" fill="red"/></svg>');
    const results = []; for (const bytes of [readFileSync("docs/flower.jpg"), readFileSync("docs/flower.avif"), svg, heic]) results.push(await convert(bytes, usual));
    assert.deepEqual(results.slice(0, 2).map(a => [a.width, a.height, a.contentType]), [[1024, 1024, "image/avif"], [1024, 1024, "image/avif"]]);
    assert.equal(results[0].data.length, readFileSync("docs/flower.avif").length, "docs/flower.avif is what the package makes now");
    assert.match(results[2].contentType, /^image\//); assert.deepEqual([results[3].width, results[3].height], [40, 64]);
    assert.equal(Buffer.from((await convert(heic, exact)).data).toString("latin1", 0, 4), "RIFF");
});

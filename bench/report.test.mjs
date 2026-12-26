import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { overview } from "./overview.mjs";
import { groups, pictures } from "./pictures.mjs";
import { fit, median, prepare, quantile, render, sentences } from "./report.mjs";
import { mainResults, scope, settings } from "./settings.mjs";
import { stageOf } from "./stages.mjs";
import { swarm, ticks } from "./swarm.mjs";

const json = name => existsSync(new URL(name, import.meta.url)) ? JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8")) : undefined;
const run = json("results/reference.json"), data = prepare(run, json("results/cloud.json"), json("results/stages.json"));

test("smoke needs one successful Kotsubu conversion of each selected picture", () => {
    const id = "photos/000", setting = settings[0].id, ours = { id, setting, engine: "kotsubu" };
    const other = { id, setting, engine: "other", error: "UNSUPPORTED_FORMAT" };
    const rows = [ours, other], measured = { rows, engines: { kotsubu: {}, other: {} } };
    assert.deepEqual(mainResults(measured, id, true), rows);
    ours.error = "LIMIT_EXCEEDED";
    assert.throws(() => mainResults(measured, id, true), /photos\/000: LIMIT_EXCEEDED/);
    assert.deepEqual(mainResults(measured, id, false), rows);
    rows.pop();
    assert.throws(() => mainResults(measured, id, false), /Missing or repeated/);
    rows.push(other, other);
    assert.throws(() => mainResults(measured, id, false), /Missing or repeated/);
});

test("a partial benchmark starts at the first picture of each group", () => {
    assert.deepEqual(scope(["--smoke"]).chosen, groups.map(g => pictures.find(p => p.group === g.id)));
    assert.deepEqual(scope(["--every=8"]).chosen, groups.flatMap(g =>
        pictures.filter(p => p.group === g.id).filter((_, i) => i % 8 === 0)));
    assert.deepEqual(scope([]).chosen, pictures);
    assert.throws(() => scope(["--every=0"]), /positive/);
});

test("the reference has all pictures, and the published files show it", () => {
    assert(run.complete);
    assert.deepEqual(run.settings, JSON.parse(JSON.stringify(settings)));
    for (const s of settings) for (const [i, p] of groups.flatMap(g => pictures.filter(p => p.group === g.id).map((p, i) => [i, p]))) {
        const row = run.results[s.id][p.id];
        assert.deepEqual(row ? Object.keys(row).sort() : [], i % s.every ? [] : s.compare ? ["kotsubu", "other"] : ["kotsubu"], `${p.id} ${s.id}`);
    }
    assert.equal(readFileSync("docs/index.html", "utf8"), render(data), "Run npm run bench:report -- --reference");
    assert.equal(readFileSync("docs/comparison.svg", "utf8"), overview(data));
});

test("both READMEs give the numbers of the reference", () => {
    for (const [file, wanted] of Object.entries(sentences(data))) {
        const text = readFileSync(file, "utf8").replace(/\s+/g, " ");
        for (const sentence of wanted) assert(text.includes(sentence), `${file} should say: ${sentence}`);
    }
});

test("the page is one file, and no text of a picture ends its script", () => {
    const fake = structuredClone(data);
    fake.pictures[0].title = "</script><p>test</p>";
    assert.doesNotMatch(render(data), /<script [^>]*src=|<link |<iframe|<img|fetch\(|@import|\burl\(/i);
    assert(!render(fake).includes(fake.pictures[0].title));
});

test("the page shows every picture and every measure at once", async () => {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        const { document } = window, files = [];
        document.write(render(data));
        const context = { document, innerWidth: 1200, innerHeight: 900, addEventListener: window.addEventListener.bind(window), Blob: class { constructor([text]) { files.push(text); } }, URL: { createObjectURL: () => "blob:", revokeObjectURL() {} } };
        runInNewContext(document.querySelector('script[type="module"]').textContent, context);
        const all = (selector, root = document) => [...root.querySelectorAll(selector)], both = data.pictures.filter(p => Object.values(p.results).every(Array.isArray));
        assert.equal(all("#spread .dot:not(.other)").length, both.length);
        assert.equal(all("#spread .dot.other").length, both.length);
        assert.equal(all("#spread .row:not(.head)").length, groups.length);
        for (const row of all("#spread .row:not(.head)")) assert.equal(all(".value", row).length, 5);
        assert.equal(all("#shape svg").length, 12);
        assert.equal(all("#stages .bar").length, groups.length);
        assert.equal(all("#settings tr").length, 1 + new Set(settings.map(s => s.format + s.quality)).size);
        assert.equal(all("#all tr").length, 1 + data.pictures.length);
        // Nothing has to be chosen before it's visible. Only the estimate asks for a picture.
        assert.equal(all("select").length, 1);
        assert.doesNotMatch(document.body.textContent.replace(/<script.*/s, ""), /undefined|NaN|\[object/);

        const chart = document.querySelector("#spread .row:not(.head) svg");
        chart.dispatchEvent(new window.KeyboardEvent("keydown", { key: "ArrowRight" }));
        assert.equal(all(".on").length, 2, "the picture's dot and that of the other package");
        assert.match(document.getElementById("tip").textContent, /ms Kotsubu.*ms wasm-image-optimization/);

        document.getElementById("csv").click();
        assert.equal(files[0].trimEnd().split("\r\n").length, 1 + data.pictures.length);

        const answer = document.getElementById("answer").textContent, bytes = all("#estimate input").at(-1);
        bytes.value = 100;
        document.getElementById("estimate").dispatchEvent(new window.Event("input"));
        assert.notEqual(document.getElementById("answer").textContent, answer);
    } finally {
        await window.happyDOM.close();
    }
});

test("quantiles and models of made-up times", () => {
    assert.equal(median([3, 1, 2, 10]), 2.5);
    assert.equal(quantile([0, 10], .8), 8);
    const rows = parts => Array.from({ length: 40 }, (_, i) => { const x = [1, i % 7 + 1, i % 5 + .5]; return [x.reduce((sum, v, k) => sum + v * parts[k], 0), x]; });
    assert.deepEqual(fit(rows([2, .5, 6])), { fixed: 2, pixels: .5, bytes: 6, off: 0 });
    // A part of the time that would be negative is left out.
    assert.equal(fit(rows([2, -.1, 6])).pixels, 0);
});

test("dots don't cover each other, and the ticks of an axis are round", () => {
    const values = Array.from({ length: 300 }, (_, i) => 50 * Math.sin(i) ** 2), dots = swarm(values, v => v, 3);
    for (const [i, a] of dots.entries()) for (const b of dots.slice(i + 1)) assert(Math.hypot(a.x - b.x, a.h - b.h) >= 5.4);
    assert.deepEqual(ticks(.8, 60, v => 100 * Math.log10(v), 30), [1, 2, 5, 10, 20, 50]);
    assert.deepEqual(ticks(.8, 60, v => 50 * Math.log10(v), 30), [1, 10]);
    assert.deepEqual(ticks(.0008, 60, v => 20 * Math.log10(v), 30), [.01, 1]);
});

test("every file of the native code belongs to a stage", () => {
    const stage = stageOf();
    for (const [name, wanted] of Object.entries({ png_reader_push: "read", vp8_more: "read", put_pixels: "read", resize_rows: "reduce", vp8_add: "write" })) assert.equal(stage(name), wanted, name);
    // Macros make these names.
    for (const [name, wanted] of Object.entries({ colors_and_cache_large: "read", plain_with_green: "read", add_columns_6: "reduce", compare_bytes: "write" })) assert.equal(stage(name), wanted, name);
    // Their callers say what these are for.
    for (const name of ["emmalloc_memalign", "copy_pixels"]) assert.equal(stage(name), undefined, name);
});

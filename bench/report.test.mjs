import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { overview } from "./overview.mjs";
import { groups, pictures } from "./pictures.mjs";
import { distance } from "./quality.mjs";
import { fit, median, prepare, quantile, ratio, render, sentences } from "./report.mjs";
import { mainResults, scope, settings } from "./settings.mjs";
import { stageOf } from "./stages.mjs";
import { swarm, ticks } from "./swarm.mjs";

const json = name => existsSync(new URL(name, import.meta.url)) ? JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8")) : undefined;
const run = json("results/reference.json"), quality = json("results/quality.json"), rest = [json("results/cloud.json"), json("results/stages.json")], data = prepare(run, ...rest, quality);

/** Open the page and run its script. */
async function open(data, look) {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        const { document } = window, files = [];
        document.write(render(data));
        const context = { document, innerWidth: 1200, innerHeight: 900, addEventListener: window.addEventListener.bind(window), Blob: class { constructor([text]) { files.push(text); } }, URL: { createObjectURL: () => "blob:", revokeObjectURL() {} } };
        runInNewContext(document.querySelector('script[type="module"]').textContent, context);
        assert.doesNotMatch(document.querySelector("main").textContent, /undefined|NaN|\bnull\b|\[object/);
        look({ window, document, files, all: (selector, root = document) => [...root.querySelectorAll(selector)] });
    } finally {
        await window.happyDOM.close();
    }
}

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
    assert(!quality || quality.complete, "results/quality.json needs all pictures");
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
    // Each number of the reference that they name has to change a sentence of both.
    const group = (id, change) => copy => change(copy.groups.find(g => g.id === id)), changes = [
        copy => copy.engines.kotsubu.name = "Kotsubu 9.9.9", copy => copy.engines.other.name = "another package", copy => copy.cloud.factor *= 1.2,
        group("photos", g => g.ms.kotsubu *= 1.1), group("photos", g => g.ms.other *= 1.1), ...["photos", "screens", "drawings"].map(id => group(id, g => g.fast.kotsubu -= 0.05)),
    ];
    for (const change of changes) {
        const copy = structuredClone(data);
        change(copy);
        for (const [file, wanted] of Object.entries(sentences(copy))) assert.notDeepEqual(wanted, sentences(data)[file], `${file}: ${change}`);
    }
});

test("the page is one file, and no text of a picture ends its script", () => {
    const fake = structuredClone(data);
    fake.pictures[0].title = "</script><p>test</p>";
    assert.doesNotMatch(render(data), /<script [^>]*src=|<link |<iframe|<img|fetch\(|@import|\burl\(/i);
    assert(!render(fake).includes(fake.pictures[0].title));
});

test("the page shows every picture and every measure at once", async () => {
    await open(data, ({ window, document, files, all }) => {
        const both = data.pictures.filter(p => Object.values(p.results).every(Array.isArray));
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
    });
});

/** Made-up results: files of the other package, and ours with `part` of their bytes at the same SSIMULACRA2. Our WebP files are
    worse by butteraugli, so that it takes 1.1 times as many bytes to be equal, and two of our JPEG files are equally good by butteraugli. */
function sizes(part) {
    const theirs = [[1000, 50, 3], [2000, 70, 2], [4000, 90, 1]], times = (list, by) => list.map(([bytes, ...scores]) => [bytes * by, ...scores]);
    const ids = ["photos", "large", "screens", "drawings"].flatMap(id => pictures.filter(p => p.group === id).slice(0, 3)).map(p => p.id);
    const lossy = (by, worse = 0) => ({ kotsubu: times(theirs, by).map(([bytes, a, b]) => [bytes, a, b + worse]), other: theirs });
    return { complete: true, date: "2026-12-27", side: 360, qualities: { webp: [35, 65, 95], jpeg: [40, 70, 94] }, libjxl: "0.11.1", engines: { kotsubu: "1.0.0", other: "2.0.0" },
        pictures: Object.fromEntries(ids.map((id, i) => [id, { webp: lossy(part + (i % 3) / 10, Math.log2(1.1)), jpeg: { ...lossy(.75), kotsubu: [[750, 50, 3], [1500, 70, 2], [1500 * Math.SQRT2, 80, 1], [3000, 90, 1]] }, png: { kotsubu: [600, true], other: [1000, i > 0] }, lossless: { kotsubu: [500, true], other: i === 1 ? null : [1000, true] } }])) };
}

test("the page compares the bytes at the same quality, and says no more than the numbers do", async () => {
    const fewer = prepare(run, ...rest, sizes(.7)), more = prepare(run, ...rest, sizes(.9)), none = prepare(run, ...rest);
    assert.deepEqual(fewer.quality.groups[0].webp, [[-.25, -.2, -.15], [-.175, -.12, -.065]]);
    assert.deepEqual([fewer.quality.inexact, fewer.quality.wrong, fewer.quality.without], [1, 1, 24]);
    await open(fewer, ({ document, all }) => {
        const text = id => document.getElementById(id).textContent;
        assert.equal(text("quality-title"), "The same quality takes fewer bytes");
        assert.equal(all("#quality .gains:not(.head)").length, 4);
        for (const row of all("#quality .gains:not(.head)")) assert.deepEqual(all(".gain b", row).map(b => b.textContent), ["−20%", "−12%", "−25%", "−31%", "−40%", "−50%"]);
        // Every plotted number is also in the table, with the middle half.
        assert.deepEqual(all("#quality-numbers tr").map(r => all("td", r).length), [0, 6, 6, 6, 6]);
        assert.equal(all("#quality-numbers td")[0].textContent, "−20.0%−25.0 to −15.0");
        assert.match(text("quality-method"), /one of 24 .* up to one level .* don't count \(1\)/);
    });
    await open(more, ({ document }) => assert.equal(document.getElementById("quality-title").textContent, "How many bytes the same quality takes"));
    await open(none, ({ document }) => assert(!document.getElementById("quality-part")));

    const last = data => Object.values(sentences(data)).map(list => list.at(-1)), without = Object.values(sentences(none)).map(list => list.length);
    assert.deepEqual(Object.values(sentences(fewer)).map(list => list.length), without.map(n => n + 1));
    assert.match(last(fewer)[0], /WebP files are typically 12 to 20% smaller than .* JPEG files 25 to 31%, and PNG files 40%\.$/);
    assert.match(last(fewer)[1], /WebPは12〜20%、JPEGは25〜31%、PNGは40%小さくなります/);
    assert.match(last(more)[0], /is 0% to \+10% for WebP, −31% to −25% for JPEG/);
    assert.match(last(more)[1], /WebPが0%〜\+10%/);
});

test("bytes at the same quality of made-up curves", () => {
    const curve = [[1000, 50, 3], [2000, 70, 2], [4000, 90, 1]], part = (list, by) => list.map(([bytes, ...scores]) => [bytes * by, ...scores]), close = (a, b) => assert(Math.abs(a - b) < 1e-9, `${a} instead of ${b}`);
    const up = p => p[1], down = p => -p[2];
    for (const score of [up, down]) close(ratio(part(curve, .8), curve, score), .8);
    // Only the scores count that both reach, in any order, and settings with other scores change nothing.
    close(ratio(part([[1000 * Math.SQRT2, 60], [2000 * Math.SQRT2, 80]], .8), [...curve].reverse(), up), .8);
    assert.equal(ratio([[100, 10], [200, 20]], curve, up), null);
    // The last two are equally good, so the line ends at the smaller one.
    close(ratio([[1000, 50], [2000, 70], [2000 * Math.SQRT2, 90], [4000, 90]], curve, up), 2 ** -.125);
});

test("pixels without loss may only differ where nobody sees it", () => {
    const picture = (...data) => ({ info: { width: data.length / 4, height: 1 }, data });
    assert.equal(distance(picture(9, 9, 9, 255), picture(9, 9, 9, 255)), 0);
    assert.equal(distance(picture(9, 9, 9, 255), picture(9, 11, 9, 255)), 2);
    assert.equal(distance(picture(0, 0, 0, 0), picture(255, 255, 255, 0)), 0);
    assert.equal(distance(picture(0, 0, 0, 1), picture(255, 0, 0, 1)), 1);
    assert.equal(distance(picture(0, 0, 0, 1), picture(0, 0, 0, 2)), Infinity);
    assert.equal(distance(picture(0, 0, 0, 1), picture(0, 0, 0, 1, 0, 0, 0, 1)), Infinity);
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
    for (const [name, wanted] of Object.entries({ png_places_apart: "read", vp8_more: "read", put_pixels: "read", resize_rows: "reduce", vp8_add: "write" })) assert.equal(stage(name), wanted, name);
    // Macros make these names.
    for (const [name, wanted] of Object.entries({ colors_and_cache_large: "read", plain_with_green: "read", add_columns_6: "reduce", compare_bytes: "write" })) assert.equal(stage(name), wanted, name);
    // Their callers say what these are for.
    for (const name of ["emmalloc_memalign", "copy_pixels"]) assert.equal(stage(name), undefined, name);
});

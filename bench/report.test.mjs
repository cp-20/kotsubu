import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { overview } from "./overview.mjs";
import { picture, prepare, render, sentences } from "./report.mjs";
import { facts, line, median, percent, quantile, rows, share, timed } from "./stats.mjs";

const reference = JSON.parse(readFileSync(new URL("results/reference.json", import.meta.url), "utf8")), data = prepare(reference);

/** Open the page and run its script. */
async function open(data, look) {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        let frames = 0;
        const { document } = window, files = [], context = { document, requestAnimationFrame: run => run(1e4 * frames++), innerWidth: 1200, innerHeight: 900, devicePixelRatio: 1, addEventListener: window.addEventListener.bind(window), getComputedStyle: window.getComputedStyle.bind(window),
            matchMedia: window.matchMedia.bind(window), ResizeObserver: class { observe() {} }, Blob: class { constructor([text]) { files.push(text); } }, URL: { createObjectURL: () => "blob:", revokeObjectURL() {} } };
        document.write(render(data));
        runInNewContext(document.querySelector('script[type="module"]').textContent, context);
        assert.doesNotMatch(document.querySelector("main").textContent, /undefined|NaN|\bnull\b|\[object|Infinity/);
        look({ window, document, files, all: (selector, root = document) => [...root.querySelectorAll(selector)] });
    } finally {
        await window.happyDOM.close();
    }
}

/** Made-up results: two photos, one of which only Kotsubu converts, a screenshot and an animation */
function made() {
    const picture = (id, kind, more) => ({ id: `${kind}/${id}`, kind, title: `Picture ${id}`, author: "Somebody", license: "https://creativecommons.org/licenses/by-sa/4.0/", page: "https://example.com/" + id, format: "jpeg", w: 1000, h: 800, bytes: 1e5, ...more });
    const at = (k, o) => ({ ...(k && { k }), ...(o && { o }) });
    return prepare({
        date: "2026-12-29", commit: "0", version: "9.9.9", other: { name: "another", version: "1.2.3" }, cpu: ["A CPU"], cloud: { factor: 2, low: 1.8, high: 2.3, date: "2026-12-28" },
        worker: { k: 3.9e6, kLite: 1.5e6, o: 7e6 }, first: { k: 7, o: 100 }, start: { k: 157, o: 102 },
        pictures: [
            picture(1, "photos", { s360: { ...at([4, 10_000, 80, 6e6], [40, 20_000, 70, 3e7]), fast: [3, 11_000] }, s1000: at([8, 50_000, 80, 6e6], [90, 40_000, 75, 3e7]) }),
            picture(2, "photos", { s360: { ...at([6, 10_000, 78, 6e6]), fast: [4.9, 11_000] }, s1000: at([9, 50_000, 80, 6e6]), errors: { o: "TIMEOUT" } }),
            picture(3, "screens", { format: "png", s360: at([2, 5_000, 90, 6e6], [4, 5_000, -50, 3e7]), s1000: at([3, 9_000, 90, 6e6], [20, 9_000, 80, 3e7]) }),
            picture(4, "recordings", { format: "gif", frames: 20, s360: at([20, 50_000, null, 9e6], [2000, 60_000, null, 9e8]), s1000: at([30, 60_000, null, 9e6], [3000, 60_000, null, 9e8]) }),
        ],
        table: [{ width: 128, format: "webp", kind: "photos", k: 1, o: 20, kBytes: 3000, oBytes: 3500 }],
    });
}

test("the published files show the reference", () => {
    assert.equal(readFileSync("docs/index.html", "utf8"), render(data), "Run npm run bench:report");
    assert.equal(readFileSync("docs/comparison.svg", "utf8"), picture(data));
    const known = new Set(rows.flatMap(r => r.kinds));
    for (const p of data.pictures) {
        assert(known.has(p.kind), `${p.id} is in no row of the page`);
        for (const key of ["title", "author", "license", "page", "format", "w", "h", "bytes"]) assert(p[key], `${p.id} has no ${key}`);
        for (const size of ["s360", "s1000"]) for (const who of ["k", "o"]) assert(p[size][who] || p.errors?.[who], `${p.id}: neither a result nor an error of ${who} (${size})`);
    }
});

test("both READMEs give the numbers of the reference", () => {
    for (const [file, wanted] of Object.entries(sentences(data))) {
        const text = readFileSync(file, "utf8").replace(/\s+/g, " ");
        for (const sentence of wanted) assert(text.includes(sentence), `${file} should say: ${sentence}`);
    }
    // Each number that they name has to change a sentence of both.
    const each = (size, who, i, by) => copy => copy.pictures.forEach(p => { if (p[size][who]) p[size][who][i] *= by; }), changes = [
        copy => copy.version = "9.9.8", copy => copy.other.name = "a third", copy => copy.cloud.factor *= 3, copy => copy.pictures.pop(),
        ...["s360", "s1000"].flatMap(size => ["k", "o"].flatMap(who => [0, 1, 2].map(i => each(size, who, i, 1.5)))),
    ];
    for (const change of changes) {
        const copy = made();
        change(copy);
        for (const [file, wanted] of Object.entries(sentences(copy))) assert.notDeepEqual(wanted, sentences(made())[file], `${file}: ${change}`);
    }
});

test("the page is one file, and no text of a picture ends its script", () => {
    const fake = made();
    fake.pictures[0].title = "</script><p>test</p>";
    assert.doesNotMatch(render(data), /<script [^>]*src=|<link |<iframe|<img|fetch\(|@import|\burl\((?!data:)/i);
    assert(!render(fake).includes(fake.pictures[0].title));
});

test("the page shows all kinds and all numbers at once", async () => {
    await open(data, ({ document, files, all }) => {
        const used = rows.filter(r => data.pictures.some(p => r.kinds.includes(p.kind)));
        assert.equal(all("#panels > .name").length, 2 + used.length);
        for (const panel of all("#panels > .panel")) assert.equal(all(".pair", panel).length, 2 + used.length);
        assert.equal(all("#panels > .panel").length, 5);
        assert.equal(all("#kinds > .kind").length, used.length);
        assert.equal(all(".limit").length, 5);
        assert.equal(document.getElementById("clock").textContent, "10.0 ms", "the grains stop at the limit");
        // The highest share comes first, and the title names the first and the last.
        const shares = all(".kind strong").map(e => parseInt(e.textContent)), title = document.getElementById("kinds-title").textContent;
        assert.deepEqual(shares, shares.toSorted((a, b) => b - a));
        assert(title.startsWith(`From ${shares[0]}% of `) && title.includes(` to ${shares.at(-1)}% of `), title);
        assert.match(document.querySelector(".next").textContent, /^Not in a Worker\?On a server, /);
        assert.equal(all("select, input").length, 0, "nothing has to be chosen before it's visible");
        const list = all("details").at(-1);
        list.open = true;
        list.dispatchEvent(new document.defaultView.Event("toggle"));
        assert.equal(all("#all tr").length, 1 + data.pictures.length);
        document.getElementById("csv").click();
        assert.equal(files[0].trimEnd().split("\n").length, 1 + data.pictures.length);
    });
});

test("numbers of made-up results", async () => {
    const small = timed(made()), text = (document, selector) => document.querySelector(selector).textContent;
    // The photo that only Kotsubu converts counts as too slow for the other package, but in no median.
    assert.equal(share(small, "k", 10), .5);
    assert.equal(share(small, "o", 10), .25);
    const photos = line(rows[0], small);
    assert.deepEqual([photos.time, photos.size, photos.looks, photos.fits, photos.refused], [{ k: 8, o: 80 }, { k: 10_000, o: 20_000 }, { k: 80, o: 70 }, { k: .5, o: 0 }, { k: 0, o: 1 }]);
    assert.equal(line(rows.find(r => r.id === "recordings"), small).looks, undefined);
    assert.equal(line(rows.find(r => r.id === "drawings"), small), undefined);
    assert.deepEqual([facts(small).faster, facts(small).looks], [10, { k: 85, o: 10 }]);
    await open(made(), ({ document, all }) => {
        assert.match(text(document, "h1"), /^50% of the pictures/);
        assert.deepEqual(all(".jar .big").map(e => e.textContent), ["50%", "25%"]);
        assert.deepEqual(all(".jar small").map(e => e.textContent), ["2 of 4", "1 of 4"]);
        assert.equal(text(document, "#usual-title"), "10 times as fast");
        assert.deepEqual(all(".facts .big").map(e => e.textContent), ["17%", "85", "80%"]);
        assert.match(all("#panels > .panel")[3].textContent, /not measured/);
        assert.match(all("#panels > .panel")[3].querySelector(".pair.begin").getAttribute("aria-label"), /^Photos: 80, another 70/);
        const bars = all("#panels > .panel")[3].querySelectorAll(".bar.o i");
        assert([...bars].every(i => { const v = Number(i.parentNode.style.getPropertyValue("--v")); return v >= 0 && v <= 1; }), "a score below 0 has no bar");
        assert.match(text(document, "#budget-note"), /75% of the pictures fit into 10 ms instead of 50%/);
        assert(!document.getElementById("pairs-part"));
        assert.match(text(document, "#kinds-note"), /Kotsubu refuses 0 of the pictures.* another 1\. They/);
    });
    const image = "data:image/webp;base64,UklGRg==", more = made();
    more.pairs = [{ ...more.pictures[2], scores: [90, -50], bytes: [5000, 5000], source: image, k: image, o: image }];
    more.writers = { count: 3, webp: [-.3, -.2, -.1] };
    await open(more, ({ document, all }) => {
        assert.deepEqual(all("#pairs figcaption").map(e => e.textContent), ["90points, 5 KB", "-50points, 5 KB"]);
        assert.match(text(document, "#pairs .about"), /by Somebody, CC BY-SA 4\.0/);
        assert.match(text(document, "#method"), /typically 20% smaller at the same score/);
    });
});

test("the picture for the READMEs has a grain for each picture", () => {
    const svg = overview(made());
    assert.match(svg, /<title>50% of 4 pictures take less than 10 ms with Kotsubu, and 25% with another\./);
    assert.doesNotMatch(svg, /undefined|NaN/);
    // Two trays with 4 holes each, 2 grains of ours and 1 of the other. A full row of the reference is only a link to its path.
    const [, drawn] = svg.split("</defs>");
    assert.equal(drawn.match(/M[-\d.]+ [-\d.]+l/g).length, 4 + 2 + 4 + 1);
    assert(picture(data).length < 40_000);
});

test("quantiles and shares", () => {
    assert.equal(median([3, 1, 2, 10]), 2.5);
    assert.equal(quantile([0, 10], .8), 8);
    // Never rounded to all or nothing
    assert.deepEqual([1, .999, .5, .001, 0].map(percent), ["100%", "99%", "50%", "1%", "0%"]);
});

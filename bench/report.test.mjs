import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { alike, automatic } from "./first.mjs";
import { overview } from "./overview.mjs";
import { automatic as equal, bytesAt } from "./quality.mjs";
import { limits, others, picture, prepare, render, sentences, start, updated } from "./report.mjs";
import { facts, formats, line, median, percent, quantile, rows, share, timed, times } from "./stats.mjs";

const reference = JSON.parse(readFileSync(new URL("results/reference.json", import.meta.url), "utf8")), data = prepare(reference), bundle = JSON.parse(readFileSync(new URL("results/bundle.json", import.meta.url), "utf8"));

/** Open the page and run its script. */
async function open(data, look) {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true }, width: 1200 });
    try {
        let frames = 0;
        const { document } = window, files = [], context = { document, location: { hash: "" }, requestAnimationFrame: run => run(1e4 * frames++), innerWidth: 1200, innerHeight: 900, devicePixelRatio: 1, addEventListener: window.addEventListener.bind(window), getComputedStyle: window.getComputedStyle.bind(window),
            matchMedia: window.matchMedia.bind(window), ResizeObserver: class { observe() {} }, Blob: class { constructor([text]) { files.push(text); } }, URL: { createObjectURL: () => "blob:", revokeObjectURL() {} } };
        document.write(render(data));
        const all = (selector, root = document) => [...root.querySelectorAll(selector)], text = (selector, root = document) => root.querySelector(selector).textContent.replace(/\s+/g, " ").trim();
        // All numbers are there before the script runs.
        assert.doesNotMatch(document.body.textContent.split('{"version"')[0], /undefined|NaN|\bnull\b|\[object|Infinity/);
        runInNewContext(document.querySelector('script[type="module"]').textContent, context);
        look({ window, document, files, all, text });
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
            picture(1, "photos", { s360: { ...at([4, 10_000, 80, 6e6], [40, 20_000, 70, 3e7]), fast: [3, 11_000], k80: [12_000, 82] }, auto: { k: [5900, 78, "avif"], o: [10_000, 12_000, 70, 60_000], usual: [8000, 76] }, s1000: at([8, 50_000, 80, 6e6], [90, 40_000, 75, 3e7]) }),
            picture(2, "photos", { s360: { ...at([6, 10_000, 78, 6e6]), fast: [4.9, 11_000] }, s1000: at([9, 50_000, 80, 6e6]), errors: { o: "TIMEOUT" } }),
            picture(3, "screens", { format: "png", s360: { ...at([2, 5_000, 90, 6e6], [4, 5_000, -50, 3e7]), k80: [5000, 90] }, auto: { k: [3000, 80, "webp"], o: [4000, null, 60, 9000], usual: [3000, 70] }, s1000: at([3, 9_000, 90, 6e6], [20, 9_000, 80, 3e7]) }),
            picture(4, "recordings", { format: "gif", frames: 20, s360: { ...at([20, 40_000, null, 9e6], [2000, 100_000, null, 9e8]), k80: [50_000, null] }, s1000: at([30, 60_000, null, 9e6], [3000, 60_000, null, 9e8]) }),
        ],
        table: [{ width: 128, format: "webp", kind: "photos", k: 1, o: 20, kBytes: 3000, oBytes: 3500 }],
    });
}

test("the published files show the reference", () => {
    for (const [file, text] of [["index.html", start(data)], ["numbers.html", render(data)], ["compare.html", others()]]) assert(readFileSync(`docs/${file}`, "utf8") === text, `docs/${file} is old: run npm run bench:report`);
    assert.equal(readFileSync("docs/comparison.svg", "utf8"), picture(data));
    const known = new Set(rows.flatMap(r => r.kinds));
    for (const p of data.pictures) {
        assert(known.has(p.kind), `${p.id} is in no row of the page`);
        assert.doesNotMatch(p.title + p.author, /&#?\w+;/, `${p.id} has a name for HTML`);
        for (const key of ["title", "author", "license", "page", "format", "w", "h", "bytes"]) assert(p[key], `${p.id} has no ${key}`);
        for (const size of ["s360", "s1000"]) for (const who of ["k", "o"]) assert(p[size][who] || p.errors?.[who], `${p.id}: neither a result nor an error of ${who} (${size})`);
    }
});

test("both READMEs give the numbers of the reference", () => {
    for (const [file, wanted] of Object.entries(sentences(data))) {
        const text = readFileSync(file, "utf8").replace(/\s+/g, " ");
        for (const sentence of wanted) assert(sentence instanceof RegExp ? sentence.test(text) : text.includes(sentence), `${file} should say: ${sentence}`);
    }
    // Each number that they name has to change a sentence of both.
    const each = (size, who, i, by) => copy => copy.pictures.forEach(p => { if (p[size][who]) p[size][who][i] *= by; if (p[size].k80 && who === "k" && i === 1) p[size].k80[0] *= by; }), said = data => sentences(data, null), changes = [
        copy => copy.version = "9.9.8", copy => copy.other.name = "a third", copy => copy.cloud.factor *= 3, copy => copy.pictures.pop(),
        ...["k", "o"].flatMap(who => [each("s1000", who, 0, 1.5), ...[0, 1, 3].map(i => each("s360", who, i, 1.5)), copy => copy.pictures.forEach(p => { if (p.auto) (who === "k" ? p.auto.usual : p.auto.o)[0] *= 1.5; })]),
    ];
    for (const change of changes) {
        const copy = made();
        change(copy);
        for (const [file, wanted] of Object.entries(said(copy))) assert.notDeepEqual(wanted, said(made())[file], `${file}: ${change}`);
    }
});

test("the limits have the numbers of the reference", () => {
    const text = readFileSync("docs/limits.md", "utf8").replace(/\s+/g, " ");
    for (const wanted of limits(data)) assert(text.includes(wanted), `docs/limits.md should say: ${wanted}`);
    // The made-up ones take 8, 12, 4 and 40 ms.
    assert.deepEqual(limits(made()).slice(0, 3), ["By our estimate, 50 % of the 4 public pictures of", "of at most 360 × 360 pixels, and 25 % with at most 1000 × 1000:", "| Photos as JPEG, up to 4 megapixels | 1 of 2 | 0 of 2 | The size of the file. For the small result, 1 of 2 up to 0.5 MB fit, none of the 0 up to 1 MB, and none of the 0 larger ones |"]);
});

test("new numbers go into the documents, and nothing else changes", () => {
    const text = "By our estimate,\n68% of 1,649 pictures fit.\nMore.\n\n| Speed | **11×** | – |\n| Memory | **−77%** | 3× |\n";
    assert.equal(updated(text, ["By our estimate, 7% of 12 pictures fit.", "| Speed | **9.5×** | 2× |"]), text.replace("68%", "7%").replace("1,649", "12").replace("**11×** | –", "**9.5×** | 2×"));
    assert.equal(updated(text, ["68% of 1,649 pictures fit.", "With both, 80% do."]), text.replace("fit.", "fit.\nWith both, 80% do."), "a new sentence comes behind the one before it");
    assert.throws(() => updated(text, ["Nobody said this about 3 pictures."]), /No place/);
    // The published documents are finished.
    for (const [file, wanted] of [...Object.entries(sentences(data)), ["docs/limits.md", limits(data)]]) { const is = readFileSync(file, "utf8"); assert.equal(updated(is, wanted), is, file); }
});

test("format and quality auto next to files that look as good", async () => {
    // Between 100 and 400 bytes, the middle of the points is at 200.
    const curve = [[100, 60], [400, 80]], at = p => p[1];
    assert.deepEqual([70, 60, 80, 81, 59].map(v => { const n = bytesAt(curve, v, at); return n && Math.round(n); }), [200, 100, 400, null, null]);
    // Our WebP file has 95 points, so the one with `accept` is the worse one, up to those.
    const row = (points, exact, format = "avif", usual = 95) => equal({ webp: { other: curve }, auto: { kotsubu: [150, points, 1, format], usual: [120, usual, 1], avif: [[90, 50], [160, 75]], webp: [[800, 90]], exact } });
    // Between the qualities 35 and 50 of the first two points, 70 points are in the middle.
    assert.deepEqual(row(70, 900), { usual: [120, 95], k: [150, 70, "avif"], o: [200, 143, 43, 900] });
    assert.deepEqual(row(100, 900, "webp", 70).o, row(70, 900).o, "the worse one of ours counts");
    assert.deepEqual(row(100, 900, "webp", 100).o, [900, null, null, 900], "only a file without losses looks as good");
    assert.deepEqual(row(90, 900).o.slice(0, 2), [800, null], "the best file with losses counts, too");
    assert.equal(row(70, 120).o[0], 120, "a file without losses can be the smallest");
    assert.equal(row(50, 900).o[0], null, "nobody knows the size below the lowest quality");
    const some = made(), [photo, , screen, film] = some.pictures;
    photo.s360.auto = [4.5, 6000, "avif"]; photo.s360.avif = [300, 12_000]; screen.s360.auto = [6, 3000, "webp"]; film.s360.auto = [20, 50_000, "avif"];
    const auto = automatic(timed(some), 2);
    assert.deepEqual({ ...auto, bytes: auto.bytes.map(v => +v.toFixed(3)), avifs: +auto.avifs.toFixed(2) }, { count: 2, bytes: [.67, 1, 1.2], avifs: 1.03, time: [9, 600], within: [.25, .25, 0], picked: .5 });
    // Without a quality: the photo has 80 % of the bytes, the screenshot 75 % and the animation, which has no points, 50 % with quality 80, and not 40 %.
    assert.deepEqual(alike(timed(some)), { count: 2, bytes: .75, points: 73, good: 1, least: 70, quality: 65, without: 5.25 });
    assert.equal(automatic(timed(some).map(p => ({ ...p, auto: undefined })), 2), undefined);
    await open(some, ({ document, all, text }) => {
        assert.equal(text("#files h2"), "File size 25% smaller at the same look");
        assert.deepEqual(all("#files .race").map(r => all(".big", r).map(e => e.textContent)), [["75%", "67%", "100%", "120%"]]);
        assert.deepEqual(all("#files .race b").map(e => e.textContent), ["Kotsubu", "Kotsubu with accept", "another", "another"]);
        assert.match(text("#files"), /AVIF files that are 103% larger, but the usual one takes 600 ms instead of 9\.0 ms/);
        assert.match(document.body.textContent, /usually 5\.3 times as large as ours/);
        assert.match(text("#files"), /Our usual file has 73, 1 of 2 have at least 71, and the worst one has 70\./);
        assert.deepEqual(all("#files .formats strong").map(e => e.textContent), ["−20%", "−25%", "−50%"]);
        // Always open, and with only a line for each format
        const last = all("main section").at(-1);
        assert.equal(all(":scope > .scroll tr", last).length, 2 + 4);
        assert.match(text(":scope > .scroll", last), /JPEG\D*82\D*70\D*12,000\D*20,000\D*−40%/);
    });
    assert(sentences(some, null)["README.md"].some(s => String(s).includes('gives AVIF files, 25% do. A still picture then usually takes 33% fewer bytes than a WebP file of another that looks as good. An AVIF file of that one takes 600 ms.')));
});

test("the page with the numbers is one file, and no text of a picture ends its script", () => {
    const fake = made();
    fake.pictures[0].title = "</script><p>test</p>";
    assert.doesNotMatch(render(data), /<script [^>]*src=|<link |<iframe|<img src="(?!data:)|fetch\(|@import|\burl\((?!data:)/i);
    assert(!render(fake).includes(fake.pictures[0].title));
});

test("speed, memory, file size and bundle size have the same parts: everything first, and then each format", async () => {
    await open(data, ({ document, files, all, text }) => {
        assert.deepEqual(all(".measure").map(m => m.id), ["speed", "memory", "files", "bundle"]);
        const named = has => formats.filter(f => data.pictures.some(p => p.format === f.id && has(p))).map(f => f.name), used = named(() => true);
        // A Worker has an entry instead of a format. Animations have no score, so nobody knows which of their AVIF files look the same.
        const names = { files: named(p => p.auto || p.frames > 1), bundle: bundle.rows.map(r => r.about) };
        for (const m of all(".measure")) {
            // Both packages have two formats for the same look, WebP and AVIF.
            const count = name => m.id === "files" && name !== "GIF" ? 4 : 2;
            assert.deepEqual(all(".race", m).map(r => all(":scope > div", r).length), [count()]);
            assert.deepEqual(all(".formats p b", m).map(e => e.textContent), names[m.id] ?? used);
            for (const row of all(".formats > div", m)) assert.equal(all(".bar", row).length, count(text("b", row)));
        }
        assert.deepEqual(all(".numbers a").map(a => a.getAttribute("href")), ["#speed", "#memory", "#files", "#files", "#bundle"]);
        // What isn't good yet comes behind all measures.
        const order = all("main > *").map(e => e.id || e.className || e.localName), weak = order.findIndex((_, i) => all("main > *")[i].querySelector(".cons"));
        assert(weak > order.indexOf("bundle") && weak < order.indexOf("next"));
        assert.match(text(".cons"), /AVIF files need more than the free 10 ms/);
        assert.equal(all("select, input").length, 0, "nothing has to be chosen before it's visible");
        const list = document.getElementById("list");
        list.open = true;
        list.dispatchEvent(new document.defaultView.Event("toggle"));
        assert.equal(all("#all tr").length, 1 + data.pictures.length);
        document.getElementById("csv").click();
        assert.equal(files[0].trimEnd().split("\n").length, 1 + data.pictures.length);
    });
});

test("numbers of made-up results", async () => {
    const small = timed(made());
    // The bundles aren't made up.
    const upload = `Bundle size ${times(bundle.other.gzip / bundle.rows[0].gzip)} times smaller`;
    // The photo that only Kotsubu converts counts as too slow for the other package, but in no median.
    assert.equal(share(small, "k", 10), .5);
    assert.equal(share(small, "o", 10), .25);
    const photos = line(rows[0], small);
    assert.deepEqual([photos.time, photos.size, photos.looks, photos.fits, photos.refused], [{ k: 8, o: 80 }, { k: 10_000, o: 20_000 }, { k: 80, o: 70 }, { k: .5, o: 0 }, { k: 0, o: 1 }]);
    assert.equal(line(rows.find(r => r.id === "recordings"), small).looks, undefined);
    assert.equal(line(rows.find(r => r.id === "drawings"), small), undefined);
    assert.deepEqual([facts(small).faster, facts(small).looks], [10, { k: 85, o: 10 }]);
    await open(made(), ({ document, all, text }) => {
        const row = (id, name) => all(`#${id} .formats > div`).find(e => e.querySelector("b").textContent === name)?.textContent;
        assert.equal(text("h1"), "10 times as fast, and 25% smaller at the same look");
        assert.deepEqual(all(".measure h2").map(e => e.textContent), ["Speed 10 times as fast", "Memory 20% of it", "File size 25% smaller at the same look", upload]);
        // Each picture is compared with itself.
        assert.equal(row("speed", "JPEG"), "JPEGphotos8.0 ms80 ms10×");
        assert.equal(row("speed", "GIF"), "GIFrecordings40 ms4.0 s100×");
        assert.equal(row("memory", "JPEG"), "JPEGphotos6.0 MB30 MB−80%");
        assert.equal(row("files", "JPEG"), "JPEGphotos80%59%100%120%−20%");
        assert.equal(row("files", "GIF"), "GIFrecordings50%100%−50%");
        assert(all(".bar, .race div").every(i => { const v = Number(i.style.getPropertyValue("--v") || 0); return v >= 0 && v <= 1; }), "each bar is between nothing and all");
        assert.match(document.body.textContent, /50% of the pictures fit into the free plan.*With another, 25% fit.*With effort: "fast", 75% fit/s);
        assert.match(text(".cons"), /The Worker takes longer to start.*314 ms instead of 204 ms/);
        assert.doesNotMatch(text(".cons"), /AVIF|refuses/);
        assert.equal(all(".pairs").length, 0);
    });
    const image = "data:image/webp;base64,UklGRg==", more = made(), pair = { ...more.pictures[2], scores: [90, -50], bytes: [5000, 5000], source: image, k: image, o: image };
    more.pairs = [pair, { ...pair, kind: "photos" }];
    // Slower, larger and with more memory: the page says so.
    for (const p of more.pictures) if (p.s360.o) p.s360.k = [p.s360.o[0] * 2, p.s360.o[1] * 2, p.s360.o[2], p.s360.o[3] * 2];
    for (const p of more.pictures) if (p.auto) p.auto.usual[0] = 2 * p.auto.o[0];
    more.pictures.push({ ...more.pictures[0], id: "photos/9", s360: { o: [40, 20_000, 70, 3e7] } });
    await open(more, ({ all, text }) => {
        assert.deepEqual(all(".measure h2").map(e => e.textContent), ["Speed 160 ms instead of 80 ms", "Memory 100% more", "File size 100% larger at the same look", upload]);
        assert.match(text("#speed .formats"), /2\.0× slower/);
        assert.match(text(".cons"), /JPEG files are still slow.*PNG files are still slow.*Kotsubu refuses 1 of the pictures/);
        assert.deepEqual(all(".pairs figcaption").map(e => e.textContent), ["5.0 KB90 points", "5.0 KB-50 points", "5.0 KB90 points", "5.0 KB-50 points"]);
        assert.match(text(".pairs .about"), /by Somebody, CC BY-SA 4\.0/);
    });
});

test("the picture for the READMEs has the numbers and the tiles of the front page", () => {
    const svg = overview(made());
    assert.match(svg, /<title>10 times as fast, and 25% smaller at the same look\. The usual picture takes 8\.0 ms with Kotsubu and 80 ms with another\. Memory: 6\.0 MB instead of 30 MB\. /);
    assert.doesNotMatch(svg, /undefined|NaN/);
    // One second has 125 usual pictures of ours, and 13 of the other.
    assert.deepEqual([...svg.matchAll(/class="tiles (\w)" d="([^"]*)"/g)].map(([, who, d]) => [who, d.match(/M/g).length]), [["k", 125], ["o", 13]]);
    assert(picture(data).length < 40_000);
});

test("quantiles and shares", () => {
    assert.equal(median([3, 1, 2, 10]), 2.5);
    assert.equal(quantile([0, 10], .8), 8);
    // Never rounded to all or nothing
    assert.deepEqual([1, .999, .5, .001, 0].map(percent), ["100%", "99%", "50%", "1%", "0%"]);
});

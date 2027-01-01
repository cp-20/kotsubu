import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { compare } from "./compare.mjs";
import { kindsOf } from "./parts.mjs";
import { others } from "./report.mjs";

/** Made-up results: Kotsubu is fast with a photo and slow with an AVIF file, and it refuses an animation. */
function made() {
    const row = (id, format, k, s, f, more) => ({ id: id + "/1", kind: id, format, s360: { k, s, f, process: 80, fast: 9, ffmpeg: 30, memory: k && [10, 20, 40] }, s1000: { k, s, f, memory: null }, ...more });
    const change = (time, bytes) => [time, bytes, 1], less = v => ({ s: v, sfast: v, sbest: v, f: v, fbest: v });
    const changes = { "webp/80/effort=fast": change(.95, 1.02), "webp/80/effort=small": change(1.3, .98), "webp/80/lossless=true": change(1.2, 8), "jpeg/80/effort=small": change(1.001, 1), "webp/80/before": change(1.1, .8), "jpeg/80/before": change(.9, 1), "png/100/before": change(1, .9) };
    const same = { k: [2, 100], "k-lossless": [3, 1000], "k-lossless-small": [4, 990], "s-lossless": [90, 960], "s-lossless-best": [1200, 900] };
    return {
        date: "2026-12-29", version: "9.9.9", cpu: ["AMD EPYC 9V74 80-Core Processor"], node: "v24.0.0", sharp: { version: "1.0.0", vips: "8.0", webp: "1.6.0", threads: 1 }, ffmpeg: { version: "9.1", build: "n9.1", source: "https://example.com/ffmpeg" },
        server: { cpus: 4, start: { kotsubu: [80, 60, 1], sharp: [110, 100, 1], ffmpeg: [40, 35, 1], "kotsubu, warmUp": [150, 130, 1] }, rate: { kotsubu: 500, sharp: 100, "sharp-threads": 90, ffmpeg: 50 }, memory: { kotsubu: { usual: 8, most: 30 }, sharp: { usual: 24, most: 40 } }, installed: { kotsubu: 6e6, sharp: 2e7, ffmpeg: 1.8e8 } },
        whole: [row("photos", "jpeg", [2, 2, 100, 80, 82], [20, 20, 110, 79, 79], [30, 30, 120, 78, 78]), row("photos-avif", "avif", [120, 120, 100, 80, 82], [50, 50, 100, 79, 79], [25, 25, 100, 78, 78]), row("recordings", "gif", null, [50, 50, 100, null, null], [60, 60, 100, null, null])],
        // The second one has no WebP files with the same score, so it's in no median of them.
        equal: { 360: [{ id: "photos/1", kind: "photos", format: "jpeg", webp: { ...less(-.1), fbest: -.05 }, jpeg: less(-.2), png: less(-.1), lossless: less(.04) }, { id: "photos/2", kind: "photos", format: "jpeg", webp: less(null), jpeg: less(null), png: less(-.1), lossless: less(.04) }] },
        options: [{ id: "photos/1", kind: "photos", changes, same }],
    };
}
const weakest = page => page.slice(page.indexOf("What isn’t good yet"), page.indexOf("All numbers"));
const text = html => html.replace(/<(style|script)\b.*?<\/\1>/gs, "").replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").replaceAll("&quot;", '"');

test("the second page is made from the published numbers", { skip: !others() }, () => {
    assert(existsSync("docs/compare.html") && readFileSync("docs/compare.html", "utf8") === others(), "Run npm run bench:report");
    assert.doesNotMatch(text(others()), /undefined|NaN|\bnull\b|\[object|Infinity/);
});

test("speed, memory, quality and file size: everything first, and then each format", () => {
    const page = text(compare(made(), null));
    assert.doesNotMatch(page, /undefined|NaN|\bnull\b|\[object|Infinity/);
    // Slower with AVIF, so the usual picture is 5.2 times as fast as the median of both files.
    assert.match(page, /On a server, 5\.2 times as fast as sharp and FFmpeg/);
    assert.match(page, /a second is enough for 500 pictures, 100 with sharp and 50 with FFmpeg/);
    assert.match(page, /Speed 5\.2 times as fast .*JPEG photos 2\.0 ms 20 ms 30 ms 10× AVIF photos 120 ms 50 ms 25 ms 4\.8× slower/);
    assert.match(page, /Memory 50% less .*To install, it’s 6\.0 MB, instead of 20 MB for sharp and 180 MB for FFmpeg.*Kotsubu 10 MB sharp 21 MB FFmpeg 42 MB JPEG photos 10 MB 21 MB 42 MB −50%/);
    assert.match(page, /Quality About the same .*JPEG photos 81 79 78 \+2/);
    assert.match(page, /File size 5 to 10% smaller .*Kotsubu 90% sharp 100% FFmpeg 95% JPEG photos 90% 100% 95% −5%/);
    assert.match(page, /Memory by kind of picture Median .*Photos 10 MB 21 MB 42 MB – – –/);
    // Without the memory of each picture, that part is missing, and not wrong.
    const less = made(); for (const p of less.whole) delete p.s360.memory;
    assert.doesNotMatch(compare(less, null), /id="memory"|href="#memory"|Memory by kind|The memory is/);
});

test("the end says who is better at what, whoever that is", () => {
    const page = text(compare(made(), null)), weak = weakest(page), other = made();
    assert.match(weak, /AVIF files are still slow Better: FFmpeg or sharp 25 ms with FFmpeg and 50 ms with sharp, instead of 120 ms/);
    assert.match(weak, /Some files are refused Better: sharp or FFmpeg Kotsubu refuses 1 of the pictures: 1 [a-zA-Z ]+/);
    assert.match(weak, /Lossless WebP files are 4% larger .* But one takes 3\.0 ms, and libwebp needs 90 ms or more/);
    assert.match(weak, /One process for each picture Better: FFmpeg 35 ms with the start of FFmpeg, instead of 60 ms for Node\.js with Kotsubu/);
    assert.doesNotMatch(weak, /JPEG files|Details of|small text/i);
    // Lower with one reference is only another way to reduce, and lower with both is worse.
    other.whole[0].s360.k = [2, 2, 100, 70, 90];
    assert.doesNotMatch(text(compare(other, null)), /Details of/);
    other.whole[0].s360.k = [2, 2, 100, 70, 71];
    assert.match(text(compare(other, null)), /Details of photos Better: sharp or FFmpeg They score 79 with sharp and 78 with FFmpeg, instead of 70/);
    const some = made();
    some.whole.push(...[70, 50, 81].map((v, i) => ({ ...some.whole[0], id: `photos/${i + 2}`, s360: { ...some.whole[0].s360, k: [2, 2, 100, v + 9, v + 9] } })));
    assert.match(text(compare(some, null)), /Small text in photos gets blurry Better: sharp or FFmpeg Clearly worse than with both others in 1 of 4/);
    // The other way round
    for (const p of other.equal[360]) p.lossless = { s: -.1, fbest: -.1 }, p.webp = { s: .3, fbest: .3 };
    other.whole[1].s360.k = [1, 1, 100, 80, 82];
    const turned = text(compare(other, null));
    assert.doesNotMatch(turned, /AVIF files are still slow|Lossless WebP files are|smaller at the same quality/);
    assert.match(turned, /WebP files are 30% larger/);
    // Only one format has larger files.
    const one = made(); one.equal[360].push(...[1, 2, 3].map(i => ({ ...one.equal[360][0], id: "svg/" + i, kind: "drawings", format: "svg", webp: { s: -.2, fbest: -.2 } }))); one.equal[360][0].webp = { s: -.1, fbest: .02 };
    assert.match(text(compare(one, null)), /WebP files from JPEG Better: FFmpeg Ours are 2% larger at the same quality/);
});

test("bars have the length of their number", () => {
    const many = made(), of = (id, format, k) => ({ ...many.whole[0], id: id + "/1", kind: id, format, s360: { ...many.whole[0].s360, k: [k, k, 100, 80, 82] } });
    many.whole.push(of("screens", "png", 5), { ...of("recordings", "gif", 4), s360: { ...many.whole[0].s360, k: [4, 4, 100, 80, 82], s: [2000, 2000, 100, 79, 79] } });
    const page = compare(many, null), part = page.slice(page.indexOf('id="speed"'), page.indexOf('id="memory"')), bars = [...part.matchAll(/<div class="bar (\w)( cut)?" style="--v:([\d.]+)"><i><\/i><span>([^<]*)</g)].map(([, who, cut, v, name]) => [name, Boolean(cut), Number(v)]);
    const of1 = name => bars.find(b => b[0] === name);
    // The longest one has a gap, and all others have the same scale.
    assert.deepEqual(of1("2.0 s"), ["2.0 s", true, 1]);
    assert(Math.abs(of1("120 ms")[2] / of1("30 ms")[2] - 4) < .01 && bars.filter(b => b[1]).length === 1);
    // A gap takes the last fifth of the longest bar, and without one, the longest bar is as long as there is room.
    assert.equal(of1("120 ms")[2], .8);
    assert.match(compare(made(), null), /<div class="bar k" style="--v:1\.0000"><i><\/i><span>120 ms</);
    // What isn't good for us is gray.
    const gains = [...compare(made(), null).matchAll(/<strong( class="same")?>([^<]*)</g)].map(([, gray, gain]) => [gain, !gray]);
    for (const wanted of [["10×", true], ["4.8× slower", false], ["−50%", true], ["+2", true], ["−5%", true]]) assert(gains.some(g => g[0] === wanted[0] && g[1] === wanted[1]), `${wanted} is not one of ${JSON.stringify(gains)}`);
    // The page is one file. Its numbers are there without the script.
    assert.doesNotMatch(others() ?? page, /<script [^>]*src=|<link |<iframe|@import|\burl\((?!data:)/);
    assert.doesNotMatch(page, /<script/);
});

test("tables have a cell for each column", () => {
    const page = others() ?? compare(made(), null), tables = [...page.matchAll(/<table[^>]*>(.*?)<\/table>/gs)].map(m => m[1]);
    assert(tables.length >= 5);
    for (const t of tables) {
        const [head, body] = t.split("</thead>"), first = head.match(/<tr>.*?<\/tr>/s)[0], columns = [...first.matchAll(/<th([^>]*)>/g)].reduce((n, [, a]) => n + Number(a.match(/colspan="(\d+)"/)?.[1] ?? 1), 0);
        for (const [row] of body.matchAll(/<tr>.*?<\/tr>/gs)) assert.equal(row.match(/<td/g).length, columns, row);
    }
});

test("other runtimes are multiples of the first one", () => {
    const one = (id, name, warm, more) => ({ id, name, version: "1.0", engine: "its compiler", module: id.split("-").at(-1), compile: 100, cached: null, first: [5, null, 9], warm, memory: null, other: [], ...more });
    const list = [one("v8-usual", "Node.js", [1, null, 2], { engine: "V8" }), one("fast-usual", "Fast", [1.05, null, 2.1]), one("fast-plain", "Fast", [9, null, 18]), one("wazero-plain", "wazero", [3, null, 6]), one("go-plain", "Kotsubu for Go", [2, null, 4])], left = [{ id: "wazero-usual", why: "doesn't run: no relaxed SIMD." }, { id: "small-plain", why: "doesn't run: it has no SIMD." }];
    const page = text(compare(made(), { runtimes: list, left }));
    assert.doesNotMatch(page, /undefined|NaN|\bnull\b/);
    assert.match(page, /In Go, 2\.0 times as long as in Node\.js .*makes the same bytes everywhere\..* go get github\.com\/cp-20\/kotsubu\/go /);
    assert.match(page, /Node\.js and Fast: at most 1\.05× 1× Kotsubu for Go 2\.0× wazero 1\.0 3\.0×/);
    assert.match(page, /Not possible: small, because it has no SIMD\./);
    // A runtime with other bytes takes the promise away.
    list[1].other = [0];
    assert.doesNotMatch(text(compare(made(), { runtimes: list, left })), /same bytes/);
});

test("refused pictures are counted by what they are", () => {
    const some = (kind, count, frames) => Array.from({ length: count }, () => ({ kind, frames }));
    assert.equal(kindsOf([...some("screens", 1), ...some("drawings", 5, 1), ...some("recordings", 1, 6437), ...some("scans", 1)]), "5 SVG drawings, 1 animation and 2 others");
    assert.equal(kindsOf([...some("drawings", 1), ...some("moving", 20, 30)]), "20 animations and 1 SVG drawing");
    assert.equal(kindsOf(some("photos", 1)), "1 picture");
});

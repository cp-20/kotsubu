import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { compare } from "./compare.mjs";
import { others } from "./report.mjs";

/** Made-up results: Kotsubu is fast with a photo and slow with an AVIF file, and it refuses an animation. */
function made() {
    const row = (id, kind, k, s, f, more) => ({ id, kind, s360: { k, s, f, process: 80, fast: 9, ffmpeg: 30 }, s1000: { k, s, f }, ...more });
    const change = (time, bytes) => [time, bytes, 1], less = v => ({ s: v, sfast: v, sbest: v, f: v, fbest: v });
    const changes = { "webp/80/effort=fast": change(.95, 1.02), "webp/80/effort=small": change(1.3, .98), "webp/80/lossless=true": change(1.2, 8), "jpeg/80/effort=small": change(1.001, 1), "webp/80/before": change(1.1, .8), "jpeg/80/before": change(.9, 1), "png/100/before": change(1, .9) };
    const same = { k: [2, 100], "k-lossless": [3, 1000], "k-lossless-small": [4, 990], "s-lossless": [90, 960], "s-lossless-best": [1200, 900] };
    return {
        date: "2026-12-29", version: "9.9.9", cpu: ["AMD EPYC 9V74 80-Core Processor"], node: "v24.0.0", sharp: { version: "1.0.0", vips: "8.0", webp: "1.6.0", threads: 1 }, ffmpeg: { version: "9.1", build: "n9.1", source: "https://example.com/ffmpeg" },
        server: { cpus: 4, start: { kotsubu: [80, 60, 1], sharp: [110, 100, 1], ffmpeg: [40, 35, 1], "kotsubu, warmUp": [150, 130, 1] }, rate: { kotsubu: 500, sharp: 100, "sharp-threads": 90, ffmpeg: 50 }, memory: { kotsubu: { usual: 8, most: 30 }, sharp: { usual: 24, most: 40 } }, installed: { kotsubu: 6e6, sharp: 2e7, ffmpeg: 1.8e8 } },
        whole: [row("photos/1", "photos", [2, 2, 100, 80, 81], [20, 20, 110, 79, 78], [30, 30, 120, 78, 77]), row("photos-avif/1", "photos-avif", [120, 120, 100, 80, 81], [50, 50, 100, 79, 78], [25, 25, 100, 78, 77]), row("recordings/1", "recordings", null, [50, 50, 100, null, null], [60, 60, 100, null, null])],
        equal: { 360: [{ id: "photos/1", kind: "photos", webp: less(-.1), jpeg: less(-.2), png: less(-.1), lossless: less(.04) }] },
        options: [{ id: "photos/1", kind: "photos", changes, same }],
    };
}
const text = html => html.replace(/<(style|script)\b.*?<\/\1>/gs, "").replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").replaceAll("&quot;", '"');

test("the second page is made from the published numbers", { skip: !others() }, () => {
    assert(existsSync("docs/compare.html") && readFileSync("docs/compare.html", "utf8") === others(), "Run npm run bench:report");
    assert.doesNotMatch(text(others()), /undefined|NaN|\bnull\b|\[object|Infinity/);
});

test("the second page says who is better, whoever that is", () => {
    const page = text(compare(made(), null)), other = made();
    assert.doesNotMatch(page, /undefined|NaN|\bnull\b|\[object|Infinity/);
    // The whole page has the title of its numbers: photos are 10 times as fast, and AVIF photos aren't.
    assert.match(page, /On a server, .* sharp and FFmpeg The usual small WebP takes/);
    assert.match(page, /AVIF photos FFmpeg or sharp 25 ms with FFmpeg and 50 ms with sharp, instead of 120 ms/);
    assert.match(page, /Faster for every kind but AVIF photos .*Photos 10× AVIF photos 4\.8× slower/);
    assert.match(page, /4% larger lossless WebP files but in 3\.0 ms, and libwebp needs 90 ms or more/);
    assert.match(page, /Its files are smaller, too .*20% smaller JPEG files .*10% smaller WebP files/);
    assert.match(page, /Long animations sharp or FFmpeg Kotsubu refuses 1 of the pictures/);
    assert.match(page, /One process for each picture FFmpeg 35 ms with its start, instead of 60 ms for Node\.js with Kotsubu/);
    assert.match(page, /500 Kotsubu .* 100 sharp .* 50 FFmpeg/);
    assert.match(page, /With its fastest setting for WebP \(effort 0\), sharp takes 9\.0 ms/);
    assert.doesNotMatch(page, /Details of/);
    // Lower with one reference is only another way to reduce, and lower with both is worse.
    other.whole[0].s360.k = [2, 2, 100, 70, 90];
    assert.doesNotMatch(text(compare(other, null)), /Details of/);
    other.whole[0].s360.k = [2, 2, 100, 70, 71];
    assert.match(text(compare(other, null)), /Details of photos sharp or FFmpeg They score 79 with sharp and 78 with FFmpeg, instead of 70/);
    const some = made();
    some.whole.push(...[70, 50, 81].map((v, i) => ({ ...some.whole[0], id: `photos/${i + 2}`, s360: { ...some.whole[0].s360, k: [2, 2, 100, v + 9, v + 9] } })));
    assert.match(text(compare(some, null)), /Photos with small text sharp or FFmpeg Clearly worse with Kotsubu in 1 of 4/);
    // Larger pictures have a sentence of their own, also if it is a bad one.
    const wide = made(); wide.equal[1000] = [{ ...wide.equal[360][0], webp: { s: .02, fbest: .05 } }];
    assert.match(text(compare(wide, null)), /With at most 1000 pixels, WebP files are 2 to 5% larger, JPEG files 20% smaller, and lossless WebP files 4% larger/);
    // The other way round
    for (const p of other.equal[360]) { p.lossless.s = p.lossless.fbest = -.1; p.webp.s = p.webp.fbest = .3; }
    other.whole[1].s360.k = [1, 1, 100, 80, 81];
    const turned = text(compare(other, null));
    assert.doesNotMatch(turned, /AVIF photos (FFmpeg|sharp) or|Its files are smaller/);
    assert.match(turned, /Faster for every kind of picture/);
    assert.match(turned, /10% smaller lossless WebP files/);
    assert.match(turned, /Photos as WebP sharp or FFmpeg Kotsubu’s files are 30% larger/);
});

test("bars have the length of their number", () => {
    const many = made(), of = (id, k) => ({ ...many.whole[0], id: id + "/1", kind: id, s360: { ...many.whole[0].s360, k: [k, k, 100, 80, 81] } });
    many.whole.push(of("screens", 5), of("charts", 4), of("drawings", .2));
    const page = compare(many, null), bars = [...page.slice(page.indexOf('class="speeds"')).matchAll(/<div(?: class="(\w+)")? style="--v:([\d.]+)"><span>([^<]*)<\/span><i><\/i><b>([^<]*)×</g)].map(([, kind, v, name, times]) => [name, kind, Number(v), Number(times)]);
    // The longest one has a gap, and all others have the same scale.
    assert.deepEqual(bars, [["Drawings", "cut", 1, 100], ["Photos", undefined, .8, 10], ["Charts and icons", undefined, .4, 5], ["Screenshots", undefined, .32, 4]]);
    assert.match(page, /<div class="slow"><span>AVIF photos/, "a slower one has no bar");
    // The page is one file. Its numbers are there without the script.
    assert.doesNotMatch(others() ?? page, /<script [^>]*src=|<link |<iframe|@import|\burl\((?!data:)/);
    assert.doesNotMatch(page, /<script/);
});

test("tables have a cell for each column", () => {
    const page = others() ?? compare(made(), null), tables = [...page.matchAll(/<table[^>]*>(.*?)<\/table>/gs)].map(m => m[1]);
    assert(tables.length >= 6);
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

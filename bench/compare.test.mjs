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
const text = html => html.replace(/<style>.*<\/style>/s, "").replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").replaceAll("&quot;", '"');

test("the second page is made from the published numbers", { skip: !others() }, () => {
    assert(existsSync("docs/compare.html") && readFileSync("docs/compare.html", "utf8") === others(), "Run npm run bench:report");
    assert.doesNotMatch(text(others()), /undefined|NaN|\bnull\b|\[object|Infinity/);
});

test("the second page says who is better, whoever that is", () => {
    const page = text(compare(made(), null, "")), other = made();
    assert.doesNotMatch(page, /undefined|NaN|\bnull\b|\[object|Infinity/);
    assert.match(page, /AVIF photos take 120 ms instead of 50 ms with sharp and 25 ms with FFmpeg/);
    assert.match(page, /Lossless WebP files are 4% larger\. But one takes 3\.0 ms, and 90 ms to 1\.2 s with libwebp/);
    assert.match(page, /Long animations are most of what Kotsubu refuses \(1 of the pictures\)/);
    assert.match(page, /FFmpeg takes 30 ms with its start, and Node\.js with Kotsubu 80 ms/);
    assert.match(page, /With its fastest setting for WebP \(effort 0\), sharp takes 9\.0 ms/);
    assert.doesNotMatch(page, /lose more details/);
    // Lower with one reference is only another way to reduce, and lower with both is worse.
    other.whole[0].s360.k = [2, 2, 100, 70, 90];
    assert.doesNotMatch(text(compare(other, null, "")), /lose more details/);
    other.whole[0].s360.k = [2, 2, 100, 70, 71];
    assert.match(text(compare(other, null, "")), /Photos lose more details when Kotsubu makes them small: they score 70, 79 with sharp and 78 with FFmpeg/);
    const some = made();
    some.whole.push(...[70, 50, 81].map((v, i) => ({ ...some.whole[0], id: `photos/${i + 2}`, s360: { ...some.whole[0].s360, k: [2, 2, 100, v + 9, v + 9] } })));
    assert.match(text(compare(some, null, "")), /Photos: in 1 of 4, small details such as text come out clearly worse/);
    // Larger pictures have a sentence of their own, also if it is a bad one.
    const wide = made(); wide.equal[1000] = [{ ...wide.equal[360][0], webp: { s: .02, fbest: .05 } }];
    assert.match(text(compare(wide, null, "")), /With at most 1000, WebP files are 2 to 5% larger, JPEG files 20% smaller, and lossless WebP files 4% larger \(1 pictures\)/);
    // The other way round
    for (const p of other.equal[360]) { p.lossless.s = p.lossless.fbest = -.1; p.webp.s = p.webp.fbest = .3; }
    other.whole[1].s360.k = [1, 1, 100, 80, 81];
    const turned = text(compare(other, null, ""));
    assert.doesNotMatch(turned, /AVIF photos take|Lossless WebP files are/);
    assert.match(turned, /Photos as WebP are 30% larger than those of sharp and FFmpeg/);
});

test("bars have the length of their number", () => {
    const page = compare(made(), null, ""), section = page.slice(page.indexOf("Which option"), page.indexOf("What does 0.4.0 change?"));
    const bars = [...section.matchAll(/<div class="change ([^"]*)" style="--v:([\d.]+)">(<i><\/i>)?<span>([^<]*)</g)].map(([, kind, v, bar, label]) => ({ kind, v: Number(v), bar: Boolean(bar), label }));
    const [fast, small] = bars.filter(b => /^[+−]2%$/.test(b.label));
    assert(fast.v === small.v && fast.kind === "o" && small.kind === "k", "as much more as less");
    assert.match(bars.find(b => b.label === "+700%").kind, /cut/, "a bar that is too long has a gap");
    const update = page.slice(page.indexOf("What does 0.4.0 change?"));
    assert.match(update, /class="change k" style="--v:0\.5000"><i><\/i><span>−20%/, "the version before has a scale up to 40%");
    // Nothing to see, so it isn't in the chart
    assert.match(text(section), /these change nothing that counts: JPEG, effort: "small"/);
    assert(!bars.some(b => b.bar && b.label === "0%"));
    assert.doesNotMatch(page, /<script|<link |<iframe|@import/);
});

test("other runtimes are multiples of the first one", () => {
    const one = (id, name, warm, more) => ({ id, name, version: "1.0", engine: "its compiler", module: id.split("-").at(-1), compile: 100, cached: null, first: [5, null, 9], warm, memory: null, other: [], ...more });
    const list = [one("v8-usual", "Node.js", [1, null, 2], { engine: "V8" }), one("fast-usual", "Fast", [1.05, null, 2.1]), one("fast-plain", "Fast", [9, null, 18]), one("wazero-plain", "wazero", [3, null, 6]), one("go-plain", "Kotsubu for Go", [2, null, 4])], left = [{ id: "wazero-usual", why: "doesn't run: no relaxed SIMD." }, { id: "small-plain", why: "doesn't run: it has no SIMD." }];
    const page = text(compare(made(), { runtimes: list, left }, ""));
    assert.doesNotMatch(page, /undefined|NaN|\bnull\b/);
    assert.match(page, /makes the same bytes everywhere\. It takes about as long as in V8 with Fast\. Others take longer: wazero 3\.0 times\./);
    assert.match(page, /It uses wazero, and takes 2\.0 times as long.* go get github\.com\/cp-20\/kotsubu\/go /);
    assert.match(page, /Not possible: small, because it has no SIMD\./);
    // A runtime with other bytes takes the promise away.
    list[1].other = [0];
    assert.doesNotMatch(text(compare(made(), { runtimes: list, left }, "")), /same bytes/);
});

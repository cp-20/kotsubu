// node bench/report.mjs [--smoke | --every=N | --reference]: a page with the time of every picture
//
// It shows bench/local/run/results.json. With --reference it's the published page, which is
// docs/index.html from bench/results/reference.json, and docs/comparison.svg for the READMEs.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { overview } from "./overview.mjs";
import { groups, page, pictures } from "./pictures.mjs";
import { scope } from "./settings.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const json = name => existsSync(new URL(name, import.meta.url)) ? JSON.parse(read(name)) : undefined;
const round = (n, digits = 2) => +n.toFixed(digits);
const signed = v => (Math.round(v) < 0 ? "−" : Math.round(v) > 0 ? "+" : "") + Math.abs(Math.round(v));
const sum = values => values.reduce((a, b) => a + b, 0);

export const limit = 10; // Milliseconds of CPU for each request on the free plan of Cloudflare Workers
export const quantile = (values, q) => {
    const s = [...values].sort((a, b) => a - b), at = q * (s.length - 1), i = Math.floor(at);
    return s.length ? s[i] + (at - i) * ((s[i + 1] ?? s[i]) - s[i]) : null;
};
export const median = values => quantile(values, .5);

/** A fixed time and those for each megapixel and megabyte, by the least squares of the relative errors.
    A part that would be negative is left out. Four of five rows are at most `off` away. */
export function fit(rows) {
    const solve = parts => {
        const n = parts.length, a = parts.map(p => [...parts.map(q => sum(rows.map(([y, x]) => x[p] * x[q] / y ** 2))), sum(rows.map(([y, x]) => x[p] / y))]);
        for (let i = 0; i < n; i++) for (let k = 0; k < n; k++) if (k !== i) { const f = a[k][i] / a[i][i]; a[k] = a[k].map((v, j) => v - f * a[i][j]); }
        const c = a.map((row, i) => row[n] / row[i]), least = Math.min(...c);
        return least < 0 ? solve(parts.filter((_, i) => c[i] !== least)) : [0, 1, 2].map(p => c[parts.indexOf(p)] ?? 0);
    };
    const c = solve([0, 1, 2]), off = rows.map(([y, x]) => Math.abs(sum(x.map((v, i) => v * c[i])) / y - 1));
    return { fixed: round(c[0]), pixels: round(c[1]), bytes: round(c[2]), off: round(quantile(off, .8), 3) };
}

/** How many times as many bytes the first list needs as the second one, at the scores that both reach: the mean over these
    scores of the logarithm of the sizes, with straight lines between the measured points. `score` has to
    grow with the quality: simple pictures have the same score at several qualities, and then the line below it ends at the
    first of these files, and the one above it starts at the last. */
export function ratio(points, others, score) {
    const line = list => list.map(p => [score(p), Math.log(p[0])]).sort((a, b) => a[0] - b[0]), a = line(points), b = line(others);
    const from = Math.max(a[0][0], b[0][0]), to = Math.min(a.at(-1)[0], b.at(-1)[0]), steps = 200;
    if (!(to > from)) return null;
    const at = (list, x) => {
        const i = Math.max(1, list.findIndex(p => p[0] >= x)), [p, q] = [list[i - 1], list[i]];
        return q[0] === p[0] ? q[1] : p[1] + (q[1] - p[1]) * (x - p[0]) / (q[0] - p[0]);
    };
    let sum = 0;
    for (let k = 0; k < steps; k++) { const x = from + (to - from) * (k + .5) / steps; sum += at(a, x) - at(b, x); }
    return Math.exp(sum / steps);
}

/** Our bytes at the same quality, as a part of those of the other package: the quartiles for each group of pictures */
function smaller(quality) {
    const { pictures: rows, ...about } = quality, all = Object.values(rows), formats = ["png", "lossless"], theirs = all.flatMap(r => formats.map(f => r[f].other));
    const quartiles = values => { const known = values.filter(v => v != null); return known.length ? [.25, .5, .75].map(q => round(quantile(known, q) - 1, 5)) : null; };
    const compared = groups.map(({ id, name, note }) => {
        const own = pictures.filter(p => p.group === id && rows[p.id]).map(p => rows[p.id]);
        // SSIMULACRA2 grows with the quality, and butteraugli is a distance.
        const lossy = f => [p => p[1], p => -p[2]].map(score => quartiles(own.map(r => ratio(r[f].kotsubu, r[f].other, score))));
        return own.length && { id, name, note, count: own.length, webp: lossy("webp"), jpeg: lossy("jpeg"), ...Object.fromEntries(formats.map(f => [f, [quartiles(own.map(r => r[f].other && r[f].kotsubu[0] / r[f].other[0]))]])) };
    }).filter(Boolean);
    const medians = compared.flatMap(g => [...g.webp, ...g.jpeg, ...g.png, ...g.lossless]).map(q => q?.[1] ?? 0);
    return { ...about, groups: compared, fewer: medians.every(m => m < -.01), without: theirs.length, inexact: theirs.filter(r => r && !r[1]).length, wrong: theirs.filter(r => !r).length };
}

const credit = text => text.replace(/^.*licenses\/(by|by-sa)\/([\d.]+).*$/, (_, kind, version) => `CC ${kind.toUpperCase()} ${version}`).replace(/^.*publicdomain\/zero.*$/, "CC0 1.0");

/** What the page shows. The times are those on Cloudflare as soon as cloud.json says how much longer it takes. */
export function prepare(run, cloud, stages, quality) {
    const engines = ["kotsubu", "other"], factor = cloud?.factor ?? 1, main = run.results[run.settings[0].id];
    const list = pictures.filter(p => main[p.id]).map(p => ({
        id: p.id, group: p.group, title: p.title, author: p.author, license: credit(p.license), page: page(p),
        kind: p.kind, width: p.width, height: p.height, frames: p.frames ?? 1, bytes: p.bytes ?? run.sizes[p.id], cloud: cloud?.times[p.id],
        // [milliseconds, bytes, similarity, what differs], or why there is no result
        results: Object.fromEntries(engines.filter(e => main[p.id][e]).map(e => [e, Array.isArray(main[p.id][e]) ? [round(main[p.id][e][0] * factor), ...main[p.id][e].slice(1)] : main[p.id][e]])),
    }));
    const done = (p, e) => Array.isArray(p.results[e]);

    // For everybody the same pictures: those that all of them convert
    const compared = groups.map(({ id, name, note }) => {
        const both = list.filter(p => p.group === id && engines.every(e => done(p, e))), of = measure => Object.fromEntries(engines.map(e => [e, measure(both.map(p => p.results[e]), e)]));
        return both.length && { id, name, note, ms: of(all => round(median(all.map(r => r[0])))), fast: of(all => round(all.filter(r => r[0] <= limit).length / all.length, 3)), bytes: of(all => Math.round(sum(all.map(r => r[1])) / all.length)),
            difference: of(all => round(1 - median(all.map(r => r[2]).filter(v => v != null)), 4)), memory: of((_, e) => run.engines[e].memory[id]) };
    }).filter(Boolean);

    const kinds = { jpeg: ["JPEG photo", "photos", "large"], png: ["PNG screenshot", "screens"], webp: ["WebP photo", "photos-webp"], lossless: ["WebP without loss", "screens-webp"], avif: ["AVIF photo", "photos-avif"] };
    const models = Object.fromEntries(Object.entries(kinds).map(([kind, [name, ...ids]]) => {
        const rows = list.filter(p => ids.includes(p.group) && done(p, "kotsubu")).map(p => [p.results.kotsubu[0], [1, p.width * p.height / 1e6, p.bytes / 1e6]]);
        return [kind, rows.length > 20 && { name, ...fit(rows) }];
    }).filter(([, model]) => model));

    // The time of other sizes, qualities and formats, for the pictures that all of them can be made from
    const time = (s, id) => run.results[s.id]?.[id]?.kotsubu, every = Object.keys(main).filter(id => run.settings.every(s => Array.isArray(time(s, id))));
    const names = { webp: "WebP", jpeg: "JPEG", png: "PNG", avif: "AVIF" }, widths = [...new Set(run.settings.map(s => s.width))].sort((a, b) => a - b);
    const settings = every.length > 8 ? {
        widths, count: every.length,
        rows: [...new Set(run.settings.map(s => `${s.format}-${s.quality}`))].map(kind => {
            const [format, quality] = kind.split("-");
            return { name: names[format] + (format === "png" ? "" : quality === "100" ? " without loss" : ` at quality ${quality}`), values: widths.map(width => {
                const s = run.settings.find(s => s.id === `${kind}-${width}`);
                return s ? round(factor * median(every.map(id => time(s, id)[0]))) : null;
            }) };
        }),
    } : undefined;

    return {
        limit, date: run.date, machine: run.machine, lite: run.lite, groups: compared, pictures: list, models, settings,
        empty: round(factor * median(Object.values(run.empty))),
        // The profiler doesn't see what a request costs without a conversion.
        stages: stages && compared.map(({ id, name, ms }) => {
            const all = ms.kotsubu, empty = Math.min(all, run.empty[id] * factor), { rest, ...own } = Object.fromEntries(Object.entries(stages[id]).map(([k, share]) => [k, round(share * (all - empty) / all, 3)]));
            return { name, ms: all, ...own, rest: round(rest + empty / all, 3) };
        }),
        quality: quality && smaller(quality),
        cloud: cloud && { factor, low: cloud.low, high: cloud.high, start: cloud.start, count: Object.keys(cloud.times).length, date: cloud.date },
        engines: Object.fromEntries(engines.map(e => [e, { ...run.engines[e], first: round(run.engines[e].first * factor) }])),
    };
}

/** What the READMEs say about the results. report.test.mjs looks for these sentences. */
export function sentences({ groups, engines, lite, cloud, quality }) {
    const [photos, screens, drawings] = ["photos", "screens", "drawings"].map(id => groups.find(g => g.id === id));
    const ms = n => n.toFixed(n < 9.95 ? 1 : 0), here = n => ms(n / (cloud?.factor ?? 1)), share = g => Math.round(100 * g.fast.kotsubu) + "%", mib = bytes => (bytes / 1024 ** 2).toFixed(2), other = engines.other.name;
    // The smallest and the largest median of all groups and both metrics. "Smaller" is only right if all of them are.
    const ends = f => { const all = quality.groups.flatMap(g => g[f]).filter(Boolean).map(q => 100 * q[1]); return [Math.max(...all), Math.min(...all)]; };
    const less = (f, to) => [...new Set(ends(f).map(v => Math.round(-v)))].join(to) + "%", change = f => ends(f).reverse().map(v => signed(v) + "%");
    return {
        "README.md": [
            `A photo of about 0.8 megapixels takes ${here(photos.ms.kotsubu)} ms of CPU in local workerd, and ${here(photos.ms.other)} ms with ${other}.`,
            ...cloud ? [`Cloudflare takes about ${cloud.factor} times as long, so ${ms(photos.ms.kotsubu)} ms for this photo.`] : [],
            `${share(photos)} of these photos, ${share(screens)} of the screenshots and ${share(drawings)} of the drawings stay within 10 ms`,
            `about **${mib(lite)} MiB** with \`kotsubu/lite\` and **${mib(engines.kotsubu.bundle)} MiB** with \`kotsubu\``,
            ...quality ? [quality.fewer ? `At the same quality, WebP files are typically ${less("webp", " to ")} smaller than those of ${other}, JPEG files ${less("jpeg", " to ")}, and PNG files ${less("png", " to ")}.`
                : `At the same quality, the typical size compared with ${other} is ${change("webp").join(" to ")} for WebP, ${change("jpeg").join(" to ")} for JPEG, and ${change("png").join(" to ")} for PNG.`] : [],
        ],
        "README.ja.md": [
            `約80万画素の写真のCPU時間は、ローカルのworkerdで${here(photos.ms.kotsubu)}ms、${other}では${here(photos.ms.other)}msです。`,
            ...cloud ? [`Cloudflareでは約${cloud.factor}倍かかるので、この写真は${ms(photos.ms.kotsubu)}msになります。`] : [],
            `10ms以内に収まるのは、この写真の${share(photos)}、スクリーンショットの${share(screens)}、SVGの図形の${share(drawings)}です。`,
            `\`kotsubu/lite\` が約${mib(lite)}MiB、\`kotsubu\` が約${mib(engines.kotsubu.bundle)}MiB`,
            ...quality ? [quality.fewer ? `同じ画質で比べると、${other}よりWebPは${less("webp", "〜")}、JPEGは${less("jpeg", "〜")}、PNGは${less("png", "〜")}小さくなります (画像の種類ごとの中央値)。`
                : `同じ画質で比べたときの${other}とのサイズの差は、WebPが${change("webp").join("〜")}、JPEGが${change("jpeg").join("〜")}、PNGが${change("png").join("〜")}です (画像の種類ごとの中央値)。`] : [],
        ],
    };
}

const embed = name => read(name).replace(/^(\/\/.*\n)+/, "").replace(/^import .*\n+/gm, "").replace(/^export /gm, "").trimEnd();
export const render = data => read("page.html")
    .replace("/* STYLE */", () => read("page.css").trimEnd())
    .replace("__DATA__", () => JSON.stringify(data).replaceAll("<", "\\u003c"))
    .replace("/* APP */", () => embed("swarm.mjs") + "\n\n" + embed("app.mjs"));

if (import.meta.main) {
    const reference = process.argv.includes("--reference"), folder = scope().root + "/";
    const from = reference ? "results/" : folder, quality = json(from + "quality.json");
    const run = json(reference ? "results/reference.json" : folder + "results.json"), out = new URL(reference ? "../docs/" : folder, import.meta.url);
    if (reference && !(run.complete && (quality?.complete ?? true))) throw new Error("The published page needs a full run.");
    const data = prepare(run, json("results/cloud.json"), json(from + "stages.json"), quality);
    writeFileSync(new URL("index.html", out), render(data));
    writeFileSync(new URL("comparison.svg", out), overview(data));
    console.log("Wrote index.html and comparison.svg to", out.pathname);
    // Other builds aren't on the page. This compares them with the usual one, picture by picture.
    const main = run.results[run.settings[0].id], builds = Object.keys(run.engines).filter(e => !["kotsubu", "other"].includes(e));
    for (const e of builds) for (const g of groups) {
        const pairs = Object.entries(main).filter(([id, r]) => id.startsWith(g.id + "/") && Array.isArray(r.kotsubu) && Array.isArray(r[e])).map(([, r]) => [r.kotsubu, r[e]]);
        if (pairs.length) console.log(`${run.engines[e].name}, ${g.name}: our time is ${median(pairs.map(([a, b]) => a[0] / b[0])).toFixed(2)} of its, our size ${(sum(pairs.map(([a]) => a[1])) / sum(pairs.map(([, b]) => b[1]))).toFixed(3)}`);
    }
}

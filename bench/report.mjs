// node bench/report.mjs [RESULTS.json [FOLDER]]: the pages and the picture for the READMEs from one file of results, and native.json next to it
//
// Without arguments, these are the published ones, from bench/results/reference.json into docs/, with the front page. Then the
// numbers in both READMEs and in docs/limits.md change, too.
import { existsSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, headline as serverTitle, lead } from "./compare.mjs";
import { automatic, first, headline, summary } from "./first.mjs";
import { front } from "./front.mjs";
import { overview } from "./overview.mjs";
import { facts, median, ms, percent, rows, share, timed, times } from "./stats.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const credit = text => text.replace(/^.*licenses\/([a-z-]+)\/([\d.]+).*$/, (_, kind, version) => `CC ${kind.toUpperCase()} ${version}`).replace(/^.*publicdomain\/zero.*$/, "CC0 1.0").replace(/^.*publicdomain\/mark.*$/, "Public domain");

/** Some names come from lists that were made for HTML. */
const plain = text => text?.replaceAll("&amp;", "&");

/** What the page needs of the results */
export const prepare = results => ({ ...results, pictures: results.pictures.map(p => ({ ...p, title: plain(p.title), license: credit(p.license), author: plain(p.author) || "not named there" })), pairs: results.pairs?.map(p => ({ ...p, license: credit(p.license) })) });

/** Both pages are one file that works without a network. */
const embed = (...names) => names.map(name => read(name).replace(/^(\/\/.*\n)+/, "").replace(/^import .*\n+/gm, "").replace(/^export /gm, "").trimEnd()).join("\n\n");
const font = `url(data:font/woff2;base64,${readFileSync(new URL("page-font.woff2", import.meta.url), "base64")}) format("woff2")`, style = (name = "page.css") => read(name).trimEnd().replace("FONT", () => font);
/** Results of another run, whose files come before the published ones */
let folder;
const results = name => { const own = folder && new URL(`${name}.json`, folder), at = own && existsSync(own) ? own : new URL(`results/${name}.json`, import.meta.url); return existsSync(at) ? JSON.parse(readFileSync(at)) : null; };

/** What native-join.mjs has written, with the format of each picture */
function native() {
    const d = results("native"), known = new Map(results("reference")?.pictures.map(p => [p.id, p.format])), of = list => list.map(p => ({ ...p, format: known.get(p.id) }));
    return d && { ...d, whole: of(d.whole), equal: Object.fromEntries(Object.entries(d.equal).map(([side, list]) => [side, of(list)])) };
}
/** The picture in the READMEs */
export const picture = data => overview(data, font);
/** The front page, with the pictures that are next to it in docs/ */
export const start = data => front(data, { style: style("front.css"), script: embed("play.mjs").replace("RELAXED", () => embed("relaxed.mjs")), bundle: results("bundle"), tiles: results("wall").length, waiting: results("waiting"), files: ["flower.jpg", "flower.avif", "pudding.avif", "pudding-2x.avif"].map(name => statSync(new URL(`../docs/${name}`, import.meta.url)).size) });
/** The page with all numbers */
export const render = data => { const d = native(); return first(data, { style: style(), script: embed("stats.mjs", "app.mjs"), second: d && serverTitle(d), bundle: results("bundle"), phones: results("heic") }); };
/** The second page */
export const others = () => { const d = native(), data = results("reference"); return d && compare(d, results("runtimes"), { style: style(), first: data && headline(data) }); };

/** What the READMEs say about the results. report.test.mjs looks for these sentences and lines of a table. */
export function sentences(data, server = native(), bundle = results("bundle")) {
    const small = timed(data), { gains, usual } = summary(data), large = facts(timed(data, "s1000")), auto = automatic(small, data.cloud.factor), other = data.other.name, count = small.length.toLocaleString("en"), fit = who => percent(share(small, who, 10)), short = v => ms(v).replace(" ", "");
    const lines = (...names) => ["speed", "memory", "files"].map((id, i) => `| ${names[i]} | ${gains.map((x, n) => x[id] ? n ? x[id].text : `**${x[id].text}**` : "–").join(" | ")} |`);
    // The table of entries: its last column has the size of a Worker.
    const workers = bundle?.rows.map(r => new RegExp(`\\| \`${r.name}\` \\|[^|]*\\|[^|]*\\| ${Math.round(r.gzip / 1000).toLocaleString("en")} KB\\b[^|]*\\|`)) ?? [];
    return {
        "README.md": [
            ...workers,
            `This is Kotsubu ${data.version} next to ${other} ${data.other.version}, with ${count} public pictures, each as a WebP of at most 360 × 360 pixels.`,
            `| | ${gains.map(x => x.name).join(" | ")} |`,
            ...lines("Speed", "Memory", "File size at the same look"),
            `With at most 1000 × 1000 pixels, the usual picture takes ${ms(large.time.k)} instead of ${ms(large.time.o)}.`,
            `By our estimate, ${fit("k")} of the pictures take less than the 10 ms of CPU time that Workers Free has for a request, and ${fit("o")} with ${other}.`,
            ...auto ? [`With \`accept\`, which also gives AVIF files, ${percent(auto.within[0])} do. A still picture then usually takes ${percent(1 - auto.bytes[0])} fewer bytes than a WebP file of ${other} that looks as good. An AVIF file of that one takes ${ms(auto.time[1])}.`] : [],
            ...server ? [`[${serverTitle(server)}](https://cp-20.github.io/kotsubu/compare.html)`] : [],
        ],
        "README.ja.md": [
            ...workers,
            `Kotsubu ${data.version}と${other} ${data.other.version}を、公開画像${count}枚で比べました。`,
            `| | ${gains.map((x, n) => n ? x.name : "全体").join(" | ")} |`,
            ...lines("速度", "メモリ", "同じ見た目でのファイルサイズ"),
            `ふつうの画像にかかるCPU時間は、360×360ピクセル以内で${short(usual.time.k)} (${other}は${short(usual.time.o)})、1000×1000ピクセル以内で${short(large.time.k)} (同${short(large.time.o)}) です。`,
            `Workers Freeが1リクエストに許す10msに収まるのは、見積もりで${fit("k")}、${other}では${fit("o")}です。`,
            ...auto ? [`\`accept\`でAVIFも使うと${percent(auto.within[0])}が収まり、静止画のファイルは、同じ見た目になる${other}のWebPより、ふつう${percent(1 - auto.bytes[0])}小さくなります。${other}でAVIFを作ると${short(auto.time[1])}かかります。`] : [],
            ...server ? [`[サーバーでは、sharpやFFmpegの${times(lead(server))}倍の速さ](https://cp-20.github.io/kotsubu/compare.html)`] : [],
        ],
    };
}

/** What docs/limits.md says about the results: how many fit into 10 ms on Cloudflare, and what decides that */
export function limits(data) {
    const small = timed(data), large = timed(data, "s1000"), fits = p => p.k <= 10, usual = list => ms(median(list.map(p => p.k).filter(Number.isFinite)));
    const part = (list, limit = 10) => percent(share(list, "k", limit)).replace("%", " %"), of = (list, one = "of") => { const n = list.filter(fits).length; return n === list.length && n > 1 ? `all ${n}` : `${n || "none"} ${n ? "of" : one} ${list.length}`; };
    const bySize = (list, [low, high], [a, b], fit = "") => `${of(list.filter(p => p.bytes <= low), "of the")} up to ${a}${fit}, ${of(list.filter(p => p.bytes > low && p.bytes <= high), "of the")} up to ${b}, and ${of(list.filter(p => p.bytes > high), "of the").replace(/ of (?!the)/, " of the ")} larger ones`, MB = [[5e5, 1e6], ["0.5 MB", "1 MB"]], KB = [[5e4, 1e5], ["50 KB", "100 KB"]];
    const names = {
        photos: ["Photos as JPEG, up to 4 megapixels", list => `The size of the file. For the small result, ${bySize(list, ...MB, " fit")}`],
        camera: ["Camera photos as JPEG, from 8 megapixels on", list => `The same: ${bySize(list, ...MB)}`],
        "photos-webp": ["Photos as WebP", list => `The same: ${bySize(list, ...KB)}`],
        "photos-avif": ["Photos as AVIF, about 0.8 megapixels", (list, wide) => `${list.some(fits) ? "Most of them need more" : "All of them need more"}. The usual one takes ${usual(list)}, and ${usual(wide)} for the large result`],
        papers: ["Scans and prints as JPEG", list => `The size of the file: ${bySize(list, ...MB)}`],
        screens: ["Screenshots, mostly PNG", () => "The pixels, and how much detail they have"], "screens-webp": ["Screenshots as lossless WebP", () => "The same"], graphics: ["Charts and icons, mostly PNG", () => "The same"],
        drawings: ["Drawings as SVG", list => { const not = list.filter(p => !fits(p)); return `What they draw. Of the ${not.length} that don't fit, Kotsubu refuses ${not.filter(p => !p.ours).length}, and only ${not.filter(p => p.bytes > 6e5).length} have more than 600 KB`; }],
        recordings: ["Recordings of screens as GIF", () => "How many pixels change in all frames together"], small: ["Small animations as GIF, WebP and PNG", () => "The same"],
    };
    const count = list => `${list.filter(fits).length} of ${list.length}`;
    return [
        `By our estimate, ${part(small)} of the ${small.length.toLocaleString("en")} public pictures of`, `of at most 360 × 360 pixels, and ${part(large)} with at most 1000 × 1000:`,
        ...rows.map(row => [names[row.id], ...[small, large].map(list => list.filter(p => row.kinds.includes(p.kind)))]).filter(([, own]) => own.length).map(([[name, why], own, wide]) => `| ${name} | ${count(own)} | ${count(wide)} | ${why(own, wide)} |`),
        ...[data.cloud.low, data.cloud.high].map((v, i) => `${i ? "with" : "With"} ${v}, ${part(small, 10 * data.cloud.factor / v)}`),
    ];
}

/** Put sentences and lines of tables into a document that has the same ones with other numbers. A new sentence comes behind the one before it. */
export function updated(text, wanted) {
    const number = String.raw`(?:[+−]?\d[\d,.]*|–)`, escape = s => s.replace(/[.*+?^${}()|[\]\\/]/g, "\\$&"), words = s => s.split(/\s+/).map(escape).join("\\s+");
    let last = null;
    for (const line of wanted) {
        // A size of a Worker, which comes from another measurement
        if (line instanceof RegExp) continue;
        const cell = line.match(/^\| ([^|]*\p{L}[^|]*) \|/u)?.[1], same = new RegExp(words(line)), other = cell ? new RegExp(`^\\| ${escape(cell)} \\|.*$`, "m") : new RegExp(line.split(new RegExp(`(${number})`)).map((p, i) => i % 2 ? number : words(p)).join(""));
        const old = text.match(same)?.[0] ?? text.match(other)?.[0];
        if (old === undefined && (!last || cell)) throw new Error("No place for this: " + line);
        if (old === undefined) text = text.replace(last, () => `${last}${/[。]$/.test(last) ? "" : "\n"}${line}`), last = line;
        else if (same.test(old)) last = old;
        else {
            // The line breaks stay where they are.
            const fresh = line.match(new RegExp(number, "g")) ?? []; let i = 0;
            last = cell ? line : old.replace(new RegExp(number, "g"), () => fresh[i++]); const next = last; text = text.replace(old, () => next);
        }
    }
    return text;
}

if (import.meta.main) {
    const [from = "bench/results/reference.json", to = "docs"] = process.argv.slice(2);
    folder = pathToFileURL(resolve(dirname(from)) + "/");
    const data = prepare(JSON.parse(readFileSync(from)));
    if (process.argv.length < 3) writeFileSync(join(to, "index.html"), start(data));
    writeFileSync(join(to, "numbers.html"), render(data));
    writeFileSync(join(to, "comparison.svg"), picture(data));
    if (others()) writeFileSync(join(to, "compare.html"), others());
    console.log(`Wrote the pages and comparison.svg to ${to}.`);
    if (process.argv.length > 2) console.log(`The READMEs would say:\n${Object.entries(sentences(data)).map(([file, list]) => `${file}: ${list.join("\n")}`).join("\n")}`);
    else for (const [file, wanted] of [...Object.entries(sentences(data)), ["docs/limits.md", limits(data)]]) {
        const text = readFileSync(file, "utf8"), next = updated(text, wanted);
        if (next !== text) writeFileSync(file, next), console.log(`${file} has other numbers now`);
    }
}

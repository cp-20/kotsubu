// node bench/report.mjs [RESULTS.json [FOLDER]]: the page and the picture for the READMEs from one file of results
//
// Without arguments, these are the published ones: bench/results/reference.json, docs/index.html and docs/comparison.svg.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { compare, headline as serverTitle, lead } from "./compare.mjs";
import { first, headline, summary } from "./first.mjs";
import { overview } from "./overview.mjs";
import { facts, ms, percent, rows, share, timed, times } from "./stats.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const credit = text => text.replace(/^.*licenses\/([a-z-]+)\/([\d.]+).*$/, (_, kind, version) => `CC ${kind.toUpperCase()} ${version}`).replace(/^.*publicdomain\/zero.*$/, "CC0 1.0").replace(/^.*publicdomain\/mark.*$/, "Public domain");

/** Some names come from lists that were made for HTML. */
const plain = text => text?.replaceAll("&amp;", "&");

/** What the page needs of the results */
export const prepare = results => ({ ...results, pictures: results.pictures.map(p => ({ ...p, title: plain(p.title), license: credit(p.license), author: plain(p.author) || "not named there" })), pairs: results.pairs?.map(p => ({ ...p, license: credit(p.license) })) });

/** Both pages are one file that works without a network. */
const embed = (...names) => names.map(name => read(name).replace(/^(\/\/.*\n)+/, "").replace(/^import .*\n+/gm, "").replace(/^export /gm, "").trimEnd()).join("\n\n");
const font = `url(data:font/woff2;base64,${readFileSync(new URL("page-font.woff2", import.meta.url), "base64")}) format("woff2")`, style = () => read("page.css").trimEnd().replace("FONT", () => font);
const results = name => { const at = new URL(`results/${name}.json`, import.meta.url); return existsSync(at) ? JSON.parse(readFileSync(at)) : null; };

/** What native-join.mjs has written, with the format of each picture */
function native() {
    const d = results("native"), known = new Map(results("reference")?.pictures.map(p => [p.id, p.format])), of = list => list.map(p => ({ ...p, format: known.get(p.id) }));
    return d && { ...d, whole: of(d.whole), equal: Object.fromEntries(Object.entries(d.equal).map(([side, list]) => [side, of(list)])) };
}
/** The picture in the READMEs */
export const picture = data => overview(data, font);
/** The first page */
export const render = data => { const d = native(); return first(data, { style: style(), script: embed("stats.mjs", "grains.mjs", "start.mjs", "app.mjs"), second: d && serverTitle(d), bundle: results("bundle") }); };
/** The second page */
export const others = () => { const d = native(), data = results("reference"); return d && compare(d, results("runtimes"), { style: style(), script: embed("grains.mjs", "start.mjs"), first: data && headline(data) }); };

/** What the READMEs say about the results. report.test.mjs looks for these sentences and lines of a table. */
export function sentences(data, server = native(), bundle = results("bundle")) {
    const small = timed(data), { gains, usual } = summary(data), large = facts(timed(data, "s1000")), other = data.other.name, count = small.length.toLocaleString("en"), fit = who => percent(share(small, who, 10)), short = v => ms(v).replace(" ", "");
    const lines = (...names) => ["speed", "memory", "quality", "files"].map((id, i) => `| ${names[i]} | ${gains.map((x, n) => x[id] ? n ? x[id].text : `**${x[id].text}**` : "–").join(" | ")} |`);
    // The READMEs have a table with the size of a Worker. The names in Japanese are only here.
    const japanese = { "JPEG and PNG to WebP": "JPEGとPNGからWebP", "JPEG, PNG, WebP and GIF to WebP": "JPEG、PNG、WebP、GIFからWebP", "JPEG and PNG to AVIF": "JPEGとPNGからAVIF" };
    const workers = translate => bundle?.rows.map(r => `| ${r.name.startsWith("kotsubu") ? `\`${r.name}\`` : translate(r.name)} | ${Math.round(r.gzip / 1000).toLocaleString("en")} KB |`) ?? [];
    return {
        "README.md": [
            ...workers(name => name),
            `This is Kotsubu ${data.version} next to ${other} ${data.other.version}, with ${count} public pictures, each as a WebP of at most 360 × 360 pixels at quality 80.`,
            `| | ${gains.map(x => x.name).join(" | ")} |`,
            ...lines("Speed", "Memory", "Quality, in points", "File size"),
            `With at most 1000 × 1000 pixels, the usual picture takes ${ms(large.time.k)} instead of ${ms(large.time.o)}.`,
            `By our estimate, ${fit("k")} of the pictures take less than the 10 ms of CPU time that Workers Free has for a request, and ${fit("o")} with ${other}.`,
            ...server ? [`[${serverTitle(server)}](https://cp-20.github.io/kotsubu/compare.html)`] : [],
        ],
        "README.ja.md": [
            ...workers(name => japanese[name]),
            `Kotsubu ${data.version}と${other} ${data.other.version}を、公開画像${count}枚で比べました。`,
            `| | ${gains.map((x, n) => n ? x.name : "全体").join(" | ")} |`,
            ...lines("速度", "メモリ", "画質 (点)", "ファイルサイズ"),
            `ふつうの画像にかかるCPU時間は、360×360ピクセル以内で${short(usual.time.k)} (${other}は${short(usual.time.o)})、1000×1000ピクセル以内で${short(large.time.k)} (同${short(large.time.o)}) です。`,
            `Workers Freeが1リクエストに許す10msに収まるのは、見積もりで${fit("k")}、${other}では${fit("o")}です。`,
            ...server ? [`[サーバーでは、sharpやFFmpegの${times(lead(server))}倍の速さ](https://cp-20.github.io/kotsubu/compare.html)`] : [],
        ],
    };
}

/** What docs/limits.md says about the results: how many fit into 10 ms on Cloudflare */
export function limits(data) {
    const small = timed(data), large = timed(data, "s1000"), names = { photos: "Photos as JPEG, up to 4 megapixels", camera: "Camera photos as JPEG, from 8 megapixels on", "photos-webp": "Photos as WebP", "photos-avif": "Photos as AVIF, about 0.8 megapixels", papers: "Scans and prints as JPEG", screens: "Screenshots, mostly PNG", "screens-webp": "Screenshots as lossless WebP", graphics: "Charts and icons, mostly PNG", drawings: "Drawings as SVG", recordings: "Recordings of screens as GIF", small: "Small animations as GIF, WebP and PNG" };
    const part = (list, limit = 10) => percent(share(list, "k", limit)).replace("%", " %"), of = (list, row) => { const own = list.filter(p => row.kinds.includes(p.kind)); return `${own.filter(p => p.k <= 10).length} of ${own.length}`; };
    return [
        `By our estimate, ${part(small)} of the ${small.length.toLocaleString("en")} public pictures of`, `at quality 80, and ${part(large)} with at most 1000 × 1000:`,
        ...rows.filter(row => small.some(p => row.kinds.includes(p.kind))).map(row => `| ${names[row.id]} | ${of(small, row)} | ${of(large, row)} |`),
        ...[data.cloud.low, data.cloud.high].map((v, i) => `${i ? "with" : "With"} ${v}, ${part(small, 10 * data.cloud.factor / v)}`),
    ];
}

if (import.meta.main) {
    const [from = "bench/results/reference.json", to = "docs"] = process.argv.slice(2), data = prepare(JSON.parse(readFileSync(from)));
    writeFileSync(join(to, "index.html"), render(data));
    writeFileSync(join(to, "comparison.svg"), picture(data));
    if (others()) writeFileSync(join(to, "compare.html"), others());
    console.log(`Wrote index.html and comparison.svg to ${to}. The READMEs should say:\n${Object.entries(sentences(data)).map(([file, list]) => `${file}: ${list.join("\n")}`).join("\n")}`);
}

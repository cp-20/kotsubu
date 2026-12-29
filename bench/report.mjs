// node bench/report.mjs [RESULTS.json [FOLDER]]: the page and the picture for the READMEs from one file of results
//
// Without arguments, these are the published ones: bench/results/reference.json, docs/index.html and docs/comparison.svg.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { compare, headline } from "./compare.mjs";
import { overview } from "./overview.mjs";
import { facts, ms, percent, share, timed, times } from "./stats.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const credit = text => text.replace(/^.*licenses\/([a-z-]+)\/([\d.]+).*$/, (_, kind, version) => `CC ${kind.toUpperCase()} ${version}`).replace(/^.*publicdomain\/zero.*$/, "CC0 1.0").replace(/^.*publicdomain\/mark.*$/, "Public domain");

/** What the page needs of the results */
export const prepare = results => ({ ...results, pictures: results.pictures.map(p => ({ ...p, license: credit(p.license), author: p.author || "not named there" })), pairs: results.pairs?.map(p => ({ ...p, license: credit(p.license) })) });

/** One file that works without a network */
const embed = name => read(name).replace(/^(\/\/.*\n)+/, "").replace(/^import .*\n+/gm, "").replace(/^export /gm, "").trimEnd();
const font = `url(data:font/woff2;base64,${readFileSync(new URL("page-font.woff2", import.meta.url), "base64")}) format("woff2")`, style = () => read("page.css").trimEnd().replace("FONT", () => font);
/** The picture in the READMEs */
export const picture = data => overview(data, font);
const results = name => { const at = new URL(`results/${name}.json`, import.meta.url); return existsSync(at) ? JSON.parse(readFileSync(at)) : null; };
/** Three grains and the name */
const brand = `<a class="brand" href="https://github.com/cp-20/kotsubu"><svg viewBox="0 0 20 20" fill="currentColor" aria-hidden="true"><ellipse cx="5.5" cy="13.5" rx="4.6" ry="3.2" transform="rotate(-24 5.5 13.5)"/><ellipse cx="14.6" cy="13.8" rx="4.6" ry="3.2" transform="rotate(38 14.6 13.8)"/><ellipse cx="10.2" cy="5.4" rx="4.6" ry="3.2" transform="rotate(-62 10.2 5.4)"/></svg>Kotsubu</a>`;
const next = native => native ? `<a class="next" href="compare.html"><small>Not in a Worker?</small><span class="big">${headline(native)} →</span></a>` : "";
export const render = data => read("page.html")
    .replace("/* STYLE */", style).replace("__BRAND__", () => brand).replace("__NEXT__", () => next(results("native")))
    .replace("__DATA__", () => JSON.stringify(data).replaceAll("<", "\\u003c"))
    .replace("/* APP */", () => ["stats.mjs", "grains.mjs", "app.mjs"].map(embed).join("\n\n"));

/** The second page, from what native-join.mjs and runtimes/ have written */
export const others = () => {
    const native = results("native"), first = results("reference"), all = first && timed(first);
    return native && compare(native, results("runtimes"), { style: `${style()}\n${read("compare.css").trimEnd()}`, script: `${embed("grains.mjs")}\n\n${embed("second.mjs")}`, brand, first: all && `${percent(share(all, "k", 10))} of the pictures fit into 10 ms` });
};

/** What the READMEs say about the results. report.test.mjs looks for these sentences. */
export function sentences(data) {
    const small = timed(data), large = timed(data, "s1000"), a = facts(small), b = facts(large), count = small.length, other = `${data.other.name} ${data.other.version}`;
    const fit = who => percent(share(small, who, 10)), size = v => Math.round(100 * Math.abs(v));
    const files = (v, [less, more, same]) => size(v) === 0 ? same : (v > 0 ? less : more).replace("#", size(v));
    return {
        "README.md": [
            `The numbers are for Kotsubu ${data.version} and ${other}.`,
            `Each grain is one of ${count.toLocaleString("en")} public pictures, which becomes a WebP of at most 360 × 360 pixels at quality 80.`,
            `By our estimate, ${fit("k")} of them take less than the 10 ms of CPU time that Workers Free has for a request, and ${fit("o")} with ${data.other.name}.`,
            `The usual picture takes ${ms(a.time.k)} instead of ${ms(a.time.o)}, and its file is ${files(a.smaller, ["#% smaller", "#% larger", "as large"])}.`,
            `With at most 1000 × 1000 pixels, it takes ${ms(b.time.k)} instead of ${ms(b.time.o)}, and its file is ${files(b.smaller, ["#% smaller", "#% larger", "as large"])}.`,
            `The score for quality (SSIMULACRA2) is ${Math.round(a.looks.k)} instead of ${Math.round(a.looks.o)} for the small results, and ${Math.round(b.looks.k)} instead of ${Math.round(b.looks.o)} for the large ones.`,
        ],
        "README.ja.md": [
            `数字はKotsubu ${data.version}と${other}のものです。`,
            `粒の1つずつが、360×360ピクセル以内、Q80のWebPに変換した公開画像${count.toLocaleString("en")}枚の1枚です。`,
            `Workers Freeが1リクエストに許す10msのCPU時間に収まるのは、見積もりで${fit("k")}、${data.other.name}では${fit("o")}です。`,
            `ふつうの画像の時間は${ms(a.time.k).replace(" ", "")}で、${data.other.name}の${ms(a.time.o).replace(" ", "")}に対して約${times(a.faster)}倍速く、ファイルは${files(a.smaller, ["#%小さく", "#%大きく", "同じ大きさに"])}なります。`,
            `1000×1000ピクセル以内では${ms(b.time.k).replace(" ", "")}と${ms(b.time.o).replace(" ", "")}で、ファイルは${files(b.smaller, ["#%小さく", "#%大きく", "同じ大きさに"])}なります。`,
            `画質の点 (SSIMULACRA2) は、小さい方で${Math.round(a.looks.k)}と${Math.round(a.looks.o)}、大きい方で${Math.round(b.looks.k)}と${Math.round(b.looks.o)}です。`,
        ],
    };
}

if (import.meta.main) {
    const [from = "bench/results/reference.json", to = "docs"] = process.argv.slice(2), data = prepare(JSON.parse(readFileSync(from)));
    writeFileSync(join(to, "index.html"), render(data));
    writeFileSync(join(to, "comparison.svg"), picture(data));
    if (others()) writeFileSync(join(to, "compare.html"), others());
    console.log(`Wrote index.html and comparison.svg to ${to}. The READMEs should say:\n${Object.entries(sentences(data)).map(([file, list]) => `${file}: ${list.join(" ")}`).join("\n")}`);
}

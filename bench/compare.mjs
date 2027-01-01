// The second page: Kotsubu on a server, next to sharp and FFmpeg. Then other runtimes, the options, and the version before.
// Everything is calculated here, when the page is made. The only script lets the grains fall, and all numbers are there without it.
import { and, change, cons, factor, hero, html, known, measure, more, named, next, page, part, points, section, table, typical, whole, kindsOf } from "./parts.mjs";
import { formats, median, ms, percent, quantile, rows, size, times } from "./stats.mjs";

const programs = ["Kotsubu", "sharp", "FFmpeg"], who = ["k", "s", "f"], MB = 2 ** 20;
/** The kinds of pictures, after all of them together */
const kinds = list => [{ name: "All pictures", list }, ...rows.map(row => ({ ...row, list: list.filter(p => row.kinds.includes(p.kind)) }))].filter(row => row.list.length);
/** The results of the pictures that everybody converts, at one size */
const together = (list, side) => list.map(p => p["s" + side]).filter(r => r.k && r.s && r.f);
const usual = (list, side, i = 0) => who.map(w => typical(together(list, side), r => r[w][i]));
/** How many times as fast as sharp and as FFmpeg. Each picture is compared with itself first. */
const faster = (list, side = 360) => ["s", "f"].map(w => typical(together(list, side), r => r[w][0] / r.k[0])), least = v => Math.min(...v);
/** The score with either way to make the right picture counts half. */
const quality = list => who.map(w => typical(together(list, 360).filter(r => who.every(w => Number.isFinite(r[w][4]))), r => (r[w][3] + r[w][4]) / 2));
const memory = (list, side = 360) => who.map((_, i) => typical(list.map(p => p["s" + side].memory).filter(m => m?.every(Number.isFinite)), m => m[i] * MB));
/** Our bytes against sharp's usual settings and FFmpeg's best ones, each as a part of theirs. */
const bytes = (list, format) => ["s", "fbest"].map(other => typical(list, p => p[format][other]));
/** The same as a part of sharp's: ours, sharp, and an FFmpeg so far away from us that both differences are those above */
const shares = (list, format) => { const [s, f] = bytes(list, format); return [1 + s, 1, (1 + s) / (1 + f)]; };

/** So many times as fast as the faster one of both */
export const lead = d => least(faster(d.whole));
/** The title of this page, which the first page has, too */
export const headline = d => { const by = lead(d); return by > 1.05 ? `On a server, ${times(by)} times as fast as sharp and FFmpeg` : "On a server, next to sharp and FFmpeg"; };
const larger = v => Math.abs(v) < .005 ? "as large" : `${percent(Math.abs(v))} ${v < 0 ? "smaller" : "larger"}`;
/** "5 to 8% smaller" */
const range = v => { const [a, b] = v.map(x => Math.round(100 * Math.abs(x))).sort((x, y) => x - y); return Math.sign(v[0]) !== Math.sign(v[1]) ? "about as large" : `${a === b ? a : `${a} to ${b}`}% ${v[0] < 0 ? "smaller" : "larger"}`; };

/** Where the others are better, from the numbers: [what, how much, who] */
function weak(d, own) {
    const s = d.server, e = d.equal[360], list = [], than = (v, better) => ["sharp", "FFmpeg"].map((name, i) => [name, v[i + 1]]).filter(([, x]) => better(x, v[0])), names = won => and(won.map(([name]) => name), "or");
    for (const l of own) { const v = usual(l.list, 360), won = than(v, (x, k) => x < k).sort((a, b) => a[1] - b[1]); if (won.length) list.push([`${l.name} files are still slow`, `${and(won.map(([name, x]) => `${ms(x)} with ${name}`))}, instead of ${ms(v[0])}`, names(won)]); }
    // Only if both ways to make the right picture say so
    const kind = kinds(d.whole).slice(1), scores = (list, i) => who.map(w => typical(together(list, 360).filter(r => who.every(w => Number.isFinite(r[w][i]))), r => r[w][i]));
    for (const l of kind) {
        const v = scores(l.list, 3), a = scores(l.list, 4), won = than(v, () => true).filter((_, i) => v[i + 1] - v[0] >= 3 && a[i + 1] - a[0] >= 3);
        if (won.length) list.push([`Details of ${named(l.name)}`, `They score ${and(won.map(([name, x]) => `${Math.round(x)} with ${name}`))}, instead of ${Math.round(v[0])}`, names(won)]);
        // A median hides a part of a kind that is much worse than with both others.
        else { const all = together(l.list, 360).filter(r => who.every(w => Number.isFinite(r[w][4]))), far = all.filter(r => ["s", "f"].every(w => [3, 4].every(i => r[w][i] - r.k[i] >= 10))).length; if (far >= all.length / 10 && far) list.push([`Small text in ${named(l.name)} gets blurry`, `Clearly worse than with both others in ${whole(far)} of ${whole(all.length)}`, "sharp or FFmpeg"]); }
    }
    const refused = d.whole.filter(p => !p.s360.k && (p.s360.s || p.s360.f));
    if (refused.length) list.push(["Some files are refused", `Kotsubu refuses ${whole(refused.length)} of the pictures: ${kindsOf(refused.map(p => ({ kind: p.kind, frames: p.source?.[0] })))}`, "sharp or FFmpeg"]);
    for (const [format, name] of [["webp", "WebP"], ["jpeg", "JPEG"], ["lossless", "Lossless WebP"]]) {
        const v = bytes(e, format), same = d.options.filter(p => p.same), exact = id => typical(same, p => p.same[id][0]);
        if (v.some(x => x >= .005)) list.push([`${name} files are ${range(v)}`, format === "lossless" && same.length ? `But one takes ${ms(exact("k-lossless"))}, and libwebp needs ${ms(exact("s-lossless"))} or more` : "At the same quality", "sharp or FFmpeg"]);
    }
    for (const l of own) for (const [format, name] of [["webp", "WebP"], ["jpeg", "JPEG"]]) { const v = bytes(l.equal, format), won = than([0, ...v.map(x => -x)], x => x <= -.005); if (won.length && bytes(e, format).every(x => x < .005)) list.push([`${name} files from ${l.name}`, `Ours are ${larger(Math.max(...known(v)))} at the same quality`, names(won)]); }
    if (s && s.start.ffmpeg[1] < s.start.kotsubu[1]) list.push(["One process for each picture", `${ms(s.start.ffmpeg[1])} with the start of FFmpeg, instead of ${ms(s.start.kotsubu[1])} for Node.js with Kotsubu`, "FFmpeg"]);
    return [...list, ["No crops, filters or video", "Kotsubu only makes pictures smaller, turns them upright and converts them", "sharp or FFmpeg"]];
}

const reference = "Both others make a picture smaller with a Lanczos filter, which is sharp and leaves halos. Kotsubu does the same for JPEG, WebP and AVIF, and takes averages for PNG and GIF. So the score (SSIMULACRA2) of a whole conversion depends on which way counts as right. The table has both.";
/* ---- Options, and the version before ---- */
const optionRows = [["webp/80", "quality=auto", 'WebP, no quality'], ["webp/80", "format=auto", 'accept with AVIF, no quality'], ["webp/80", "effort=fast", 'WebP, effort: "fast"'], ["webp/80", "effort=small", 'WebP, effort: "small"'], ["webp/80", "colors=fine", 'WebP, colors: "fine"'], ["webp/80", "lossless=true", "WebP, lossless: true", "photos"], ["webp/80", "lossless=true", "WebP, lossless: true", "screens"], ["jpeg/80", "effort=fast", 'JPEG, effort: "fast"'], ["jpeg/80", "effort=small", 'JPEG, effort: "small"'],
    ["jpeg/80", "colors=fine", 'JPEG, colors: "fine"'], ["jpeg/90", "colors=simple", 'JPEG at quality 90, colors: "simple"'], ["png/100", "effort=fast", 'PNG, effort: "fast"'], ["png/100", "effort=small", 'PNG, effort: "small"']];
const changed = (list, key, i) => typical(list, p => p.changes[key]?.[i], v => v - 1);
function options(d) {
    const of = kind => kind ? d.options.filter(p => rows.find(r => r.id === kind).kinds.includes(p.kind)) : d.options, heads = optionRows.filter(([key, what, , kind]) => kind !== "screens" && d.options.some(p => p.changes[`${key}/${what}`]));
    const lines = optionRows.map(([key, what, name, kind]) => [kind ? `${name} (${rows.find(r => r.id === kind).name.toLowerCase()})` : name, ...[1, 0].map(i => changed(of(kind), `${key}/${what}`, i))]).filter(l => l.slice(1).some(Number.isFinite));
    return more("What each option changes", "<p>A lower <code>quality</code> saves the most bytes, and a smaller size the most time. These are the others, next to a file with quality 80 if nothing else is said. Without a number, Kotsubu chooses a quality for each picture.</p>", table(["Usual change", "Bytes", "Time"], lines.map(([name, ...v]) => [name, ...v.map(change)])),
        table(["Usual change", ...heads.map(r => [r[2], ["Bytes", "Time"]])], kinds(d.options).map(k => [k.name, ...heads.flatMap(([key, what]) => [1, 0].map(i => change(changed(k.list, `${key}/${what}`, i))))])), lossless(d));
}
function lossless(d) {
    const same = d.options.filter(p => p.same), m = id => ms(median(same.map(p => p.same[id][0]))), part = id => change(median(same.map(p => p.same[id][1] / p.same["k-lossless"][1] - 1)));
    return same.length ? table(["Lossless WebP, the same small picture", "Usual time", "Bytes"], [["Kotsubu", m("k-lossless"), "–"], ['Kotsubu, effort: "small"', m("k-lossless-small"), part("k-lossless-small")], ["libwebp in sharp", m("s-lossless"), part("s-lossless")], ["libwebp, its smallest files", m("s-lossless-best"), part("s-lossless-best")]]) : "";
}
/** WebP animations with the same points, which are measured apart from everything else, because libwebp takes up to minutes for one. Other files than ours, in %: files, mean, median, and how many are smaller. */
const animations = {
    version: "0.15.0",
    rows: [["Recordings of screens", "360", [107, 28, 19, 15], [114, 34, 22, 10]], ["Others", "360", [98, 13, 9, 23], [102, 7, 7, 19]], ["Recordings of screens", "1000", [63, 40, 29, 8], [64, 44, 23, 0]], ["Others", "1000", [17, 19, 10, 4], [21, 5, 9, 6]]],
    short: "WebP animations at the same points: with its smallest and slowest setting, sharp’s files are 28% larger than ours for recordings of screens and 13% for others, and FFmpeg’s 34% and 7%. Nearly one in five of sharp’s is smaller than ours. The usual one takes sharp 21 s, FFmpeg 1.1 s and Kotsubu 0.03 s. ",
};
const moving = () => more("Animations", table(["How much larger than ours", "At most", ...["sharp", "FFmpeg"].map(name => [name, ["Files", "Mean", "Median", "Smaller than ours"]])], animations.rows.map(([name, side, ...others]) => [name, `${side} px`, ...others.flatMap(([files, mean, middle, smaller]) => [files, `+${mean}%`, `+${middle}%`, smaller])])),
    `<p>These are WebP files of Kotsubu ${animations.version} at quality 62, 74 and 80, and those of the others with the same points of SSIMULACRA2, as the mean of up to 12 frames. All programs wrote the same frames, in the same size. sharp used its options <code>minSize</code> and <code>mixed</code> with effort 6, and FFmpeg compression level 6.</p>
  <p>The times are medians of 47 files with at most 360 pixels at quality 80, or 75 with FFmpeg. Ours includes reading and resizing the source. The others only wrote the file.</p>
  <p>Of 243 animations with at most 360 pixels, 233 were measured. Kotsubu refuses 4 that are above its limits and 1 damaged file, and 5 with more than 400 different frames were left out. If a program has no file with as many points, or none with as few, that animation isn’t in its column. At most 1000 pixels, only 90 were measured: those with at least 700 pixels and at most 200 different frames, without the damaged file and 16 whose exact frames would be too large for this comparison.</p>`);
/** Only the files that change, because a median of all of them would be 0 after a small version. There is no time: the package before runs less often in a row, so it's never as warm. */
function before(d) {
    const ways = [["webp/80", "WebP"], ["jpeg/80", "JPEG"], ["png/100", "PNG"]], other = (p, key) => { const c = p.changes[key + "/before"]; return c && (c[1] !== 1 || c[2]) ? c : null; };
    const lines = d.before ? ways.flatMap(([key, name]) => kinds(d.options).slice(1).map(k => { const some = k.list.map(p => other(p, key)).filter(Boolean), score = typical(some, c => c[2]); return some.length && [name, k.name, `${some.length} of ${whole(k.list.length)}`, change(typical(some, c => c[1]) - 1), Number.isFinite(score) ? points(score).text : "–"]; }).filter(Boolean)) : [];
    return lines.length ? more(`What is new since ${d.before}`, `<p>These files change with <code>quality: 80</code> and at most 360 px, and all others keep their bytes.${d.before === "0.11.0" ? " Without a <code>quality</code>, all JPEG, WebP and AVIF files with losses are different now: it was 90, and Kotsubu chooses it for each picture since 0.12.0." : ""} The changes are medians. Animations have no score here. <a href="https://github.com/cp-20/kotsubu/blob/main/CHANGELOG.md">The changelog</a> says why.</p>`, table(["Result", "Source", "Files that change", "Bytes", "Points"], lines)) : "";
}

/* ---- Other languages ---- */
/** Runtimes with both modules have two lines in runtimes.json. The list has the faster one, and the table has all. */
function runtimes(r) {
    if (!r) return "";
    const [base] = r.runtimes, all = r.runtimes.map(x => { const v = x.warm.map((t, i) => t !== null && base.warm[i] !== null ? t / base.warm[i] : NaN); return { ...x, of: x.id.replace(/-(usual|plain)$/, ""), v: median(v), low: quantile(v, .1), high: quantile(v, .9) }; });
    const best = Object.values(Object.groupBy(all, l => l.of)).map(list => list.toSorted((x, y) => x.v - y.v)[0]).sort((x, y) => (y.of === all[0].of) - (x.of === all[0].of) || x.v - y.v), own = l => l.of === all[0].of || l.of === "go";
    const title = l => own(l) && l.of !== "go" ? l.engine : best.filter(o => o.name === l.name).length > 1 ? `${l.name} (${l.engine})` : l.name, near = best.slice(1).filter(l => l.v < 1.1 && l.of !== "go"), go = best.find(l => l.of === "go"), factor = v => v.toFixed(v < 1.1 ? 2 : 1);
    const same = all.every(l => !l.other.length), without = (r.left ?? []).filter(l => !all.some(x => x.of === l.id.replace(/-(usual|plain)$/, ""))), mb = v => Number.isFinite(v) ? size(v * 1e6) : "–", memory = all.some(l => Number.isFinite(l.memory));
    // Of a runtime with two compilers, only the faster one
    const far = best.slice(1).filter((l, i, rest) => !near.includes(l) && ![...near, ...rest.slice(0, i)].some(o => o.name === l.name)), most = Math.max(1, ...far.map(l => l.v));
    const line = (l, name, note) => `<div${own(l) ? ' class="k"' : ""} style="--v:${(l.v / most).toFixed(4)}"><span>${html(name)}${note ? ` <small>${html(note)}</small>` : ""}</span><b>${l === best[0] ? "1" : factor(l.v)}×</b><i></i></div>`;
    return section(go ? `In Go, ${factor(go.v)} times as long as in Node.js` : "In other runtimes", [`${go ? 'There is <a href="https://github.com/cp-20/kotsubu/blob/main/go/README.md">a package</a> that needs no cgo and uses wazero. ' : ""}The module also runs outside of JavaScript${same ? ", and makes the same bytes everywhere" : ""}. In other languages, a program has to copy the bytes in and out itself.`],
        go ? `<code class="line">go get github.com/cp-20/kotsubu/go</code>` : "", `<div class="runs">${line(best[0], best[0].name, near.length ? `and ${and(near.map(title))}: at most ${factor(Math.max(...near.map(l => l.v)))}×` : "")}${far.map(l => line(l, l.of === "go" ? l.name : title(l), l.of === "go" ? "" : l.version)).join("")}</div>`,
        more(memory ? "Both modules, the start and the memory" : "Both modules, and the start", table(["Runtime", "Compiler", "Relaxed SIMD", "Time", "4 of 5 pictures", "Compile", "From its cache", "First picture", ...memory ? ["Memory"] : []], all.map(l => [`${l.name} ${l.version}`, l.engine, l.module === "usual" ? "yes" : "no", `${l.v.toFixed(2)}×`, `${l.low.toFixed(2)} to ${l.high.toFixed(2)}`, ms(l.compile), Number.isFinite(l.cached) ? ms(l.cached) : "–", ms(median(l.first)), ...memory ? [mb(l.memory)] : []])),
            `<p>The module in the npm package has relaxed SIMD. Not every compiler knows that, so there is also a build without it. The Go package has that one. ${same ? "Its results have the same bytes." : ""}</p><p>All of this ran on one CPU. V8, Bun and SpiderMonkey start at once and optimize later, so their time to compile means something else than that of the others.${memory ? " The memory is the most that a process needs while it converts one photo of 12 megapixels several times, measured once. For Wasmtime, Wasmer, WasmEdge and WAMR, that process reads a module that is already compiled, and all others compile it, too." : ""}</p>`,
            ...without.length ? [`<p>Not possible: ${[...new Set(without.map(l => `${html(l.id.replace(/-(usual|plain)$/, "").replace(/^(\w)(\w*)-(.*)$/, (_, a, b, c) => `${a.toUpperCase()}${b} (${c})`))}, because ${html(l.why.replace(/^.*?: /, "").replace(/\.$/, ""))}`))].join("; ")}.</p>`] : []));
}


/** The whole page. Each picture of `d` has its `format`. `style` is page.css, `script` lets the grains fall, and `first` is the title of the first page. */
export function compare(d, others, { style = "", script = "", first = "" } = {}) {
    const s = d.server, e = d.equal[360], wide = d.equal[1000] ?? [], [k, o, f] = usual(d.whole, 360), large = usual(d.whole, 1000), by = faster(d.whole), machine = d.cpu.map(c => c.replace(/ \d+-Core Processor$/, "")).join(" or ");
    const own = formats.map(x => ({ ...x, list: d.whole.filter(p => p.format === x.id), equal: e.filter(p => p.format === x.id) })).filter(x => together(x.list, 360).length), row = (of, gain) => own.map(x => { const values = of(x); return { name: x.name, note: x.note, values, gain: gain(values, x) }; });
    const speed = measure({
        id: "speed", name: "Speed", claim: least(by) > 1.05 ? `${times(least(by))} times as fast` : `${ms(k)} for the usual picture`, programs, show: ms, all: [k, o, f],
        text: [`CPU time for the usual picture, without the start of FFmpeg. A larger result, with at most 1000 × 1000 pixels, takes ${ms(large[0])}, ${ms(large[1])} with sharp and ${ms(large[2])} with FFmpeg.`, "sharp and FFmpeg are native programs that use AVX. Kotsubu is WebAssembly in one thread."],
        rows: row(x => usual(x.list, 360), (_, x) => factor(least(faster(x.list)))), foot: "Bars are medians. The factor is that to the faster one of both, and compares each picture with itself first.",
    });
    const all = memory(d.whole), room = all.every(Number.isFinite), installed = s?.installed?.kotsubu ? [s.installed.kotsubu, s.installed.sharp, s.installed.ffmpeg] : null, less = v => part(v[0] / least(v.slice(1)) - 1);
    const space = room ? measure({
        id: "memory", name: "Memory", claim: all[0] < least(all.slice(1)) ? `${percent(1 - all[0] / least(all.slice(1)))} less` : `${size(all[0])} for the usual picture`, programs, show: size, all,
        text: ["What a process needs for the usual picture, without Node.js itself, which Kotsubu and sharp share. FFmpeg is a process of its own.", installed ? `To install, it’s ${size(installed[0])}, instead of ${size(installed[1])} for sharp and ${size(installed[2])} for FFmpeg.` : ""],
        rows: row(x => memory(x.list), less),
    }) : "";
    const looks = quality(d.whole), up = looks[0] - Math.max(looks[1], looks[2]), closer = measure({
        id: "quality", name: "Quality", claim: up > 3 ? "Closer to the original" : up < -3 ? "Not as close to the original" : "About the same", programs, show: v => String(Math.round(v)), most: 100, all: looks,
        text: ["Points of SSIMULACRA2 for the whole conversion at quality 80. 100 is the same picture, and its authors call 70 high quality.", "It depends on which way to make a picture smaller counts as right. This is the average of two, and the table below has both."],
        rows: row(x => quality(x.list), v => points(v[0] - Math.max(v[1], v[2]))),
    });
    const ratio = shares(e, "webp"), webp = bytes(e, "webp"), files = measure({
        id: "files", name: "File size", claim: webp.every(v => v < 0) ? `${range(webp).replace(/^(\d)/, "$1")}` : "About the same", programs, show: percent, all: ratio,
        text: ["Bytes of a WebP file with the same points of quality. sharp is 100%. It has its usual settings, and FFmpeg those that make its smallest file.", `JPEG files are ${range(bytes(e, "jpeg"))}.${wide.length ? ` With at most 1000 × 1000 pixels, WebP files are ${range(bytes(wide, "webp"))}, and JPEG files ${range(bytes(wide, "jpeg"))}.` : ""}`],
        rows: own.map(x => { const values = shares(x.equal, "webp"); return { name: x.name, note: x.note, values: Number.isFinite(values[0]) ? values : [], gain: part(least(bytes(x.equal, "webp").map(v => -v)) * -1) }; }), foot: animations.short + "The AVIF photos have the same pixels as other files here.",
    });
    const fast = typical(together(d.whole, 360), r => r.fast), ratioOf = (format, other) => typical(e, p => p[format][other]), scored = (list, side) => together(list, side).filter(r => who.every(w => Number.isFinite(r[w][4])));
    const tables = [
        more("Time by kind of picture", table(["CPU time", ...[360, 1000].map(side => [`At most ${side} px`, programs])], kinds(d.whole).map(l => [l.name, ...[360, 1000].flatMap(side => usual(l.list, side).map(ms))])), Number.isFinite(fast) ? `<p>With its fastest setting for WebP (effort 0), sharp takes ${ms(fast)} instead of ${ms(o)}, and our files are ${larger(ratioOf("webp", "sfast"))} at the same quality.</p>` : ""),
        room ? more("Memory by kind of picture", table(["Median", ...[360, 1000].map(side => [`At most ${side} px`, programs])], kinds(d.whole).map(l => [l.name, ...[360, 1000].flatMap(side => memory(l.list, side).map(v => Number.isFinite(v) ? size(v) : "–"))]))) : "",
        more("Bytes by kind of picture", table(["Our bytes next to", ...["WebP", "JPEG", "Lossless WebP"].map(name => [name, programs.slice(1)])], kinds(e).map(l => [l.name, ...["webp", "jpeg", "lossless"].flatMap(format => bytes(l.list, format).map(change))]).filter(r => r.slice(1).some(v => v !== "–"))), `<p>With its option mozjpeg, our JPEG files are ${larger(ratioOf("jpeg", "sbest"))} than those of sharp.</p>`),
        moving(),
        more("Quality by kind of picture", `<p>${reference}</p>`, table(["Points", "Pixels", ["If Lanczos is right", programs], ["If averages are right", programs], ["Our bytes next to", programs.slice(1)]], kinds(d.whole).flatMap(l => [360, 1000].filter(side => scored(l.list, side).length).map(side => [l.name, side, ...[3, 4].flatMap(i => who.map(w => Math.round(typical(scored(l.list, side), r => r[w][i])))), ...["s", "f"].map(w => change(typical(together(l.list, side), r => r.k[2] / r[w][2] - 1)))]))),
            `<p>With FFmpeg's usual settings, our files are ${change(ratioOf("webp", "f"))} as WebP, ${change(ratioOf("jpeg", "f"))} as JPEG, ${change(ratioOf("png", "f"))} as PNG and ${change(ratioOf("lossless", "f"))} as lossless WebP. FFmpeg got filters that keep the edges of transparent pictures right. Without them, these are too dark. It ignores color profiles.</p>`),
        s ? more("One new process for each picture", table(["Until the file is there", "Time"], [["FFmpeg", ms(s.start.ffmpeg[1])], ["Node.js with Kotsubu", ms(s.start.kotsubu[1])], ["Node.js with sharp", ms(s.start.sharp[1])]]), Number.isFinite(s.start["kotsubu, warmUp"]?.[1]) ? `<p>Kotsubu doesn’t call <code>warmUp()</code> here, which is for servers and Workers. With it, one picture takes ${ms(s.start["kotsubu, warmUp"][1])}.</p>` : "") : "",
        options(d), before(d),
        more("How this was measured", `<p>On ${html(d.date)}, on an ${html(machine)}, with ${whole(d.whole.length)} of the public pictures on the <a href="./">first page</a>, each as a WebP at quality 80. Kotsubu needs that number for a fair comparison, because it would choose a quality for each picture. All programs took turns on the same machine. The numbers are medians, and a time is the CPU time of all threads. It is measured here, not estimated for Cloudflare as on the first page. <a href="https://github.com/cp-20/kotsubu/tree/main/bench">The commands and all numbers</a> are in the repository.</p>
  <p>For the bytes at the same quality, every program got the same small picture and wrote it at several qualities. Whoever needs fewer bytes for the same score is better. This leaves out how each one makes a picture smaller. A picture that a program refuses is in no median.</p>
  <p>Kotsubu ${html(d.version)} runs in ${html(d.node.replace("v", "Node.js "))}. sharp ${html(d.sharp.version)} has libvips ${html(d.sharp.vips)} and libwebp ${html(d.sharp.webp)}. FFmpeg ${html(d.ffmpeg.version)} is <a href="${html(d.ffmpeg.source)}">this build</a>. sharp and FFmpeg can use several threads, and Kotsubu has one.</p>`,
            room ? "<p>The memory is the most that a new process needs for one picture, as the median of three. For Kotsubu and sharp, that’s without an empty Node.js. How much this one needs depends on the state of the machine, which moves both numbers together by up to 6 MB.</p>" : ""),
    ];
    return page({
        title: "On a server", about: "Kotsubu next to sharp and FFmpeg on a server: speed, memory, quality and file size for the same public pictures, and its times in Go and other runtimes.", other: ["./", "In a Worker"], style,
        top: hero({
            title: headline(d), lead: `The same ${whole(d.whole.length)} public pictures with three programs, each as a WebP of at most 360 pixels at quality 80.`, clock: s ? `Pictures in one second on ${s.cpus} CPUs, in real time` : "",
            jars: s ? [["Kotsubu", s.rate.kotsubu, "WebAssembly"], ["sharp", Math.max(s.rate.sharp, s.rate["sharp-threads"] ?? 0), "native"], ["FFmpeg", s.rate.ffmpeg, "one process for each"]] : [],
            numbers: [["speed", "Speed", ms(k), `sharp ${ms(o)}, FFmpeg ${ms(f)}`], ...room ? [["memory", "Memory", size(all[0]), `sharp ${size(all[1])}, FFmpeg ${size(all[2])}`]] : [], ["quality", "Quality", `${Math.round(looks[0])} points`, `sharp ${Math.round(looks[1])}, FFmpeg ${Math.round(looks[2])}`], ["files", "File size", `${range(webp).match(/^[\d to]+%/)?.[0].replace(" to ", "–") ?? "0%"}`, webp.every(v => v < 0) ? "smaller at the same quality" : "at the same quality"]],
        }),
        body: [speed, space, closer, files, cons("What isn’t good yet", [], weak(d, own)), runtimes(others), first && next("./", "In a Cloudflare Worker", first), `<section><h2>All numbers</h2>${tables.join("")}</section>`],
        footer: `<span>Kotsubu ${html(d.version)}, ${html(d.date)}</span>`, script: script && s ? `<script type="module">${script}</script>\n` : "",
    });
}

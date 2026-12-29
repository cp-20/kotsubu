// The second page: Kotsubu next to sharp and FFmpeg, in other runtimes, with its options, and next to the version before.
// Everything is calculated here, when the page is made. The only script lets the grains fall, and all numbers are there without it.
import { median, ms, percent, quantile, rows, size, times } from "./stats.mjs";

const html = text => String(text).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll('"', "&quot;"), whole = n => Math.round(n).toLocaleString("en"), known = list => list.filter(Number.isFinite);
const change = v => { if (!Number.isFinite(v)) return "–"; const p = Math.abs(100 * v), text = p < .95 ? p.toFixed(1) : p.toFixed(0); return Number(text) ? `${v > 0 ? "+" : "−"}${text}%` : "0%"; }, all = { id: "all", name: "All pictures" };
/** The kinds of the first page that have such pictures, after all of them together */
const kinds = list => [all, ...rows].map(row => ({ ...row, list: row === all ? list : list.filter(p => row.kinds.includes(p.kind)) })).filter(row => row.list.length);

/* ---- Parts of the page ---- */
/** The longest bar. If one is much longer than the others, it gets a gap instead of making the others tiny. */
function longest(values) {
    const v = values.toSorted((a, b) => a - b), last = v.findIndex((x, n) => n >= (v.length - 1) / 2 && x > 0 && v[n + 1] > 2.5 * x);
    return last < 0 ? v.at(-1) || 1 : v[last] * 1.25;
}
/** A column is a name, or [a name for several, their names]. Then the head has two lines, and three programs fit next to each other on a phone. */
const cells = (list, tag = "td") => `<tr>${list.map(c => `<${tag}>${html(c)}</${tag}>`).join("")}</tr>`;
const table = (head, body) => `<div class="scroll"><table><thead>${head.some(Array.isArray) ? `<tr>${head.map(h => Array.isArray(h) ? `<th class="group" colspan="${h[1].length}">${html(h[0])}</th>` : `<th rowspan="2">${html(h)}</th>`).join("")}</tr>${cells(head.filter(Array.isArray).flatMap(h => h[1]), "th")}` : cells(head, "th")}</thead><tbody>${body.map(r => cells(r)).join("")}</tbody></table></div>`;
const more = (title, ...inside) => `<details><summary>${html(title)}</summary><div>${inside.join("")}</div></details>`;
/** A title with a few words on the left, and what it is about on the right */
const section = (title, answer, ...inside) => `<section class="split"><div><h2>${html(title)}</h2>${answer.filter(Boolean).map((a, i) => `<p${i ? ' class="note"' : ""}>${a}</p>`).join("")}</div><div class="show">${inside.join("")}</div></section>`;
const facts = list => `<div class="facts">${list.map(([value, name, note]) => `<div><span class="big">${html(value)}</span><b>${html(name)}</b><small>${html(note)}</small></div>`).join("")}</div>`;
/** In a sentence: "photos", but "AVIF photos" */
const named = name => /^[A-Z][a-z]+( |$)/.test(name) ? name[0].toLowerCase() + name.slice(1) : name;

const and = list => list.length < 2 ? list.join("") : `${list.slice(0, -1).join(", ")} and ${list.at(-1)}`;

/* ---- On a server ---- */
/** Medians of the pictures that everybody converts, at one size */
const together = (list, side) => list.map(p => p["s" + side]).filter(r => r.k && r.s && r.f), usual = (list, side, i = 0) => { const own = together(list, side); return own.length ? ["k", "s", "f"].map(e => median(own.map(r => r[e][i]))) : []; };
const larger = v => Math.abs(v) < .005 ? "as large" : `${percent(Math.abs(v))} ${v < 0 ? "smaller" : "larger"}`, range = v => { const [a, b] = v.map(x => Math.round(100 * Math.abs(x))).sort((x, y) => x - y); return Math.sign(v[0]) !== Math.sign(v[1]) ? "about as large" : `${a === b ? a : `${a} to ${b}`}% ${v[0] < 0 ? "smaller" : "larger"}`; };
/** Our bytes against sharp's usual settings and FFmpeg's best ones, each as a part of theirs. `equal` is a list of its own, so its rows are found by the names of the pictures. */
const bytes = (equal, format, list) => { const at = new Map(equal.map(p => [p.id, p[format]])); return ["s", "fbest"].map(other => median(list.map(p => at.get(p.id)?.[other]).filter(v => v != null))); };
/** How many times as fast as the faster one of both others */
const faster = ([k, s, f]) => Math.min(s, f) / k;
/** The title of this page, which the first page has, too */
export const headline = d => { const by = faster(usual(d.whole, 360)); return by > 1.05 ? `On a server, ${times(by)} times as fast as sharp and FFmpeg` : "On a server, next to sharp and FFmpeg"; };

/** Pictures per second as grains, or nothing if that wasn't measured */
function hero(d) {
    const s = d.server, [k, o, f] = usual(d.whole, 360), rates = s && [["k", "Kotsubu", s.rate.kotsubu, "WebAssembly"], ["o", "sharp", Math.max(s.rate.sharp, s.rate["sharp-threads"] ?? 0), "native"], ["o", "FFmpeg", s.rate.ffmpeg, "one process for each"]];
    return `<div class="hero${s ? "" : " alone"}">
  <div><h1>${html(headline(d))}</h1><p class="lead">The usual small WebP takes <b>${ms(k)}</b> of CPU time, instead of ${ms(o)} with sharp and ${ms(f)} with FFmpeg without its start. Both of them are native programs that use AVX.</p></div>
  ${s ? `<div><div class="jars">${rates.map(([color, name, n, note]) => `<div class="jar ${color}"><canvas role="img" aria-label="${name}: ${whole(n)} pictures in a second" data-count="${Math.round(n)}"></canvas><span class="big">${whole(n)}</span><b>${name}</b><small>${note}</small></div>`).join("")}</div><p class="clock"><b id="clock">1.00 s</b><span>Pictures in one second on ${s.cpus} CPUs, in real time</span><button type="button" id="again" hidden>Again</button></p></div>` : ""}
</div>`;
}

/** Where the others are better, from the numbers: what, who, and how much */
function better(d) {
    const s = d.server, e = d.equal[360], lines = kinds(d.whole).slice(1), list = [], pairs = v => [["sharp", v[1]], ["FFmpeg", v[2]]];
    for (const l of lines) { const v = usual(l.list, 360), won = pairs(v).filter(([, x]) => x < v[0]).sort((a, b) => a[1] - b[1]); if (won.length) list.push([l.name, won, `${and(won.map(([name, x]) => `${ms(x)} with ${name}`))}, instead of ${ms(v[0])}`]); }
    for (const [format, name] of [["webp", "WebP"], ["jpeg", "JPEG"]]) for (const l of lines) { const v = bytes(e, format, l.list), won = [["sharp", v[0]], ["FFmpeg", v[1]]].filter(([, x]) => x >= .005); if (won.length) list.push([`${l.name} as ${name}`, won, `Kotsubu’s files are ${larger(Math.max(...known(v)))}`]); }
    // Only if both ways to make the right picture say so
    const scores = (list, i) => { const own = together(list, 360).filter(r => ["k", "s", "f"].every(who => Number.isFinite(r[who][i]))); return own.length ? ["k", "s", "f"].map(who => median(own.map(r => r[who][i]))) : [0, 0, 0]; };
    for (const l of lines) {
        const v = scores(l.list, 3), a = scores(l.list, 4), won = pairs(v).filter((_, i) => v[i + 1] - v[0] >= 3 && a[i + 1] - a[0] >= 3);
        if (won.length) list.push([`Details of ${named(l.name)}`, won, `They score ${and(won.map(([name, x]) => `${Math.round(x)} with ${name}`))}, instead of ${Math.round(v[0])}`]);
        // A median hides a part of a kind that is much worse than with both others.
        else { const own = together(l.list, 360).filter(r => ["k", "s", "f"].every(who => Number.isFinite(r[who][4]))), far = own.filter(r => ["s", "f"].every(who => [3, 4].every(i => r[who][i] - r.k[i] >= 10))).length; if (far >= own.length / 10 && far) list.push([`${l.name} with small text`, pairs(v), `Clearly worse with Kotsubu in ${whole(far)} of ${whole(own.length)}`]); }
    }
    const refused = d.whole.filter(p => !p.s360.k && (p.s360.s || p.s360.f)).length;
    if (refused) list.push(["Long animations", [["sharp"], ["FFmpeg"]], `Kotsubu refuses ${whole(refused)} of the pictures, mostly these`]);
    if (s && s.start.ffmpeg[1] < s.start.kotsubu[1]) list.push(["One process for each picture", [["FFmpeg"]], `${ms(s.start.ffmpeg[1])} with its start, instead of ${ms(s.start.kotsubu[1])} for Node.js with Kotsubu`]);
    list.push(["Crops, filters or video", [["sharp"], ["FFmpeg"]], "Kotsubu only makes pictures smaller and converts them"]);
    return list;
}

const reference = "Both others make a picture smaller with a Lanczos filter, which is sharp and leaves halos. Kotsubu does the same for JPEG, WebP and AVIF, and takes averages for PNG and GIF. So the score (SSIMULACRA2) of a whole conversion depends on which way counts as right. The table has both.";
const programs = ["Kotsubu", "sharp", "FFmpeg"];
function server(d) {
    const s = d.server, e = d.equal[360], lines = kinds(d.whole), o = usual(d.whole, 360)[1], ratio = (format, other) => median(known(e.map(p => p[format][other]))), both = format => [ratio(format, "s"), ratio(format, "fbest")];
    const same = d.options.filter(p => p.same), exact = id => median(same.map(p => p.same[id][0]));
    // "8–19%" or "3%" with the word for it, or "0%" if one of both is the other way round
    const files = (format, name, note) => { const v = both(format), [a, b] = v.map(x => Math.round(100 * Math.abs(x))).sort((x, y) => x - y), mixed = Math.sign(v[0]) !== Math.sign(v[1]); return [mixed ? "±" + b + "%" : a === b ? `${a}%` : `${a}–${b}%`, mixed ? `${name} files, larger or smaller` : `${v[0] < 0 ? "smaller" : "larger"} ${name} files`, note ?? `${percent(Math.abs(v[0]))} than sharp’s, ${percent(Math.abs(v[1]))} than FFmpeg’s`]; };
    const smaller = ["webp", "jpeg"].every(format => both(format).every(v => v < 0)), wide = d.equal[1000], pair = format => range(["s", "fbest"].map(other => median(known(wide.map(p => p[format][other])))));
    const large = wide?.length ? `With at most 1000 pixels, WebP files are ${pair("webp")}, JPEG files ${pair("jpeg")}, and lossless WebP files ${pair("lossless")}.` : "";
    const fast = median(together(d.whole, 360).map(r => r.fast)), warm = s?.start["kotsubu, warmUp"]?.[1];
    // One bar for each kind: how many times as fast. The slower ones have no bar.
    const speeds = lines.slice(1).map(l => ({ ...l, by: faster(usual(l.list, 360)) })).filter(l => Number.isFinite(l.by)).sort((a, b) => b.by - a.by), slow = speeds.filter(l => l.by < 1), most = longest(speeds.map(l => l.by));
    const quality = lines.flatMap(l => [360, 1000].map(side => { const own = together(l.list, side).filter(r => ["k", "s", "f"].every(i => Number.isFinite(r[i][4]))), v = i => ["k", "s", "f"].map(who => Math.round(median(own.map(r => r[who][i])))); return own.length ? [l.name, side, ...v(3), ...v(4), ...["s", "f"].map(i => change(median(together(l.list, side).map(r => r.k[2] / r[i][2] - 1))))] : null; })).filter(Boolean);
    const busy = s ? [["Memory for a usual picture", [s.memory.kotsubu.usual * 2 ** 20, s.memory.sharp.usual * 2 ** 20], size], ["Installed files", s.installed?.kotsubu ? [s.installed.kotsubu, s.installed.sharp, s.installed.ffmpeg] : [], size], ["New process with one picture", [s.start.kotsubu[1], s.start.sharp[1], s.start.ffmpeg[1]], ms]].filter(([, v]) => v.length) : [], least = v => v[0] === Math.min(...v);
    return [
        section(smaller ? "Its files are smaller, too" : "The size of the files", ["At the same quality, measured with SSIMULACRA2. sharp has its usual settings, and FFmpeg those that make its smallest file.", large], facts([files("jpeg", "JPEG"), files("webp", "WebP"), files("lossless", "lossless WebP", same.length ? `but in ${ms(exact("k-lossless"))}, and libwebp needs ${ms(exact("s-lossless"))} or more` : undefined)])),
        section("When to take another one", [], `<ul class="other">${better(d).map(([what, by, much]) => `<li><b>${html(what)}</b><em>${by.map(([name]) => name).join(" or ")}</em><span>${html(much)}</span></li>`).join("")}</ul>`),
        section(!slow.length ? "Faster for every kind of picture" : slow.length < 3 ? `Faster for every kind but ${and(slow.map(l => named(l.name)))}` : `Faster for ${speeds.length - slow.length} of ${speeds.length} kinds`, ["How many times as fast as the faster one of both, for a WebP of at most 360 pixels."],
            `<div class="speeds">${speeds.map(l => l.by < 1 ? `<div class="slow"><span>${html(l.name)}</span><b>${times(1 / l.by)}× slower</b></div>` : `<div${l.by > most ? ' class="cut"' : ""} style="--v:${Math.min(1, l.by / most).toFixed(4)}"><span>${html(l.name)}</span><i></i><b>${l.by < 9.95 ? l.by.toFixed(1) : whole(l.by)}×</b></div>`).join("")}</div>`,
            more("Times for each kind", table(["CPU time", ...[360, 1000].map(side => [`At most ${side} px`, programs])], lines.map(l => [l.name, ...[360, 1000].flatMap(side => { const v = usual(l.list, side); return [0, 1, 2].map(i => ms(v[i])); })])),
                Number.isFinite(fast) ? `<p>With its fastest setting for WebP (effort 0), sharp takes ${ms(fast)} instead of ${ms(o)}, and our files are ${larger(ratio("webp", "sfast"))} at the same quality.</p>` : ""),
            more("Bytes for each kind", table(["Our bytes next to", ...["WebP", "JPEG", "Lossless WebP"].map(name => [name, programs.slice(1)])], lines.map(l => [l.name, ...["webp", "jpeg", "lossless"].flatMap(format => bytes(e, format, l.list).map(change))]).filter(r => r.slice(1).some(v => v !== "–"))),
                `<p>With its option mozjpeg, our JPEG files are ${larger(ratio("jpeg", "sbest"))} than those of sharp.</p>`),
            more("Quality of whole conversions", `<p>${reference}</p>`, table(["Points", "Pixels", ["If Lanczos is right", programs], ["If averages are right", programs], ["Our bytes next to", programs.slice(1)]], quality),
                `<p>With FFmpeg's usual settings, our files are ${change(ratio("webp", "f"))} as WebP, ${change(ratio("jpeg", "f"))} as JPEG, ${change(ratio("png", "f"))} as PNG and ${change(ratio("lossless", "f"))} as lossless WebP. FFmpeg got filters that keep the edges of transparent pictures right. Without them, these are too dark. It ignores color profiles.</p>`)),
        busy.length ? section(busy.slice(0, 2).every(([, v]) => least(v)) ? "Little to install, and little memory" : "Memory, and what is installed", [`For a server that stays warm.${Number.isFinite(warm) ? ` The new process doesn’t call <code>warmUp()</code>, which would take it ${ms(warm)}.` : ""}`],
            `<div class="scroll"><table class="busy"><thead><tr><th></th><th class="k">Kotsubu</th><th>sharp</th><th>FFmpeg</th></tr></thead><tbody>${busy.map(([name, v, text]) => `<tr><td>${name}</td>${[0, 1, 2].map(i => `<td${v[i] === Math.min(...v) ? ' class="best"' : ""}>${Number.isFinite(v[i]) ? text(v[i]) : "–"}</td>`).join("")}</tr>`).join("")}</tbody></table></div>`) : "",
    ].join("\n");
}

/* ---- Options, and the version before ---- */
const optionRows = [["webp/80", "effort=fast", 'WebP, effort: "fast"'], ["webp/80", "effort=small", 'WebP, effort: "small"'], ["webp/80", "colors=fine", 'WebP, colors: "fine"'], ["webp/80", "lossless=true", "WebP, lossless: true", "photos"], ["webp/80", "lossless=true", "WebP, lossless: true", "screens"], ["jpeg/80", "effort=fast", 'JPEG, effort: "fast"'], ["jpeg/80", "effort=small", 'JPEG, effort: "small"'],
    ["jpeg/80", "colors=fine", 'JPEG, colors: "fine"'], ["jpeg/90", "colors=simple", 'JPEG at quality 90, colors: "simple"'], ["png/100", "effort=fast", 'PNG, effort: "fast"'], ["png/100", "effort=small", 'PNG, effort: "small"']];
const typical = (list, key, i) => { const v = list.map(p => p.changes[key]).filter(Boolean).map(v => v[i]); return v.length ? median(v) - 1 : NaN; };
function options(d) {
    const of = kind => kind ? d.options.filter(p => rows.find(r => r.id === kind).kinds.includes(p.kind)) : d.options, heads = optionRows.filter((r, i) => i !== 4);
    const lines = optionRows.map(([key, what, name, kind]) => [kind ? `${name} (${rows.find(r => r.id === kind).name.toLowerCase()})` : name, ...[1, 0].map(i => typical(of(kind), `${key}/${what}`, i))]).filter(l => l.slice(1).some(Number.isFinite));
    const say = v => `${percent(Math.abs(v))} ${v < 0 ? "less" : "more"}`;
    const [quick, thin] = ["webp/80/effort=fast", "jpeg/80/colors=fine"].map(key => [0, 1].map(i => typical(d.options, key, i))), exact = [["screens", "Screenshots"], ["photos", "Photos"]].map(([kind, name]) => [name, typical(of(kind), "webp/80/lossless=true", 1)]).filter(([, v]) => Number.isFinite(v));
    const goals = [quick.every(Number.isFinite) && ['effort: "fast"', `${say(quick[0])} time and ${say(quick[1])} bytes, as WebP`], thin.every(Number.isFinite) && ['colors: "fine"', `Thin colored lines stay clear in JPEG files, for ${say(thin[1])} bytes`], exact.length && ["lossless: true", `Exact pixels as WebP. ${exact.map(([name, v], i) => `${i ? name.toLowerCase() : `${name} take`} ${times(v + 1)} times${i ? "" : " the bytes"}`).join(", and ")}`]].filter(Boolean);
    return section("You rarely need an option", ["A lower <code>quality</code> saves the most bytes, and a smaller size the most time."], `<dl class="goal">${goals.map(([name, what]) => `<div><dt><code>${html(name)}</code></dt><dd>${html(what)}</dd></div>`).join("")}</dl>`, more("What every option changes", table(["Usual change", "Bytes", "Time"], lines.map(([name, ...v]) => [name, ...v.map(change)])), "<p>At quality 80 if nothing else is said.</p>"),
        more("For each kind of picture", table(["Usual change", ...heads.map(r => [r[2], ["Bytes", "Time"]])], kinds(d.options).map(k => [k.name, ...heads.flatMap(([key, what]) => [1, 0].map(i => change(typical(k.list, `${key}/${what}`, i))))])), lossless(d)));
}
function lossless(d) {
    const same = d.options.filter(p => p.same), m = id => ms(median(same.map(p => p.same[id][0]))), part = id => change(median(same.map(p => p.same[id][1] / p.same["k-lossless"][1] - 1)));
    return same.length ? table(["Lossless WebP, the same small picture", "Usual time", "Bytes"], [["Kotsubu", m("k-lossless"), "–"], ['Kotsubu, effort: "small"', m("k-lossless-small"), part("k-lossless-small")], ["libwebp in sharp", m("s-lossless"), part("s-lossless")], ["libwebp, its smallest files", m("s-lossless-best"), part("s-lossless-best")]]) : "";
}
function before(d) {
    const list = d.options.filter(p => p.changes["webp/80/before"]), formats = [["webp/80", "WebP"], ["jpeg/80", "JPEG"], ["png/100", "PNG"]], of = (list, key, i) => change(typical(list, key + "/before", i)); if (!list.length) return "";
    const better = median(list.map(p => p.changes["webp/80/before"][2]).filter(v => v !== null));
    return section("Since version 0.3.0", ["For the usual picture, at the same number for quality."], facts([[of(list, "webp/80", 1), "bytes of WebP", "at quality 80"], [of(list, "jpeg/80", 0), "time for JPEG", "at quality 80"], [`${better < 0 ? "−" : "+"}${Math.abs(better).toFixed(1)}`, "points of quality", "as WebP, by SSIMULACRA2"]]),
        more("For each kind of picture", table(["Usual change", ...formats.map(f => [f[1], ["Bytes", "Time"]])], kinds(list).map(k => [k.name, ...formats.flatMap(([key]) => [1, 0].map(i => of(k.list, key, i)))])), "<p>Here, each picture counts the same. The changelog adds up the bytes and the time of all pictures of a kind, so that large ones count more, and has other numbers.</p>"));
}

/* ---- Other languages ---- */
/** Runtimes with both modules have two lines in runtimes.json. The chart has the faster one, and the table has all. */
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

/** The whole page. `style` is page.css and compare.css, `script` is grains.mjs, and `first` is the title of the first page. */
export function compare(d, others, { style = "", script = "", brand = "Kotsubu", first = "" } = {}) {
    const machine = d.cpu.map(c => c.replace(/ \d+-Core Processor$/, "")).join(" or "), data = [server(d), runtimes(others), options(d), before(d)];
    return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="#0a2b21">
<meta name="description" content="Kotsubu next to sharp and FFmpeg, in other runtimes, and with its options: time, bytes and quality for the same public pictures.">
<title>On a server · Kotsubu</title>
<style>${style}</style>
</head>
<body>
<div class="stage"><div class="wrap">
<header>
  ${brand}
  <nav><a href="./">In a Worker</a><a href="https://github.com/cp-20/kotsubu">GitHub</a><a href="https://www.npmjs.com/package/kotsubu">npm</a></nav>
</header>
${hero(d)}
</div></div>
<main class="wrap">
${data.filter(Boolean).join("\n")}
${first ? `<a class="next" href="./"><small>In a Cloudflare Worker</small><span class="big">${html(first)} →</span></a>` : ""}
<section class="split">
  <div><h2>How this was measured</h2><p>On ${html(d.date)}, on an ${html(machine)}. <a href="https://github.com/cp-20/kotsubu/tree/main/bench">The commands and all numbers</a> are in the repository.</p></div>
  <div class="show">
  <p>${whole(d.whole.length)} of the public pictures on the <a href="./">first page</a>, each as a WebP at quality 80. All programs took turns on the same machine. The numbers are medians, and a time is the CPU time of all threads. It is measured here, not estimated for Cloudflare as on the first page.</p>
  ${more("More about the method", `<p>For the bytes at the same quality, every program got the same small picture and wrote it at several qualities. Whoever needs fewer bytes for the same score (SSIMULACRA2) is better. This leaves out how each one makes a picture smaller. A picture that a program refuses is in no median. A dash means that something wasn't measured: animations can't be compared this way, and the AVIF photos and WebP screenshots have the same pixels as other files here.</p>
  <p>Kotsubu ${html(d.version)} runs in ${html(d.node.replace("v", "Node.js "))}. sharp ${html(d.sharp.version)} has libvips ${html(d.sharp.vips)} and libwebp ${html(d.sharp.webp)}. FFmpeg ${html(d.ffmpeg.version)} is <a href="${html(d.ffmpeg.source)}">this build</a>. sharp and FFmpeg can use several threads, and Kotsubu has one.</p>`)}
  </div>
</section>
<footer><span>Kotsubu ${html(d.version)}, ${html(d.date)}</span></footer>
</main>
${script && d.server ? `<script type="module">${script}</script>\n` : ""}</body>
</html>
`;
}

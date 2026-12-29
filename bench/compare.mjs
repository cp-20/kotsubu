// The second page: Kotsubu next to sharp and FFmpeg, in other runtimes, with its options, and next to the version before.
// Everything is calculated here, when the page is made. So it has no script and works everywhere.
import { median, ms, percent, quantile, rows, size, times } from "./stats.mjs";

const html = text => String(text).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll('"', "&quot;"), whole = n => Math.round(n).toLocaleString("en"), known = list => list.filter(Number.isFinite);
const change = v => { if (!Number.isFinite(v)) return "–"; const p = Math.abs(100 * v), text = p < .95 ? p.toFixed(1) : p.toFixed(0); return Number(text) ? `${v > 0 ? "+" : "−"}${text}%` : "0%"; }, all = { id: "all", name: "All pictures" };
/** The kinds of the first page that have such pictures, after all of them together */
const kinds = list => [all, ...rows].map(row => ({ ...row, list: row === all ? list : list.filter(p => row.kinds.includes(p.kind)) })).filter(row => row.list.length);

/* ---- Parts of the page ---- */
const who = ["k", "o", "t"], legend = names => `<div class="legend">${names.map((name, i) => `<span class="${who[i]}"><i></i>${html(name)}</span>`).join("")}</div>`;
const place = (line, at) => `--line:${line};--at:${at};--half:${(at + 1) >> 1};--side:${(at + 1) & 1};--third:${at > 1 ? 1 : 0};--rest:${(at + 1) % 3}`;
const nothing = `<span class="empty">–</span>`;
/** A bar for each program, which starts at 0. One that would be too long has a gap. */
const lengths = (values, most, text) => values.some(Number.isFinite) ? values.map((v, i) => Number.isFinite(v) ? `<div class="bar ${who[i]}${v > most ? " cut" : ""}" style="--v:${Math.min(1, v / most).toFixed(4)}"><i class="${who[i]}"></i><span>${text(v)}</span></div>` : "").join("") : nothing;
/** A bar to the left (we need less) or to the right of a line for each difference. The name of the other program is behind the line. */
const changes = (values, most, names) => values.some(Number.isFinite) ? values.map((v, i) => Number.isFinite(v) ? `<div class="change ${v < 0 ? "k" : "o"}${Math.abs(v) > most ? " cut" : ""}" style="--v:${change(v) === "0%" ? 0 : Math.min(1, Math.abs(v) / most).toFixed(4)}">${change(v) === "0%" ? "" : "<i></i>"}<span>${change(v)}</span>${names[i] ? `<small>${html(names[i])}</small>` : ""}</div>` : "").join("") : nothing;
/** The longest bar of a column. If a few are much longer than the others, they get a gap instead of making the others tiny. Many bars have
    the rule of the first page, and few of them only end where the next one is much longer. */
function longest(values) {
    const v = values.sort((a, b) => a - b), usual = 3 * v[Math.floor(v.length * .8)];
    if (v.length >= 20) return v.at(-1) > usual ? v.filter(x => x <= usual).at(-1) * 1.12 : v.at(-1);
    const last = v.findIndex((x, n) => n >= (v.length - 1) / 2 && x > 0 && v[n + 1] > 2.5 * x);
    return last < 0 ? v.at(-1) || 1 : v[last] * 1.25;
}
/** The same rows in several panels, as on the first page. A phone shows the rows in `first`, and the others after a tap. */
function panels(lines, list, first) {
    const rest = i => first && !first.includes(lines[i].id) ? " more" : "", begin = i => i === 1 && lines[0].id === "all" ? " begin" : "";
    return `<div class="panels${list.length === 2 ? " two" : ""}" style="--panels:${list.length}">${lines.map((l, i) => `<div class="name${begin(i)}${rest(i)}" style="${place(i, 0)}"><span>${html(l.name)}</span><small>${html(l.note ?? `${whole(l.list.length)} pictures`)}</small></div>`).join("")}${list.map((panel, at) => {
        const values = lines.map(l => panel.of(l.list)), most = Math.max(panel.least ?? 0, longest(known(values.flat()).map(Math.abs)));
        return `<div class="panel"><h3 style="${place(0, at)}">${html(panel.title(values[0]))}<small>${html(panel.note)}</small></h3>${lines.map((l, i) => `<div class="pair${begin(i)}${rest(i)}" style="${place(i, at)}"><small class="what">${html(panel.short)}</small>${panel.text ? lengths(values[i], most, panel.text) : changes(values[i], most, panel.names ?? [])}</div>`).join("")}</div>`;
    }).join("")}</div>${first && lines.some((_, i) => rest(i)) ? `<details class="kinds"><summary>All kinds of pictures</summary></details>` : ""}`;
}
const table = (head, body) => `<div class="scroll"><table><thead><tr>${head.map(h => `<th>${html(h)}</th>`).join("")}</tr></thead><tbody>${body.map(r => `<tr>${r.map(c => `<td>${html(c)}</td>`).join("")}</tr>`).join("")}</tbody></table></div>`;
const more = (title, ...inside) => `<details><summary>${html(title)}</summary><div>${inside.join("")}</div></details>`;
const section = (title, answer, ...inside) => `<section><h2>${html(title)}</h2>${answer.map(a => `<p>${a}</p>`).join("")}${inside.join("")}</section>`;

const and = list => list.length < 2 ? list.join("") : `${list.slice(0, -1).join(", ")} and ${list.at(-1)}`;

/* ---- On a server ---- */
/** Medians of the pictures that everybody converts, at one size */
const together = (list, side) => list.map(p => p["s" + side]).filter(r => r.k && r.s && r.f), usual = (list, side, i = 0) => { const own = together(list, side); return own.length ? ["k", "s", "f"].map(e => median(own.map(r => r[e][i]))) : []; };
const timePanel = side => ({ title: ([k, s, f]) => `${times(Math.min(s, f) / k)} times as fast`, note: `CPU time, to at most ${side} px`, short: `Time, ${side} px`, text: ms, of: list => usual(list, side) });
const larger = v => Math.abs(v) < .005 ? "as large" : `${percent(Math.abs(v))} ${v < 0 ? "smaller" : "larger"}`, range = v => { const [a, b] = v.map(x => Math.round(100 * Math.abs(x))).sort((x, y) => x - y); return Math.sign(v[0]) !== Math.sign(v[1]) ? "about as large" : `${a === b ? a : `${a} to ${b}`}% ${v[0] < 0 ? "smaller" : "larger"}`; };
/** Our bytes against sharp's usual settings and FFmpeg's best ones. `equal` is a list of its own, so its rows are found by the names of the pictures. */
const bytesPanel = (equal, format, name, note) => { const at = new Map(equal.map(p => [p.id, p[format]])); return { names: ["sharp", "FFmpeg"], title: v => `${name}: ${range(v)}`, note, short: name, of: list => ["s", "fbest"].map(other => median(list.map(p => at.get(p.id)?.[other]).filter(v => v != null))) }; };
const reference = "Both others make a picture smaller with a Lanczos filter, which is sharp and leaves halos. Kotsubu does the same for JPEG, WebP and AVIF, and takes averages for PNG and GIF. So the score (SSIMULACRA2) of a whole conversion depends on which way counts as right. The table has both.";
function server(d) {
    const s = d.server, e = d.equal[360], lines = kinds(d.whole), [k, o, f] = usual(d.whole, 360), ratio = (format, other) => median(known(e.map(p => p[format][other]))), one = d.whole.map(p => p.s360).filter(r => r.process && r.ffmpeg);
    const same = d.options.filter(p => p.same), exact = id => median(same.map(p => p.same[id][0])), seconds = same.length ? `${ms(exact("k-lossless"))}, and ${ms(exact("s-lossless"))} to ${ms(exact("s-lossless-best"))} with libwebp` : "";
    // Where the others are better, from the numbers
    const loses = lines.slice(1).flatMap(l => { const v = usual(l.list, 360); return v[0] > Math.min(v[1], v[2]) ? [`<b>${html(l.name)}</b> take ${ms(v[0])} instead of ${ms(v[1])} with sharp and ${ms(v[2])} with FFmpeg.`] : []; });
    for (const [format, name] of [["webp", "WebP"], ["jpeg", "JPEG"]]) for (const l of lines.slice(1)) { const v = bytesPanel(e, format, name).of(l.list), worse = ["sharp", "FFmpeg"].filter((_, i) => v[i] >= .005); if (worse.length) loses.push(`<b>${html(l.name)} as ${name}</b> are ${larger(Math.max(...known(v)))} than those of ${worse.join(" and ")}.`); }
    // Only if both ways to make the right picture say so
    const scores = (list, i) => { const own = together(list, 360).filter(r => ["k", "s", "f"].every(who => Number.isFinite(r[who][i]))); return own.length ? ["k", "s", "f"].map(who => median(own.map(r => r[who][i]))) : [0, 0, 0]; };
    for (const l of lines.slice(1)) { const v = scores(l.list, 3), a = scores(l.list, 4); if ([1, 2].some(i => v[i] - v[0] >= 3 && a[i] - a[0] >= 3)) loses.push(`<b>${html(l.name)}</b> lose more details when Kotsubu makes them small: they score ${Math.round(v[0])}, ${Math.round(v[1])} with sharp and ${Math.round(v[2])} with FFmpeg (SSIMULACRA2).`);
        // A median hides a part of a kind that is much worse than with both others.
        else { const own = together(l.list, 360).filter(r => ["k", "s", "f"].every(who => Number.isFinite(r[who][4]))), far = own.filter(r => ["s", "f"].every(who => [3, 4].every(i => r[who][i] - r.k[i] >= 10))).length; if (far >= own.length / 10 && far) loses.push(`<b>${html(l.name)}:</b> in ${whole(far)} of ${whole(own.length)}, small details such as text come out clearly worse than with both others (10 points of SSIMULACRA2 or more).`); }
    }
    if (ratio("lossless", "s") >= .005) loses.push(`<b>Lossless WebP files</b> are ${range(["s", "fbest"].map(i => ratio("lossless", i)))}${seconds ? `. But one takes ${seconds}` : ""}.`);
    const refused = d.whole.filter(p => !p.s360.k && (p.s360.s || p.s360.f)).length, start = [median(one.map(r => r.process)), median(one.map(r => r.ffmpeg))];
    if (refused) loses.push(`<b>Long animations</b> are most of what Kotsubu refuses (${whole(refused)} of the pictures).`);
    if (start[1] < start[0]) loses.push(`<b>One program for each picture:</b> FFmpeg takes ${ms(start[1])} with its start, and Node.js with Kotsubu ${ms(start[0])}.`);
    loses.push("sharp has many more functions, such as crops and filters, and FFmpeg does video.");
    const wide = d.equal[1000], pair = format => range(["s", "fbest"].map(other => median(known(wide.map(p => p[format][other])))));
    const large = wide?.length ? ` The bytes are those of pictures with at most 360 pixels. With at most 1000, WebP files are ${pair("webp")}, JPEG files ${pair("jpeg")}, and lossless WebP files ${pair("lossless")} (${whole(wide.length)} pictures).` : "";
    const facts = s ? [["Pictures per second", `${s.cpus} CPUs, more is better`, [s.rate.kotsubu, Math.max(s.rate.sharp, s.rate["sharp-threads"] ?? 0), s.rate.ffmpeg], whole], ["Memory for a usual picture", "less is better", [s.memory.kotsubu.usual * 2 ** 20, s.memory.sharp.usual * 2 ** 20], size],
        ["New process with one picture", "less is better", [s.start.kotsubu[1], s.start.sharp[1], s.start.ffmpeg[1]], ms], ["Installed files", "less is better", s.installed?.kotsubu ? [s.installed.kotsubu, s.installed.sharp, s.installed.ffmpeg] : [], size]].filter(([, , v]) => v.length) : [];
    const fast = median(together(d.whole, 360).map(r => r.fast)), warm = s?.start["kotsubu, warmUp"]?.[1];
    const quality = lines.flatMap(l => [360, 1000].map(side => { const own = together(l.list, side).filter(r => ["k", "s", "f"].every(i => Number.isFinite(r[i][4]))), v = i => ["k", "s", "f"].map(who => Math.round(median(own.map(r => r[who][i])))).join(" / "); return own.length ? [l.name, `${side} px`, v(3), v(4), ...["s", "f"].map(i => change(median(together(l.list, side).map(r => r.k[2] / r[i][2] - 1))))] : null; })).filter(Boolean);
    return section("On a server: this, sharp or FFmpeg?", [`The usual small picture takes ${ms(k)} of CPU time with Kotsubu, ${ms(o)} with sharp, and ${ms(f)} with FFmpeg if we leave out its start. At the same quality, our WebP files are ${range([ratio("webp", "s"), ratio("webp", "fbest")])}, and our JPEG files ${range([ratio("jpeg", "s"), ratio("jpeg", "fbest")])}.`],
        `<h3 class="but">Where the others are better</h3><ul>${loses.map(l => `<li>${l}</li>`).join("")}</ul>`, legend([`Kotsubu ${d.version}`, `sharp ${d.sharp.version}`, `FFmpeg ${d.ffmpeg.version}`]),
        panels(lines, [timePanel(360), timePanel(1000), bytesPanel(e, "webp", "WebP", "Our bytes at the same quality"), bytesPanel(e, "jpeg", "JPEG", "Our bytes at the same quality"), bytesPanel(e, "lossless", "Lossless", same.length ? `WebP: ${ms(exact("k-lossless"))}, libwebp ${ms(exact("s-lossless"))} or more` : "Our bytes as WebP")], ["all", "photos", "photos-avif", "screens", "drawings", "recordings"]),
        `<p class="note">These are the usual settings of sharp, and those of FFmpeg that make the smallest file for each picture.${Number.isFinite(fast) ? ` With its fastest setting for WebP (effort 0), sharp takes ${ms(fast)} instead of ${ms(o)}, and our files are ${larger(ratio("webp", "sfast"))} at the same quality.` : ""} With its option mozjpeg, our JPEG files are ${larger(ratio("jpeg", "sbest"))} than those of sharp.${large} </p>`,
        facts.length ? `<div class="facts">${facts.map(([title, note, v, text]) => `<div><h3>${html(title)}<small>${html(note)}</small></h3>${lengths(v, Math.max(...v), text)}</div>`).join("")}</div>` : "",
        more("Quality of whole conversions, and details", `<p>${reference}</p>`, table(["Kind", "Size", "Lanczos: Kotsubu / sharp / FFmpeg", "Averages: Kotsubu / sharp / FFmpeg", "Our bytes, sharp", "Our bytes, FFmpeg"], quality),
            `<p>With FFmpeg's usual settings, our files are ${change(ratio("webp", "f"))} as WebP, ${change(ratio("jpeg", "f"))} as JPEG, ${change(ratio("png", "f"))} as PNG and ${change(ratio("lossless", "f"))} as lossless WebP. FFmpeg got filters that keep the edges of transparent pictures right. Without them, these are too dark. It ignores color profiles.</p>`,
            Number.isFinite(warm) ? `<p>The new process of Kotsubu doesn't call <code>warmUp()</code>, which is for servers and Workers. With it, one picture takes ${ms(warm)}.</p>` : ""));
}

/* ---- Options, and the version before ---- */
const optionRows = [["webp/80", "effort=fast", 'WebP, effort: "fast"'], ["webp/80", "effort=small", 'WebP, effort: "small"'], ["webp/80", "colors=fine", 'WebP, colors: "fine"'], ["webp/80", "lossless=true", "WebP, lossless: true", "photos"], ["webp/80", "lossless=true", "WebP, lossless: true", "screens"], ["jpeg/80", "effort=fast", 'JPEG, effort: "fast"'], ["jpeg/80", "effort=small", 'JPEG, effort: "small"'],
    ["jpeg/80", "colors=fine", 'JPEG, colors: "fine"'], ["jpeg/90", "colors=simple", 'JPEG at quality 90, colors: "simple"'], ["png/100", "effort=fast", 'PNG, effort: "fast"'], ["png/100", "effort=small", 'PNG, effort: "small"']];
/** `least` is what a bar can show at least without a gap. */
const changePanel = (at, i, title, note, short, least) => ({ least, title: () => title, note, short, of: list => { const v = list.map(at).filter(Boolean).map(v => v[i] - 1); return v.length ? [median(v)] : []; } });
function options(d) {
    const lines = optionRows.map(([key, what, name, kind]) => { const row = rows.find(r => r.id === kind); return { name, ...row && { note: `only ${row.name.toLowerCase()}` }, list: d.options.filter(p => !row || row.kinds.includes(p.kind)).map(p => p.changes[`${key}/${what}`]).filter(Boolean) }; }).filter(l => l.list.length);
    // Hardly anything: less than half a percent of the bytes, and a time that we can't tell from chance
    const still = l => Math.abs(median(l.list.map(v => v[1])) - 1) < .005 && Math.abs(median(l.list.map(v => v[0])) - 1) < .025, none = lines.filter(still), by = (kind, key, i) => change(median(kind.list.map(p => p.changes[key]).filter(Boolean).map(v => v[i] - 1))), heads = optionRows.filter((r, i) => i !== 4);
    return section("Which option should I change?", ["Usually none. A lower <code>quality</code> saves the most bytes, and a smaller size the most time. These are the others, at quality 80 if nothing else is said."], panels(lines.filter(l => !still(l)), [changePanel(v => v, 1, "Bytes", "usual change", "Bytes"), changePanel(v => v, 0, "Time", "usual change", "Time")]),
        none.length ? `<p class="note">For the usual picture, these change nothing that counts: ${none.map(l => html(l.name)).join("; ")}. Some kinds of pictures differ, see below.</p>` : "",
        more("For each kind of picture", table(["Kind", ...heads.map(r => r[2])], kinds(d.options).map(k => [k.name, ...heads.map(([key, what]) => `${by(k, `${key}/${what}`, 1)} bytes, ${by(k, `${key}/${what}`, 0)} time`)])), lossless(d)));
}
function lossless(d) {
    const same = d.options.filter(p => p.same), m = id => ms(median(same.map(p => p.same[id][0]))), part = id => change(median(same.map(p => p.same[id][1] / p.same["k-lossless"][1] - 1)));
    return same.length ? table(["Lossless WebP, the same small picture", "Usual time", "Bytes"], [["Kotsubu", m("k-lossless"), "–"], ['Kotsubu, effort: "small"', m("k-lossless-small"), part("k-lossless-small")], ["libwebp in sharp", m("s-lossless"), part("s-lossless")], ["libwebp, its smallest files", m("s-lossless-best"), part("s-lossless-best")]]) : "";
}
function before(d) {
    const list = d.options.filter(p => p.changes["webp/80/before"]), of = key => p => p.changes[key + "/before"]; if (!list.length) return "";
    const [bytes] = changePanel(of("webp/80"), 1).of(list), better = median(list.map(p => p.changes["webp/80/before"][2]).filter(v => v !== null));
    return section("What does 0.4.0 change?", [`Compared with 0.3.0, the usual WebP file has ${percent(Math.abs(bytes))} ${bytes < 0 ? "fewer" : "more"} bytes at the same number for quality, and its score is ${Math.abs(better).toFixed(1)} ${better < 0 ? "lower" : "higher"}.`],
        panels(kinds(list), [changePanel(of("webp/80"), 1, "WebP: bytes", "at quality 80", "WebP, bytes", .4), changePanel(of("webp/80"), 0, "WebP: time", "at quality 80", "WebP, time", .4), changePanel(of("jpeg/80"), 1, "JPEG: bytes", "at quality 80", "JPEG, bytes", .4), changePanel(of("jpeg/80"), 0, "JPEG: time", "at quality 80", "JPEG, time", .4), changePanel(of("png/100"), 1, "PNG: bytes", "without losses", "PNG, bytes", .4)], ["all", "photos", "screens", "drawings", "recordings"]),
        `<p class="note">Here, each picture counts the same. The changelog adds up the bytes and the time of all pictures of a kind, so that large ones count more, and has other numbers.</p>`);
}

/* ---- Other languages ---- */
/** Runtimes with both modules have two lines in runtimes.json. The chart has the faster one, and the table has all. */
function runtimes(r) {
    if (!r) return "";
    const [base] = r.runtimes, all = r.runtimes.map(x => { const v = x.warm.map((t, i) => t !== null && base.warm[i] !== null ? t / base.warm[i] : NaN); return { ...x, of: x.id.replace(/-(usual|plain)$/, ""), v: median(v), low: quantile(v, .1), high: quantile(v, .9) }; });
    const best = Object.values(Object.groupBy(all, l => l.of)).map(list => list.toSorted((x, y) => x.v - y.v)[0]).sort((x, y) => (y.of === all[0].of) - (x.of === all[0].of) || x.v - y.v), most = Math.max(...best.map(l => l.v)), own = l => l.of === all[0].of || l.of === "go";
    const title = l => own(l) && l.of !== "go" ? l.engine : best.filter(o => o.name === l.name).length > 1 ? `${l.name} (${l.engine})` : l.name, near = best.slice(1).filter(l => l.v < 1.1 && l.of !== "go"), far = best.slice(1).filter(l => l.v >= 1.1 && l.of !== "go"), go = best.find(l => l.of === "go"), factor = v => v.toFixed(v < 1.1 ? 2 : 1);
    const same = all.every(l => !l.other.length), without = (r.left ?? []).filter(l => !all.some(x => x.of === l.id.replace(/-(usual|plain)$/, ""))), mb = v => Number.isFinite(v) ? size(v * 1e6) : "–", memory = all.some(l => Number.isFinite(l.memory));
    return section("I use Go, Rust or another runtime", [`Kotsubu's module also runs outside of JavaScript${same ? ", and makes the same bytes everywhere" : ""}. ${near.length ? `It takes about as long as in V8 with ${and(near.map(l => html(title(l))))}. ` : ""}${far.length ? `Others take longer: ${and(far.map(l => `${html(title(l))} ${factor(l.v)} times`))}.` : ""}`,
        `<b>For Go,</b> there is <a href="https://github.com/cp-20/kotsubu/blob/main/go/README.md">a package</a> that needs no cgo.${go ? ` It uses wazero, and takes ${factor(go.v)} times as long as Kotsubu in V8.` : ""} In other languages, a program has to copy the bytes in and out itself.`], `<code class="line">go get github.com/cp-20/kotsubu/go</code>`,
        `<h3 class="but">Time for a picture, V8 = 1, less is better</h3><div class="simple">${best.map(l => `<div class="name"><span>${html(title(l))}</span><small>${html(l.of === all[0].of ? `in ${l.name} ${l.version}` : l.version)}</small></div><div class="bar ${own(l) ? "k" : "o"}" style="--v:${(l.v / most).toFixed(4)}"><i class="${own(l) ? "k" : "o"}"></i><span>${l === best[0] ? "1" : factor(l.v)}×</span></div>`).join("")}</div>`,
        more(memory ? "Both modules, the start and the memory" : "Both modules, and the start", table(["Runtime", "Compiler", "Relaxed SIMD", "Time", "4 of 5 pictures", "Compile", "From its cache", "First picture", ...memory ? ["Memory"] : []], all.map(l => [`${l.name} ${l.version}`, l.engine, l.module === "usual" ? "yes" : "no", `${l.v.toFixed(2)}×`, `${l.low.toFixed(2)} to ${l.high.toFixed(2)}`, ms(l.compile), Number.isFinite(l.cached) ? ms(l.cached) : "–", ms(median(l.first)), ...memory ? [mb(l.memory)] : []])),
            `<p>The module in the npm package has relaxed SIMD. Not every compiler knows that, so there is also a build without it. The Go package has that one. ${same ? "Its results have the same bytes." : ""}</p><p>All of this ran on one CPU. V8, Bun and SpiderMonkey start at once and optimize later, so their time to compile means something else than that of the others.${memory ? " The memory is the most that a process needs while it converts one photo of 12 megapixels several times, measured once. For Wasmtime, Wasmer, WasmEdge and WAMR, that process reads a module that is already compiled, and all others compile it, too." : ""}</p>`,
            ...without.length ? [`<p>Not possible: ${[...new Set(without.map(l => `${html(l.id.replace(/-(usual|plain)$/, "").replace(/^(\w)(\w*)-(.*)$/, (_, a, b, c) => `${a.toUpperCase()}${b} (${c})`))}, because ${html(l.why.replace(/^.*?: /, "").replace(/\.$/, ""))}`))].join("; ")}.</p>`] : []));
}

/** The whole page. `style` is page.css and compare.css. */
export function compare(d, others, style) {
    const machine = d.cpu.map(c => c.replace(/ \d+-Core Processor$/, "")).join(" or "), data = [server(d), runtimes(others), options(d), before(d)];
    return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="description" content="Kotsubu next to sharp and FFmpeg, in other runtimes, and with its options: time, bytes and quality for the same public pictures.">
<title>Other comparisons · Kotsubu</title>
<style>${style}</style>
</head>
<body>
<main>
<header>
  <a class="brand" href="https://github.com/cp-20/kotsubu">Kotsubu</a>
  <nav><a href="./">In a Worker</a><a href="https://github.com/cp-20/kotsubu/tree/main/bench">Method</a><a href="https://www.npmjs.com/package/kotsubu">npm</a></nav>
</header>
<section class="hero">
  <h1>Kotsubu outside of a Worker</h1>
  <p class="lead">${whole(d.whole.length)} of the public pictures on the <a href="./">first page</a>, next to other programs. sharp and FFmpeg are native programs that use AVX and can use several threads. Kotsubu is WebAssembly in one thread.</p>
</section>
${data.filter(Boolean).join("\n")}
<section>
  <h2>How this was measured</h2>
  <p>On ${html(d.date)} with Kotsubu ${html(d.version)} on an ${html(machine)}, with ${html(d.node.replace("v", "Node.js "))}. All programs took turns on the same machine, and made a WebP at quality 80 from each file. The numbers are medians, and the time is the CPU time of all threads. It is measured here, not estimated for Cloudflare as on the first page.</p>
  <p>For the bytes at the same quality, every program got the same small picture and wrote it at several qualities. Whoever needs fewer bytes for the same score (SSIMULACRA2) is better. This leaves out how each one makes a picture smaller. A picture that a program refuses is in no median. A dash means that something wasn't measured: animations can't be compared this way, and the AVIF photos and WebP screenshots have the same pixels as other files here.</p>
  <p>sharp ${html(d.sharp.version)} has libvips ${html(d.sharp.vips)} and libwebp ${html(d.sharp.webp)}. FFmpeg ${html(d.ffmpeg.version)} is <a href="${html(d.ffmpeg.source)}">this build</a>. <a href="https://github.com/cp-20/kotsubu/tree/main/bench">The commands and all numbers</a> are in the repository.</p>
</section>
<footer><span>Kotsubu ${html(d.version)}, ${html(d.date)}</span></footer>
</main>
</body>
</html>
`;
}

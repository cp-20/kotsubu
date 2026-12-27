// The page. report.mjs puts it after swarm.mjs, and the results into the element "data".
import { logs, swarm, ticks } from "./swarm.mjs";

const $ = id => document.getElementById(id), data = JSON.parse($("data").textContent), { limit, engines, groups, pictures } = data;
const el = (tag, text, attributes = {}, children = []) => {
    const e = document.createElement(tag);
    if (text != null) e.textContent = text;
    for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v);
    e.append(...children);
    return e;
};
const mark = (tag, attributes, text) => {
    const e = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, typeof v === "number" ? +v.toFixed(2) : v);
    if (text != null) e.textContent = text;
    return e;
};
// Numbers stay on one line with their units.
const number = (n, digits) => n.toLocaleString("en", { minimumFractionDigits: digits, maximumFractionDigits: digits });
const ms = n => number(n, n < 9.95 ? 1 : 0) + "\u00a0ms";
const size = n => {
    const [unit, name] = [[1e9, "GB"], [1e6, "MB"], [1e3, "KB"]].find(([u]) => n >= .9995 * u) ?? [1, "B"];
    return number(n / unit, unit > 1 && n < 9.95 * unit ? 1 : 0) + "\u00a0" + name;
};
const percent = x => (x > .99 && x < 1 ? 99 : x < .01 && x > 0 ? 1 : Math.round(100 * x)) + "%";
const list = words => words.length < 2 ? words.join("") : words.slice(0, -1).join(", ") + " and " + words.at(-1);
const done = (p, engine) => Array.isArray(p.results[engine]), time = (p, engine) => p.results[engine][0];
const ours = "kotsubu", theirs = "other", names = Object.keys(engines), short = engines[theirs].name.replace(/ [\d.]+$/, "");
// Everybody gets the same pictures: those that all of them convert.
const both = pictures.filter(p => names.every(e => done(p, e)));

/* ---- The dot under the pointer ---- */

let lit = [];
function light(marks) {
    for (const m of lit) m.classList.remove("on");
    lit = marks;
    for (const m of lit) m.classList.add("on");
    if (!marks.length) $("tip").style.display = "none";
}
function show(p, at) {
    const tip = $("tip"), facts = [p.kind.toUpperCase(), p.width && `${p.width} × ${p.height}`, p.frames > 1 && p.frames + " frames", size(p.bytes)];
    tip.replaceChildren(...names.map(e => el("div", null, {}, [el("b", done(p, e) ? ms(time(p, e)) : "–"), ` ${engines[e].name}` + (done(p, e) ? `, ${size(p.results[e][1])}` : "")])),
        el("span", facts.filter(Boolean).join(", ")), el("span", `${p.title}. ${p.author}, ${p.license}`));
    tip.style.display = "block";
    tip.style.left = Math.max(8, Math.min(innerWidth - tip.offsetWidth - 8, at.x + 14)) + "px";
    tip.style.top = (at.y + 18 + tip.offsetHeight < innerHeight ? at.y + 18 : Math.max(8, at.y - tip.offsetHeight - 14)) + "px";
}
/* The nearest dot answers, so nobody has to hit it. The arrow keys go through our dots in order. */
function listen(svg, dots) {
    const choose = (d, at) => { light(dots.filter(o => o.item === d.item).map(o => o.mark)); show(d.item, at); };
    const own = dots.filter(d => !d.other).sort((a, b) => a.x - b.x);
    let at = -1;
    svg.addEventListener("pointermove", event => {
        const box = svg.getBoundingClientRect(), x = event.clientX - box.left, y = event.clientY - box.top, far = d => (d.x - x) ** 2 + (d.y - y) ** 2;
        const near = dots.reduce((a, b) => far(b) < far(a) ? b : a);
        if (far(near) < 900) choose(near, { x: event.clientX, y: event.clientY }); else light([]);
    });
    for (const name of ["pointerleave", "blur"]) svg.addEventListener(name, () => light([]));
    svg.setAttribute("tabindex", "0");
    svg.addEventListener("keydown", event => {
        const step = { ArrowRight: 1, ArrowLeft: -1 }[event.key];
        if (event.key === "Escape") light([]);
        if (!step) return;
        event.preventDefault();
        at = Math.max(0, Math.min(own.length - 1, at + step));
        const box = svg.getBoundingClientRect();
        choose(own[at], { x: box.left + own[at].x, y: box.top + own[at].y });
    });
}

/* ---- Every picture, and all measures ---- */

const range = values => [Math.min(...values) * .9, Math.max(...values) * 1.1];
const measures = [
    ["Median", "ms", ms, -1], [`≤\u00a0${ms(limit)}`, "fast", percent, 1], ["Result", "bytes", size, -1],
    ["Difference", "difference", x => x.toFixed(3), -1], ["Memory", "memory", size, -1],
];

function spread() {
    const [low, high] = range(both.flatMap(p => names.map(e => time(p, e)))), axis = mark("svg", { height: 18, "aria-hidden": "true" });
    $("spread").replaceChildren(el("div", null, { class: "row head" }, [el("span"), axis, ...measures.map(([name]) => el("span", name))]));
    const width = axis.getBoundingClientRect().width || 400, x = logs(low, high, 8, width - 8), marks = ticks(low, high, x, 44), r = 3.6;
    axis.setAttribute("viewBox", `0 0 ${width} 18`);
    for (const v of marks) axis.append(mark("text", { x: x(v), y: 13, "text-anchor": "middle" }, v + (v === limit ? "\u00a0ms" : "")));
    for (const group of groups) {
        const own = both.filter(p => p.group === group.id), values = measures.map(([name, key, text, better]) => {
            const [a, b] = names.map(e => group[key][e]), shown = [a, b].map(text), first = shown[0] === shown[1] ? 0 : better * (a - b);
            return el("div", null, { class: "value" }, [el("small", name), el(first > 0 ? "b" : "span", shown[0]), " ", el(first < 0 ? "b" : "span", shown[1], { class: "theirs" })]);
        });
        const svg = mark("svg", { role: "img", "aria-label": `${group.name}: the time of ${own.length} pictures. Use the arrow keys to go through them.` });
        const above = swarm(own, p => x(time(p, ours)), r), below = swarm(own, p => x(time(p, theirs)), r);
        const reach = dots => Math.max(6, ...dots.map(d => d.h)) + r + 3, center = 4 + reach(above), height = center + reach(below) + 4;
        svg.setAttribute("height", height);
        svg.setAttribute("viewBox", `0 0 ${width} ${height}`);
        for (const v of marks) if (v !== limit) svg.append(mark("line", { class: "grid", x1: x(v), x2: x(v), y1: 0, y2: height }));
        svg.append(mark("line", { class: "limit", x1: x(limit), x2: x(limit), y1: 0, y2: height }));
        const dots = [...below.map(d => ({ ...d, y: center + d.h + r + 1.5, other: true })), ...above.map(d => ({ ...d, y: center - d.h - r - 1.5 }))];
        for (const d of dots) svg.append(d.mark = mark("circle", { class: d.other ? "dot other" : "dot", cx: d.x, cy: d.y, r: d.other ? r - .6 : r }));
        for (const [i, e] of names.entries()) svg.append(mark("line", { class: i ? "middle other" : "middle", x1: x(group.ms[e]), x2: x(group.ms[e]), y1: center, y2: center + (i ? 14 : -14) }));
        $("spread").append(el("div", null, { class: "row" }, [el("div", null, { class: "name" }, [el("b", group.name), `${group.note} (${own.length})`]), svg, ...values]));
        listen(svg, dots);
    }
}

/* ---- Bytes at the same quality ---- */

const signed = (x, digits = 0) => { const n = +(100 * x).toFixed(digits); return (n < 0 ? "−" : n > 0 ? "+" : "") + number(Math.abs(n), digits); };

function quality() {
    const q = data.quality;
    if (!q) return $("quality-part").remove();
    const formats = [["webp", "WebP"], ["jpeg", "JPEG"], ["png", "PNG"], ["lossless", "WebP without loss"]], metrics = ["SSIMULACRA2", "butteraugli"];
    const known = q.groups.flatMap(g => formats.flatMap(([f]) => g[f])).filter(Boolean).flat();
    // All columns have the same scale, and only the first one gets the labels.
    const low = Math.min(-.6, ...known), high = Math.max(.1, ...known), place = v => (100 * (v - low) / (high - low)).toFixed(1) + "%";
    const scale = i => i ? [] : [el("span", null, { class: "scale", "aria-hidden": "true" }, [[-.5, "−50%"], [0, "same size"]].map(([v, text]) => el("span", text, { style: "left:" + place(v) })))];
    const gain = (v, i, several) => v ? el("div", null, { class: i ? "gain second" : "gain" }, [el("b", signed(v[1]) + "%"),
        el("i", null, { role: "img", "aria-label": `${several ? metrics[i] + ", " : ""}half of the pictures from ${signed(v[0])}% to ${signed(v[2])}%`, style: `--from:${place(v[0])};--at:${place(v[1])};--to:${place(v[2])};--same:${place(0)}` })]) : el("div", "–");
    $("quality-title").textContent = q.fewer ? "The same quality takes fewer bytes" : "How many bytes the same quality takes";
    $("quality").append(el("div", null, { class: "gains head" }, [el("span"), ...formats.map(([, name], i) => el("span", name, { class: "cell" }, scale(i)))]),
        ...q.groups.map((g, row) => el("div", null, { class: "gains" }, [el("div", null, { class: "name" }, [el("b", g.name), `${g.note.replace(/,.*/, "")} (${g.count})`]),
            ...formats.map(([f, name], i) => el("div", null, { class: "cell" }, [el("small", name), ...scale(row + i), ...g[f].map((v, k) => gain(v, k, g[f].length > 1))]))])));
    $("quality-note").textContent = `The dot is the median of our bytes compared with those of ${short}, the bar has the middle half of the pictures, and at the line both files have the same size. Both packages got the same pixels.`;
    const ends = f => `${q.qualities[f][0]} to ${q.qualities[f].at(-1)}`, files = n => n === 1 ? "one" : n;
    $("quality-method").textContent = `The pictures were reduced to at most ${q.side}\u00a0×\u00a0${q.side} pixels by sharp. For WebP and JPEG, they were put on white, both packages wrote them at ${q.qualities.webp.length} qualities (WebP from ${ends("webp")}, JPEG from ${ends("jpeg")}), and the numbers are the mean over all scores that both reach. SSIMULACRA2 and butteraugli (3-norm) come from libjxl ${q.libjxl}. They aren't eyes, and they don't always agree. ` +
        `Files without loss are compared as they are. Ours have exactly the pixels that they were made from${q.inexact ? `, and ${files(q.inexact)} of ${q.without} from ${short} differ from them by up to one level of 255 in front of any background` : ""}.${q.wrong ? ` Its files that differ more don't count (${q.wrong}).` : ""} Kotsubu ${q.engines[ours]} and ${short} ${q.engines[theirs]}, ${q.date.replaceAll("-", "\u2011")}. The table has the median, and the middle half of the pictures below it.`;
    const heads = formats.flatMap(([f, name]) => q.groups[0][f].map((_, i, all) => all.length > 1 ? [name, metrics[i]] : [name]));
    $("quality-numbers").append(el("table", null, {}, [
        el("tr", null, {}, [el("th", "Pictures"), ...heads.map(([name, metric]) => el("th", name, {}, metric ? [el("br"), metric] : []))]),
        ...q.groups.map(g => el("tr", null, {}, [el("th", `${g.name} (${g.count})`), ...formats.flatMap(([f]) => g[f]).map(v => v ? el("td", signed(v[1], 1) + "%", {}, [el("span", `${signed(v[0], 1)} to ${signed(v[2], 1)}`)]) : el("td", "–"))]))]));
}

/* ---- Time against pixels and bytes ---- */

const kinds = [["JPEG", "photos", "large"], ["PNG", "screens"], ["GIF", "recordings"], ["WebP, photos", "photos-webp"], ["WebP, lossless", "screens-webp"], ["AVIF", "photos-avif"]];
const amounts = [["Megapixels", p => p.width * p.height * p.frames / 1e6], ["Megabytes", p => p.bytes / 1e6]];

function shape() {
    const used = pictures.filter(p => p.width && done(p, ours)), ys = range(used.map(p => time(p, ours)));
    const panels = kinds.map(([name, ...ids]) => ({ name, own: used.filter(p => ids.includes(p.group)) })).filter(({ own }) => own.length).map(({ name, own }) =>
        ({ own, column: el("div", null, { class: "panel" }, [el("h3", name)]), charts: amounts.map(([what]) => mark("svg", { height: 172, role: "img", "aria-label": `${name}: time by ${what.toLowerCase()}. Use the arrow keys to go through the pictures.` })) }));
    $("shape").replaceChildren(...panels.map(({ column, charts }) => { column.append(...charts); return column; }));
    for (const { own, charts } of panels) for (const [i, [what, amount]] of amounts.entries()) {
        const svg = charts[i], width = svg.getBoundingClientRect().width || 150, xs = range(used.map(amount)), x = logs(...xs, 28, width - 5), y = logs(...ys, 136, 8);
        svg.setAttribute("viewBox", `0 0 ${width} 172`);
        for (const v of ticks(...ys, y, 18)) svg.append(mark("line", { class: "grid", x1: 28, x2: width, y1: y(v), y2: y(v) }), mark("text", { x: 23, y: y(v) + 4, "text-anchor": "end" }, v));
        for (const v of ticks(...xs, x, 30)) svg.append(mark("text", { x: x(v), y: 151, "text-anchor": "middle" }, v));
        svg.append(mark("text", { x: (28 + width) / 2, y: 167, "text-anchor": "middle" }, what));
        svg.append(mark("line", { class: "limit", x1: 28, x2: width, y1: y(limit), y2: y(limit) }));
        const dots = own.map(p => ({ item: p, x: x(amount(p)), y: y(time(p, ours)) }));
        for (const d of dots) svg.append(d.mark = mark("circle", { class: "dot", cx: d.x, cy: d.y, r: 3.6 }));
        listen(svg, dots);
    }
}

function estimate() {
    const models = Object.entries(data.models);
    if (!models.length) return $("estimate-part").remove();
    const kind = el("select", null, {}, models.map(([k, m]) => el("option", m.name, { value: k }))), fields = {}, label = (text, input) => el("label", text, {}, [input]);
    $("estimate").append(label("Format", kind), ...[["width", "Width", 4000], ["height", "Height", 3000], ["bytes", "File size in KB", 2500]].map(([k, text, value]) => label(text, fields[k] = el("input", null, { type: "number", min: 1, value }))));
    const update = () => {
        const m = data.models[kind.value], [w, h, b] = ["width", "height", "bytes"].map(k => Math.max(0, +fields[k].value || 0));
        const t = m.fixed + m.pixels * w * h / 1e6 + m.bytes * b / 1e3, low = t * (1 - m.off), high = t * (1 + m.off);
        $("answer").replaceChildren(el("b", "≈ " + ms(t)), el("span", `Four of five pictures are between ${ms(low)} and ${ms(high)}. That's ${high <= limit ? "within" : low > limit ? "more than" : "close to"} ${ms(limit)}.`));
    };
    $("estimate").addEventListener("input", update);
    update();
    const part = n => n ? ms(n) : "–";
    $("models").append(el("table", null, {}, [el("tr", null, {}, ["Format", "Every picture", "Each megapixel", "Each megabyte", "Four of five within"].map(t => el("th", t))),
        ...models.map(([, m]) => el("tr", null, {}, [el("th", m.name), ...[part(m.fixed), part(m.pixels), part(m.bytes), "± " + percent(m.off)].map(t => el("td", t))]))]));
}

/* ---- Stages and settings ---- */

function stages() {
    if (!data.stages) return $("stages-part").remove();
    const parts = { read: "Read the source", reduce: "Make it smaller", write: "Write the result", rest: "The request, and the rest" };
    $("stages-legend").append(...Object.entries(parts).map(([k, name]) => el("span", null, {}, [el("i", null, { style: `background:var(--${k})` }), name])));
    for (const s of data.stages) $("stages").append(el("span", s.name),
        el("div", null, { class: "bar", role: "img", "aria-label": Object.entries(parts).map(([k, name]) => `${name} ${percent(s[k])}`).join(", ") },
            Object.keys(parts).map(k => el("i", null, { style: `background:var(--${k});flex:${s[k]}`, title: `${parts[k]}: ${ms(s[k] * s.ms)}` }))),
        el("span", ms(s.ms)));
}

function settings() {
    if (!data.settings) return $("settings-part").remove();
    const { widths, count, rows } = data.settings, most = Math.max(...rows.flatMap(r => r.values));
    const heat = v => ({ class: "heat", style: v == null ? "" : `background:color-mix(in oklab, var(--main) ${(4 + 40 * Math.sqrt(v / most)).toFixed(0)}%, var(--paper))` });
    $("settings").append(el("table", null, {}, [el("tr", null, {}, [el("th", "Result"), ...widths.map(w => el("th", w + "\u00a0px", { class: "heat" }))]),
        ...rows.map(r => el("tr", null, {}, [el("th", r.name), ...r.values.map(v => el("td", v == null ? "–" : ms(v), heat(v)))]))]));
    $("settings-note").textContent = `Median time of ${count} pictures from all groups. The longer side of the result has at most this many pixels, and small pictures keep their size.`;
}

/* ---- Everything in one table ---- */

function all() {
    const link = p => el("td", null, { class: "text" }, [el("a", p.title.length > 46 ? p.title.slice(0, 44) + "…" : p.title, { href: p.page, rel: "noopener" })]);
    $("all").append(el("table", null, {}, [el("tr", null, {}, ["Picture", "Kind", "Pixels", "File", ...names.map(e => engines[e].name), "Result", "Credit"].map((t, i) => el("th", t, i ? {} : { class: "text" }))),
        ...pictures.map(p => el("tr", null, {}, [link(p), el("td", p.kind.toUpperCase()), el("td", p.width ? `${p.width} × ${p.height}` + (p.frames > 1 ? ` × ${p.frames}` : "") : "–"), el("td", size(p.bytes)),
            ...names.map(e => el("td", done(p, e) ? ms(time(p, e)) : "refused")), el("td", done(p, ours) ? size(p.results[ours][1]) : "–"), el("td", `${p.author}, ${p.license}`, { class: "text" })]))]));
}

export function csv() {
    const cell = v => /[",\n]/.test(v ?? "") ? `"${v.replaceAll('"', '""')}"` : v ?? "";
    const rows = pictures.map(p => [p.id, p.kind, p.width, p.height, p.frames, p.bytes, ...names.flatMap(e => done(p, e) ? p.results[e].slice(0, 3) : ["", "", ""]), p.title, p.author, p.license, p.page]);
    return [["id", "kind", "width", "height", "frames", "bytes", ...names.flatMap(e => ["ms", "bytes", "similarity"].map(what => `${engines[e].name} ${what}`)), "title", "author", "license", "page"], ...rows].map(row => row.map(cell).join(",")).join("\r\n") + "\r\n";
}

function words() {
    const { cpu, node, workerd } = data.machine, sorted = both.map(p => time(p, theirs) / time(p, ours)).sort((a, b) => a - b), often = sorted[sorted.length >> 1];
    const refused = e => pictures.filter(p => !done(p, e)).length, few = n => n === 1 ? "one picture" : n + " pictures";
    $("lead").textContent = `Kotsubu made a WebP of at most 360\u00a0×\u00a0360 pixels from ${pictures.length} public pictures. How long that takes depends on the picture, so this page shows all of them.`;
    for (const g of groups.filter(g => ["photos", "large", "screens", "drawings"].includes(g.id)))
        $("facts").append(el("li", null, {}, [el("span", g.name), el("b", ms(g.ms[ours])), `${ms(g.ms[theirs])} with ${short}`]));
    $("spread-title").textContent = `${engines[theirs].name.replace(/ [\d.]+$/, "")} takes ${number(often, often < 10 ? 1 : 0)} times as long`;
    $("legend").append(...names.map((e, i) => el("span", null, {}, [el("i", null, { class: i ? "ring" : "disc" }), engines[e].name])));
    $("spread-note").textContent = `Each dot is the ${data.cloud ? "CPU time on Cloudflare Workers, by our estimate," : "CPU time in local workerd"} for one picture, on a logarithmic axis. The dashed line is the limit of the free plan, ${ms(limit)} for each request. ` +
        `The upper numbers are ours. Result: the mean size. Difference: 1 minus the SSIM of the brightness, compared with a careful reduction by libvips. Memory: the most linear memory of WebAssembly for any of the pictures.` +
        (refused(ours) + refused(theirs) ? ` Only pictures count that both convert. Kotsubu refuses ${few(refused(ours))}, mostly long animations, and ${short} ${few(refused(theirs))}.` : "");
    $("size").textContent = `A Worker with Kotsubu has ${size(engines[ours].bundle)}, or ${size(data.lite)} without AVIF and HEIC, instead of ${size(engines[theirs].bundle)}. It calls warmUp() while it starts${data.cloud ? `, which takes ${ms(data.cloud.start)} in all on Cloudflare and doesn't count as a request` : ""}. Then the first conversion takes ${ms(engines[ours].first)} more than the next ones, instead of ${ms(engines[theirs].first)}.`;
    $("method").textContent = (data.cloud ? `workerd converted every picture five times on one CPU of a server (${cpu}). In a trial, Cloudflare took ${data.cloud.factor} times as long for ${data.cloud.count} public pictures, mostly between ${data.cloud.low} and ${data.cloud.high}. All times on this page are multiplied by that, also those of ${short}, which we didn't send there. `
        : `workerd ${workerd.replace(/^1\.|\.\d+$/g, "")} converted every picture five times on one CPU (${cpu}). `) +
        `The time is the median, with everything that a request needs. One that converts nothing takes ${ms(data.empty)}. sharp decoded every result and compared it with the source. Node.js\u00a0${node}, ${data.date.replaceAll("-", "\u2011")}.`;
    $("release").textContent = engines[ours].name;
}

$("csv").addEventListener("click", () => {
    const link = el("a", null, { href: URL.createObjectURL(new Blob([csv()], { type: "text/csv" })), download: "kotsubu-benchmark.csv" });
    link.click();
    URL.revokeObjectURL(link.href);
});
let width = 0;
const draw = () => { if (Math.abs(innerWidth - width) > 1) { width = innerWidth; spread(); shape(); } };
words(); quality(); estimate(); stages(); settings(); all(); draw();
addEventListener("resize", draw);

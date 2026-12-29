// The script of the page. stats.mjs comes before it in the same file.
import { facts, line, median, ms, percent, rows, share, size, timed, times } from "./stats.mjs";

const data = JSON.parse(document.getElementById("data").textContent), $ = id => document.getElementById(id), LIMIT = 10;
const all = timed(data), every = { id: "all", kinds: data.pictures.map(p => p.kind) }, other = data.other.name;
const make = (tag, className, ...inside) => { const e = document.createElement(tag); if (className) e.className = className; e.append(...inside); return e; };
const whole = n => Math.round(n).toLocaleString("en");

/* ---- One text for the mouse, the keyboard and a finger ---- */
const tip = $("tip");
const hide = () => tip.classList.remove("on");
function show(text, x, y) {
    tip.textContent = text, tip.classList.add("on");
    const { width, height } = tip.getBoundingClientRect();
    tip.style.left = `${Math.max(12, Math.min(innerWidth - width - 12, x - width / 2))}px`, tip.style.top = `${y - height - 14 < 8 ? y + 20 : y - height - 14}px`;
}
function explain(e, text) {
    e.tabIndex = 0, e.setAttribute("aria-label", text.replaceAll("\n", ", "));
    e.addEventListener("pointermove", event => show(text, event.clientX, event.clientY));
    e.addEventListener("focus", () => { const r = e.getBoundingClientRect(); show(text, r.left + r.width / 2, r.top); });
    e.addEventListener("pointerleave", hide), e.addEventListener("blur", hide);
}
addEventListener("scroll", hide, { passive: true });

/* ---- One dot for each picture ---- */
const fit = who => all.filter(p => p[who] <= LIMIT).length;
$("title").textContent = `${percent(fit("k") / all.length)} of the pictures take less than 10 ms`;
$("lead").textContent = `A Worker on Cloudflare's free plan has 10 ms of CPU time for a request. We made a small WebP, at most 360 × 360 pixels, from ${whole(all.length)} public pictures: photos, screenshots, charts, drawings and animations.`;
const fields = [["k", `Kotsubu ${data.version}`, "--ours"], ["o", `${other} ${data.other.version}`, "--theirs"]].map(([who, name, color]) => {
    const canvas = document.createElement("canvas"), text = `${whole(fit(who))} of ${whole(all.length)} pictures within 10 ms`;
    canvas.setAttribute("role", "img"), canvas.setAttribute("aria-label", `${name}: ${text}`);
    $("fields").append(make("div", "field", make("b", "", name), make("strong", "", percent(fit(who) / all.length)), make("span", "", text), canvas));
    return { canvas, color, count: fit(who) };
});
function drawFields() {
    const style = getComputedStyle(document.documentElement), scale = devicePixelRatio || 1;
    for (const { canvas, color, count } of fields) {
        const width = canvas.clientWidth, step = Math.max(6, Math.min(11, Math.sqrt(width * width * .42 / all.length))), across = Math.floor((width + 2) / step), down = Math.ceil(all.length / across);
        canvas.style.height = `${down * step}px`, canvas.width = width * scale, canvas.height = down * step * scale;
        const c = canvas.getContext("2d"), r = step / 2 - Math.max(.8, step * .11);
        c?.scale(scale, scale);
        for (let i = 0; c && i < all.length; i++) {
            c.fillStyle = style.getPropertyValue(i < count ? color : "--none"), c.beginPath();
            c.arc((i % across + .5) * step, (Math.floor(i / across) + .5) * step, r, 0, 7), c.fill();
        }
    }
}
new ResizeObserver(drawFields).observe($("fields"));
matchMedia("(prefers-color-scheme: dark)").addEventListener("change", drawFields);

/* ---- The kinds of pictures ---- */
const lines = [
    { ...line({ ...every, name: "All pictures", note: "to at most 360 × 360 pixels" }, all), first: true },
    { ...line({ ...every, name: "All pictures", note: "to at most 1000 × 1000 pixels" }, timed(data, "s1000")), first: true },
    ...rows.map(r => line(r, all)).filter(Boolean),
];
const names = [`Kotsubu ${data.version}`, `${other} ${data.other.version}`];
for (const e of document.querySelectorAll(".legend")) e.append(...["k", "o"].map((c, i) => make("span", c, document.createElement("i"), names[i])));
const nameOf = l => {
    const example = data.examples?.[l.id], name = make("div", example ? "name with" : "name", make("span", "", l.name), make("small", "", l.note));
    if (example) { const img = make("img"); img.src = example.image, img.alt = "", img.width = img.height = 40, name.prepend(img); }
    return name;
};
const { faster, smaller, looks: score, less } = facts(all);
const panels = [
    { title: `${times(faster)} times as fast`, note: "Usual CPU time", short: "Time", of: l => l.time, text: ms, tip: l => `\n4 of 5 pictures: ${ms(l.range.k[0])} to ${ms(l.range.k[1])}\n${other}: ${ms(l.range.o[0])} to ${ms(l.range.o[1])}` },
    { title: "Many more within 10 ms", note: "Share of the pictures", short: "Within 10 ms", of: l => l.fits, text: percent, most: 1, tip: l => `\n${l.number.k} of ${l.count} pictures, ${other} ${l.number.o}` },
    { title: smaller >= .01 ? `Files ${percent(smaller)} smaller` : "Files of about the same size", note: "Usual size at quality 80", short: "File size", of: l => l.size, text: size, tip: () => "" },
    { title: score.k > score.o + 1 ? "Closer to the source" : "Quality", note: "SSIMULACRA2, up to 100", short: "Quality", of: l => l.looks, text: v => String(Math.round(v)), most: 100, tip: () => "" },
    { title: less > 0 ? `${percent(less)} less memory` : "Memory", note: "Most that a picture needs", short: "Memory", of: l => l.memory, text: size, tip: () => "" },
];
const grid = $("panels");
// The style decides where they go: next to each other, or below the name on a phone
const place = (e, line, at = 0) => { for (const [name, v] of Object.entries({ line, at, half: (at + 1) >> 1, side: (at + 1) & 1, third: at > 1 ? 1 : 0, rest: (at + 1) % 3 })) e.style.setProperty(`--${name}`, v); return e; };
lines.forEach((l, i) => { const name = place(nameOf(l), i); if (i === 2) name.classList.add("begin"); grid.append(name); });
panels.forEach((panel, at) => {
    const box = make("div", "panel", place(make("h3", "", panel.title, make("small", "", panel.note)), 0, at));
    // Animations and AVIF would make all other bars tiny. A bar that ends earlier shows it.
    const values = lines.map(panel.of).filter(Boolean).flatMap(v => [v.k, v.o]).filter(Number.isFinite).sort((a, b) => a - b), top = values.at(-1);
    const most = panel.most ?? (top > 3 * values[Math.floor(values.length * .8)] ? values.filter(v => v <= 3 * values[Math.floor(values.length * .8)]).at(-1) * 1.12 : top);
    lines.forEach((l, i) => {
        const v = panel.of(l), bars = v ? ["k", "o"].filter(who => Number.isFinite(v[who])).map(who => {
            const bar = make("div", `bar ${who}${v[who] > most ? " cut" : ""}`, make("i", who), make("span", "", panel.text(v[who])));
            bar.style.setProperty("--v", Math.max(0, Math.min(1, v[who] / most)).toFixed(4));
            return bar;
        }) : [make("span", "empty", "not measured")];
        const pair = place(make("div", `pair${i === 2 ? " begin" : ""}`, make("small", "what", panel.short), ...bars), i, at);
        if (v) explain(pair, `${l.name}: ${panel.text(v.k)}, ${other} ${panel.text(v.o)}${panel.tip(l)}`);
        box.append(pair);
    });
    grid.append(box);
});
$("kinds-text").textContent = `The same pictures in both packages. Each number is the median of its kind, for a WebP at quality 80. The kinds are for at most 360 × 360 pixels.`;
const still = all.filter(p => p.errors?.o === "STILL" && !p.theirs).length, refused = { k: all.filter(p => !p.ours).length, o: all.filter(p => !p.theirs).length };
$("kinds-note").textContent = `Times are CPU times on Cloudflare Workers by our estimate, see below. A bar with a gap is longer than there is room. Kotsubu refuses ${refused.k} of the pictures, mostly long animations, and ${other} ${refused.o}${still ? `, ${still} of them by making a still picture of an animation` : ""}. They count as too slow, but in no median.`;

/* ---- Three results to look at ---- */
for (const p of data.pairs ?? []) {
    const picture = (name, src, note) => { const img = make("img"); img.src = src, img.alt = `Part of the picture: ${name}`, img.width = 160, img.height = 120; return make("figure", "", img, make("figcaption", "", make("b", "", name), make("small", "", note))); };
    const title = make("a", "", p.title); title.href = p.page, title.rel = "noopener";
    $("pairs").append(make("div", "about", make("b", "", rows.find(r => r.kinds.includes(p.kind))?.name ?? p.kind), make("small", "", title, ` by ${p.author}, ${p.license}`)), picture("Source", p.source, "reduced with care"),
        ...["k", "o"].map((who, i) => picture(i ? other : "Kotsubu", p[who], `Quality ${Math.round(p.scores[i])}, ${size(p.bytes[i])}`)));
}
if (!data.pairs?.length) $("pairs-part").remove();

/* ---- Other limits ---- */
const limits = [[5, ""], [10, "free plan"], [20, ""], [50, ""], [100, ""]];
$("budget-title").textContent = `With 20 ms, ${percent(share(all, "k", 20))} of the pictures fit`;
for (const [limit, note] of limits) {
    const column = make("div", "limit", make("div", "plot", ...["k", "o"].map(who => {
        const v = share(all, who, limit), bar = document.createElement("i"); bar.className = who, bar.style.setProperty("--v", v.toFixed(4));
        return make("div", who, percent(v), bar);
    })), `${limit} ms`, make("small", "", note || " "));
    explain(column, `Within ${limit} ms: ${percent(share(all, "k", limit))} of the pictures\n${other}: ${percent(share(all, "o", limit))}`);
    $("budget").append(column);
}

const quick = all.filter(p => Math.min(p.k, (p.s360?.fast?.[0] ?? Infinity) * data.cloud.factor) <= LIMIT).length;
$("budget-note").textContent = quick > fit("k") + all.length / 50 ? `With effort: "fast", ${percent(quick / all.length)} of the pictures fit into 10 ms instead of ${percent(fit("k") / all.length)}. Their files are larger.` : "";

/* ---- Formats and sizes of the source ---- */
const steps = [[0, .3, "up to 0.3"], [.3, 1, "0.3 to 1"], [1, 3, "1 to 3"], [3, 10, "3 to 10"], [10, Infinity, "more than 10"]];
const formats = [["jpeg", "JPEG", ""], ["png", "PNG", ""], ["webp", "WebP", "photos", p => p.kind !== "screens-webp"], ["webp", "WebP", "without loss", p => p.kind === "screens-webp"], ["gif", "GIF", "animated"], ["avif", "AVIF", ""]];
const heat = $("heat"); 
const wide = matchMedia("(min-width: 1040px)"), columns = () => { heat.style.gridTemplateColumns = `${wide.matches ? "150px " : ""}repeat(${steps.length}, minmax(0, 1fr))`; };
columns(), wide.addEventListener("change", columns);
heat.append(make("div", "top corner", "Megapixels of the source"), ...steps.map(([, , name]) => make("div", "top", name)));
for (const [format, name, note, only = () => true] of formats) {
    const own = all.filter(p => p.format === format && only(p));
    if (!own.length) continue;
    heat.append(make("div", "side", name, make("small", "", note)));
    for (const [low, high, text] of steps) {
        const some = own.filter(p => { const m = p.w * p.h * (p.frames ?? 1) / 1e6; return m > low && m <= high; });
        if (some.length < 4) { heat.append(make("div", "field-of nothing")); continue; }
        const v = share(some, "k", LIMIT), time = median(some.map(p => Math.min(p.k, 1e6))), level = v >= .95 ? 4 : v >= .7 ? 3 : v >= .4 ? 2 : v >= .1 ? 1 : 0;
        const field = make("div", "field-of", make("b", "", percent(v)), make("small", "", time >= 1e6 ? "refused" : ms(time)));
        field.style.background = `var(--heat-${level})`, field.style.color = level >= 3 ? "#fff" : "var(--ink)";
        explain(field, `${name}${note ? ` (${note})` : ""}, ${text} megapixels\n${some.filter(p => p.k <= LIMIT).length} of ${some.length} pictures within 10 ms\nUsual time ${ms(time)}`);
        heat.append(field);
    }
}

/* ---- Tables ---- */
function table(where, head, body) {
    const t = make("table", "", make("thead", "", make("tr", "", ...head.map(h => make("th", "", h)))), make("tbody", "", ...body.map(r => make("tr", "", ...r.map(c => make("td", "", c))))));
    $(where).append(t);
}
const f = data.cloud.factor;
if (data.table?.length) table("settings", ["Result", "Kind", `Kotsubu ${data.version}`, `${other} ${data.other.version}`, "Bytes", "Bytes of the other"], data.table.map(r => [`${r.format === "webp" ? "WebP" : r.format.toUpperCase()}, ${r.width} px`, rows.find(x => x.kinds.includes(r.kind))?.name ?? r.kind, ms(r.k * f), ms(r.o * f), whole(r.kBytes), whole(r.oBytes)]));
else $("settings-part").remove();
const say = (...parts) => $("method").append(make("p", "", ...parts));
say(`Measured on ${data.date} on one core of an ${data.cpu.join(" or ")}, the processor of many of Cloudflare's servers. Both packages took turns on the same machine, with an instance that was warm. We multiply these times by ${f}, because the same conversions took ${data.cloud.low} to ${data.cloud.high} times as long on Cloudflare on ${data.cloud.date}. So all times here are estimates.`);
say(`A Worker with Kotsubu has ${size(data.worker.k)}, or ${size(data.worker.kLite)} without AVIF and HEIC. With ${other}, it has ${size(data.worker.o)}. `,
    data.start ? `Before the first request, it takes ${ms(data.start.k * f)} until the Worker is ready, and ${ms(data.start.o * f)} with ${other}. Cloudflare counts this time apart from the 10 ms. ` : "", `The first conversion then takes ${ms(data.first.k * f)}, with ${other} ${ms(data.first.o * f)}.`);
say(`The quality is that of SSIMULACRA2, compared with a careful reduction of the source. Much of the difference comes from the way to make a picture smaller, not from WebP. Animations have no score.`, data.writers ? ` If both packages get the same small picture, our WebP files are typically ${percent(Math.abs(data.writers.webp[1]))} ${data.writers.webp[1] < 0 ? "smaller" : "larger"} at the same score.` : "");
const link = p => { const a = make("a", "", p.title); a.href = p.page, a.rel = "noopener"; return a; };
document.querySelector("#all").closest("details").addEventListener("toggle", function () {
    if (this.open && !$("all").firstChild) table("all", ["Picture", "Author", "License", "Format", "Pixels", "Kotsubu", other], all.map(p => [link(p), p.author, p.license, p.format, `${p.w} × ${p.h}${p.frames > 1 ? ` × ${p.frames}` : ""}`, p.ours ? ms(p.k) : p.errors?.k ?? "–", p.theirs ? ms(p.o) : p.errors?.o ?? "–"]));
});
$("release").textContent = `Kotsubu ${data.version}, ${data.date}`;
$("csv").addEventListener("click", () => {
    const cell = v => /[",\n]/.test(v = String(v ?? "")) ? `"${v.replaceAll('"', '""')}"` : v;
    const text = [["id", "kind", "format", "width", "height", "frames", "bytes", "kotsubu_ms", "kotsubu_bytes", "other_ms", "other_bytes", "page"], ...all.map(p => [p.id, p.kind, p.format, p.w, p.h, p.frames, p.bytes, p.ours && p.k.toFixed(2), p.ours?.[1], p.theirs && p.o.toFixed(2), p.theirs?.[1], p.page])].map(r => r.map(cell).join(",")).join("\n");
    const a = document.createElement("a"); a.href = URL.createObjectURL(new Blob([text], { type: "text/csv" })), a.download = "kotsubu-benchmark.csv", a.click();
});

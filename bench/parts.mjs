// The parts of both pages. They have the same order: what the usual picture takes, then each file format, and what isn't good yet at the end.
import { median } from "./stats.mjs";

export const html = text => String(text).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll('"', "&quot;"), whole = n => Math.round(n).toLocaleString("en"), known = list => list.filter(Number.isFinite);
export const and = (list, word = "and") => list.length < 2 ? list.join("") : `${list.slice(0, -1).join(", ")} ${word} ${list.at(-1)}`;
/** In a sentence: "photos", but "AVIF photos" */
export const named = name => /^[A-Z][a-z]+( |$)/.test(name) ? name[0].toLowerCase() + name.slice(1) : name;
export const change = v => { if (!Number.isFinite(v)) return "–"; const p = Math.abs(100 * v), text = p < .95 ? p.toFixed(1) : p.toFixed(0); return Number(text) ? `${v > 0 ? "+" : "−"}${text}%` : "0%"; };
/** The median of what `of` finds in a list, or NaN. What wasn't measured is null, and null + 1 would be a number. So `of` only gets a value and calculates with `then`. */
export const typical = (list, of, then = v => v) => { const v = known(list.map(of).map(v => v == null ? NaN : then(v))); return v.length ? median(v) : NaN; };

/** The longest bar. If one is much longer than the others, it gets a gap instead of making the others tiny. */
export function longest(values) {
    const v = known(values).sort((a, b) => a - b), last = v.findIndex((x, n) => n >= (v.length - 1) / 2 && x > 0 && v[n + 1] > 2.5 * x);
    return last < 0 ? v.at(-1) || 1 : v[last] * 1.25;
}
const cells = (list, tag = "td") => `<tr>${list.map(c => `<${tag}>${c?.html ?? html(c)}</${tag}>`).join("")}</tr>`;
/** A column is a name, or [a name for several, their names]. Then the head has two lines, and three programs fit next to each other on a phone. */
export const table = (head, body) => `<div class="scroll"><table><thead>${head.some(Array.isArray) ? `<tr>${head.map(h => Array.isArray(h) ? `<th class="group" colspan="${h[1].length}">${html(h[0])}</th>` : `<th rowspan="2">${html(h)}</th>`).join("")}</tr>${cells(head.filter(Array.isArray).flatMap(h => h[1]), "th")}` : cells(head, "th")}</thead><tbody>${body.map(r => cells(r)).join("")}</tbody></table></div>`;
export const more = (title, ...inside) => `<details><summary>${html(title)}</summary><div>${inside.join("")}</div></details>`;
const paragraphs = list => list.filter(Boolean).map((a, i) => `<p${i ? ' class="note"' : ""}>${a}</p>`).join("");
/** A title with a few words on the left, and what it is about on the right */
export const section = (title, text, ...inside) => `<section class="split"><div><h2>${title.html ?? html(title)}</h2>${paragraphs(text)}</div><div class="show">${inside.join("")}</div></section>`;

/* ---- One measure ---- */
const who = ["k", "o", "t"], bar = (name, v, most, text) => Number.isFinite(v) ? `<div class="bar ${name}${v > most ? " cut" : ""}" style="--v:${Math.max(0, Math.min(1, v / most)).toFixed(4)}"><i></i><span>${html(text)}</span></div>` : "";
/** How much better we are, for the last column: { text, good } */
export const factor = v => !Number.isFinite(v) ? null : v >= .95 ? { text: `${v < 9.95 ? v.toFixed(1) : whole(v)}×`, good: v >= 1.1 } : { text: `${(1 / v).toFixed(1)}× slower`, good: false };
export const part = v => Number.isFinite(v) ? { text: Math.abs(v) < .005 ? "0%" : `${v > 0 ? "+" : "−"}${Math.round(100 * Math.abs(v))}%`, good: v < -.02 } : null;
export const points = v => Number.isFinite(v) ? { text: Math.abs(v) < .5 ? "0" : `${v > 0 ? "+" : "−"}${Math.round(Math.abs(v))}`, good: v >= .5 } : null;
/** A bar for each program, and ours is the one to remember. A program is a name, or { name, note }. */
export const race = (programs, all, show, top, names = who) => `<div class="race">${programs.map((p, i) => Number.isFinite(all[i]) ? `<div class="${names[i]}"><span><b>${html(p.name ?? p)}</b>${p.note ? ` <small>${html(p.note)}</small>` : ""}</span><div style="--v:${(all[i] / top).toFixed(4)}"><i></i><span class="big">${html(show(all[i]))}</span></div></div>` : "").join("")}</div>`;
/**
 * Speed, memory, quality or the size of the files. `claim` is what holds for all pictures, and `all` has its values in the order of `programs`, ours first.
 * Each of `rows` is a file format with its values and its gain. `most` is the end of the scale, if it has one. `names` are the classes of the programs.
 */
export function measure({ id, name, claim, text, programs, all, rows, show, most, names = who, foot = "", inside = "" }) {
    const top = most ?? Math.max(...known(all)), end = most ?? longest(rows.flatMap(r => r.values));
    return `<section class="split measure" id="${id}"><div><h2><span>${html(name)}</span> ${html(claim)}</h2>${paragraphs(text)}</div><div class="show">
${race(programs, all, show, top, names)}
<div class="formats">${rows.filter(r => known(r.values).length).map(r => `<div><p><b>${html(r.name)}</b><small>${html(r.note)}</small></p><div>${r.values.map((v, i) => bar(names[i], v, end, show(v))).join("")}</div>${r.gain ? `<strong${r.gain.good ? "" : ' class="same"'}>${html(r.gain.text)}</strong>` : ""}</div>`).join("")}</div>${foot && `<p class="note">${foot}</p>`}${inside}</div></section>`;
}
/** What isn't good yet: [what, how much, who is better] */
export const cons = (title, text, list) => section(title, text, `<ul class="cons">${list.map(([what, much, by]) => `<li><b>${html(what)}</b>${by ? `<em>Better: ${html(by)}</em>` : ""}<span>${html(much)}</span></li>`).join("")}</ul>`);

/* ---- The first screen, and the whole page ---- */
/** `jars` have [name, pictures in a second, note], and `numbers` [link, name, ours, the others]. */
export const hero = ({ title, lead, jars, clock, numbers }) => `<div class="hero"><div><h1>${html(title)}</h1><p class="lead">${lead}</p></div>
${jars.length ? `<div><div class="jars">${jars.map(([name, n, note], i) => `<div class="jar ${i ? "o" : "k"}"><canvas role="img" aria-label="${html(name)}: ${whole(n)} pictures in a second" data-count="${Math.round(n)}"></canvas><span class="big">${whole(n)}</span><b>${html(name)}</b><small>${html(note)}</small></div>`).join("")}</div><p class="clock"><b id="clock">1.00 s</b><span>${html(clock)}</span><button type="button" id="again" hidden>Again</button></p></div>` : ""}</div>
<div class="numbers">${numbers.map(([id, name, ours, others]) => `<a href="#${id}"><small>${html(name)}</small><span class="big">${html(ours)}</span><small>${html(others)}</small></a>`).join("")}</div>`;
export const next = (href, small, title) => `<a class="next" href="${href}"><small>${html(small)}</small><span class="big">${html(title)} →</span></a>`;
/** Three grains and the name */
const brand = `<a class="brand" href="https://github.com/cp-20/kotsubu"><svg viewBox="0 0 20 20" fill="currentColor" aria-hidden="true"><ellipse cx="5.5" cy="13.5" rx="4.6" ry="3.2" transform="rotate(-24 5.5 13.5)"/><ellipse cx="14.6" cy="13.8" rx="4.6" ry="3.2" transform="rotate(38 14.6 13.8)"/><ellipse cx="10.2" cy="5.4" rx="4.6" ry="3.2" transform="rotate(-62 10.2 5.4)"/></svg>Kotsubu</a>`;
export const page = ({ title, about, other: [href, name], style = "", top, body, footer, script = "" }) => `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="#0a2b21">
<meta name="description" content="${html(about)}">
<title>${html(title)} · Kotsubu</title>
<style>${style}</style>
</head>
<body>
<div class="stage"><div class="wrap">
<header>${brand}<nav><a href="${href}">${html(name)}</a><a href="https://github.com/cp-20/kotsubu">GitHub</a><a href="https://www.npmjs.com/package/kotsubu">npm</a></nav></header>
${top}
</div></div>
<main class="wrap">
${body.filter(Boolean).join("\n")}
<footer>${footer}</footer>
</main>
${script}</body>
</html>
`;

/** What the refused pictures are, counted: until 0.12.0, most were long animations, and the pages still said so after that had changed. */
export function kindsOf(pictures) {
    const films = pictures.filter(p => p.frames > 1).length, drawings = pictures.filter(p => p.kind === "drawings" && !(p.frames > 1)).length, rest = pictures.length - films - drawings;
    const list = [[drawings, "SVG drawing"], [films, "animation"], [rest, films + drawings ? "other" : "picture"]].filter(([n]) => n).sort((a, b) => (a[1] === "other") - (b[1] === "other") || b[0] - a[0]).map(([n, name]) => `${n} ${name}${n > 1 ? "s" : ""}`);
    return and(list);
}

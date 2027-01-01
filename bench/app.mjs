// The script of the page with all numbers: the list of all pictures, and all numbers as a file. stats.mjs comes before it in the same file.
import { formats, ms, timed } from "./stats.mjs";

const data = JSON.parse(document.getElementById("data").textContent), all = timed(data), list = document.getElementById("list"), names = Object.fromEntries(formats.map(f => [f.id, f.name]));
const make = (tag, ...inside) => { const e = document.createElement(tag); e.append(...inside); return e; };
const link = p => { const a = make("a", p.title); a.href = p.page, a.rel = "noopener"; return a; };
list.addEventListener("toggle", () => {
    const where = document.getElementById("all"), line = (tag, cells) => make("tr", ...cells.map(c => make(tag, c)));
    if (list.open && !where.firstChild) where.append(make("table", make("thead", line("th", ["Picture", "Kotsubu", data.other.name, "Format", "Pixels", "Author", "License"])), make("tbody", ...all.map(p => line("td", [link(p), p.ours ? ms(p.k) : p.errors?.k ?? "–", p.theirs ? ms(p.o) : p.errors?.o ?? "–",
        names[p.format] ?? p.format, `${p.w} × ${p.h}${p.frames > 1 ? ` × ${p.frames}` : ""}`, p.author, p.license])))));
});
// The front page has a link to this list.
if (location.hash === "#list") list.open = true;
document.getElementById("csv").addEventListener("click", () => {
    const cell = v => /[",\n]/.test(v = String(v ?? "")) ? `"${v.replaceAll('"', '""')}"` : v, of = r => r ? [r[0] * data.cloud.factor, r[1], r[2], r[3]].map((v, i) => i ? v : v.toFixed(2)) : ["", "", "", ""], own = r => r ? [(r[0] * data.cloud.factor).toFixed(2), r[1], r[2]] : ["", "", ""];
    const columns = who => ["ms", "bytes", "points", "memory"].map(n => `${who}_${n}`), text = [["id", "kind", "format", "width", "height", "frames", "bytes", ...columns("kotsubu"), ...columns("other"), "auto_ms", "auto_bytes", "auto_format", "page"], ...all.map(p => [p.id, p.kind, p.format, p.w, p.h, p.frames, p.bytes, ...of(p.ours), ...of(p.theirs), ...own(p.s360.auto), p.page])].map(r => r.map(cell).join(",")).join("\n");
    const a = make("a"); a.href = URL.createObjectURL(new Blob([text], { type: "text/csv" })), a.download = "kotsubu-benchmark.csv", a.click();
});

// The picture in the READMEs: the first screen of the page as a static SVG. Phones show it at half its size, so all text is large.
import { facts, percent, share, timed, times } from "./stats.mjs";

const WIDTH = 720, EDGE = 32, GAP = 32, TRAY = (WIDTH - 2 * EDGE - GAP) / 2, ACROSS = 48, STEP = TRAY / (ACROSS + .5), ROW = .84 * STEP, KINDS = 6;
const chance = i => { const v = Math.sin(i * 12.9898 + 4.1) * 43758.5453; return v - Math.floor(v); }, short = v => String(+v.toFixed(1)).replace(/^(-?)0\./, "$1.");
/** A grain is a short line with round ends, so that a row of them is one path. */
const grain = (row, i) => { const a = (chance(row * ACROSS + i) - .5) * 2.2, x = Math.cos(a) * STEP * .17, y = Math.sin(a) * STEP * .17; return `M${short((i + .5) * STEP - x)} ${short(-y)}l${short(2 * x)} ${short(2 * y)}`; };
const places = row => Array.from({ length: ACROSS }, (_, i) => i).sort((a, b) => chance(1e4 + row * ACROSS + a) - chance(1e4 + row * ACROSS + b));

/** `font` is what comes after `src:` for the titles, or nothing for the letters of the system. */
export function overview(data, font = "") {
    const all = timed(data), count = all.length, down = Math.ceil(count / ACROSS), body = [], { faster, smaller, less } = facts(all), fit = who => all.filter(p => p[who] <= 10).length;
    const text = (x, y, size, value, kind = "") => body.push(`<text x="${short(x)}" y="${short(y)}" font-size="${size}"${kind && ` class="${kind}"`}>${value}</text>`);
    const TOP = 84, bottom = TOP + down * ROW;
    // The rows of a tray from the bottom to the top: full ones, and the rest of one more
    const rows = (x, n, kind) => {
        const at = row => `transform="translate(${short(x + (row & 1) * STEP / 2)} ${short(bottom - (row + .5) * ROW)})"`, full = Math.floor(n / ACROSS), rest = places(full).slice(0, n % ACROSS);
        body.push(`<g class="${kind}">${Array.from({ length: full }, (_, row) => `<use href="#r${row % KINDS}" ${at(row)}/>`).join("")}${rest.length ? `<path ${at(full)} d="${rest.map(i => grain(full % KINDS, i)).join("")}"/>` : ""}</g>`);
    };
    text(EDGE, 50, 21, `How many of ${count.toLocaleString("en")} pictures take less than 10 ms of CPU time?`, "quiet");
    [["k", "Kotsubu"], ["o", data.other.name]].forEach(([who, name], i) => {
        const x = EDGE + i * (TRAY + GAP);
        rows(x, count, "hole"), rows(x, fit(who), who), body.push(`<path class="rule" d="M${x} ${short(bottom + 14)}h${TRAY}"/>`);
        text(x, bottom + 74, 60, percent(share(all, who, 10)), `big ${who}`), text(x, bottom + 106, 21, name, "strong");
    });
    const line = bottom + 136, height = Math.ceil(line + 108);
    body.push(`<path class="rule" d="M${EDGE} ${short(line)}h${WIDTH - 2 * EDGE}"/>`);
    [[`${times(faster)}×`, "as fast"], [percent(smaller), "smaller files"], [percent(less), "less memory"]].forEach(([value, name], i) => { text(EDGE + i * 226, line + 52, 38, value, "big k"), text(EDGE + i * 226, line + 80, 21, name, "quiet"); });
    const title = `${percent(share(all, "k", 10))} of ${count} pictures take less than 10 ms with Kotsubu, and ${percent(share(all, "o", 10))} with ${data.other.name}. Kotsubu is ${times(faster)} times as fast, its files are ${percent(smaller)} smaller at the same quality, and it needs ${percent(less)} less memory.`;
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img"><title>${title}</title><style>${font && `@font-face{font-family:Grain;src:${font}}`}text{font-family:system-ui,-apple-system,"Segoe UI",sans-serif;fill:#f5f0df}.strong{font-weight:600}.big{font-family:Grain,system-ui,sans-serif;font-weight:600;letter-spacing:-.02em}.quiet,text.o{fill:#a5bfb3}.rule{stroke:#f5f0df40}g{fill:none;stroke-width:${short(STEP * .6)};stroke-linecap:round}g.hole{stroke:#f5f0df1c}g.k{stroke:#f5f0df}g.o{stroke:#86a698}</style><defs>${Array.from({ length: KINDS }, (_, row) => `<path id="r${row}" d="${Array.from({ length: ACROSS }, (_, i) => grain(row, i)).join("")}"/>`).join("")}</defs><rect width="${WIDTH}" height="${height}" rx="24" fill="#0a2b21"/>${body.join("")}</svg>\n`;
}

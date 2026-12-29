// The picture in the READMEs: the first screen of the first page as a static SVG. Phones show it at half its size, so all text is large.
import { headline, summary } from "./first.mjs";
import { ms } from "./stats.mjs";

const WIDTH = 720, EDGE = 40, GAP = 40, TRAY = (WIDTH - 2 * EDGE - GAP) / 2, ACROSS = 20, STEP = TRAY / (ACROSS + .5), ROW = .86 * STEP;
const chance = i => { const v = Math.sin(i * 12.9898 + 4.1) * 43758.5453; return v - Math.floor(v); }, short = v => String(+v.toFixed(1)).replace(/^(-?)0\./, "$1.");
/** A grain is a short line with round ends, so that all of a tray are one path. */
const grain = (x, y, i) => { const a = (chance(i) - .5) * 2.2, dx = Math.cos(a) * STEP * .16, dy = Math.sin(a) * STEP * .16; return `M${short(x - dx)} ${short(y - dy)}l${short(2 * dx)} ${short(2 * dy)}`; };
const places = row => Array.from({ length: ACROSS }, (_, i) => i).sort((a, b) => chance(1e4 + row * ACROSS + a) - chance(1e4 + row * ACROSS + b));

/** `font` is what comes after `src:` for the titles, or nothing for the letters of the system. */
export function overview(data, font = "") {
    const { usual, numbers } = summary(data), title = headline(data), counts = [usual.time.k, usual.time.o].map(v => Math.round(1000 / v)), body = [];
    const text = (x, y, size, value, kind = "") => body.push(`<text x="${short(x)}" y="${short(y)}" font-size="${size}"${kind && ` class="${kind}"`}>${value}</text>`);
    const lines = title.replace(", ", ",\n").split("\n"), TOP = 64 + 50 * lines.length, bottom = TOP + Math.ceil(Math.max(...counts) / ACROSS) * ROW;
    lines.forEach((line, i) => text(EDGE, 76 + 50 * i, 46, line, "big"));
    [["k", "Kotsubu"], ["o", data.other.name]].forEach(([who, name], n) => {
        const x = EDGE + n * (TRAY + GAP), last = Math.floor(counts[n] / ACROSS), rest = new Set(places(last).slice(0, counts[n] % ACROSS)), grains = [];
        for (let row = 0; row <= last; row++) for (let i = 0; i < ACROSS; i++) if (row < last || rest.has(i)) grains.push(grain(x + (i + .5 + (row & 1) / 2) * STEP, bottom - (row + .5) * ROW, row * ACROSS + i));
        body.push(`<path class="grains ${who}" d="${grains.join("")}"/><path class="rule" d="M${x} ${short(bottom + 12)}h${TRAY}"/>`);
        text(x, bottom + 68, 52, counts[n], `big ${who}`), text(x, bottom + 98, 20, name, "strong");
    });
    text(EDGE, bottom + 134, 20, "Usual pictures in one second of CPU time", "quiet");
    const line = bottom + 162;
    body.push(`<path class="rule" d="M${EDGE} ${short(line)}h${WIDTH - 2 * EDGE}"/>`);
    numbers.forEach(([, name, value, next], i) => { const x = EDGE + (i & 1) * (TRAY + GAP), y = line + 38 + (i >> 1) * 116; text(x, y, 20, name, "quiet"), text(x, y + 42, 40, value, "big"), text(x, y + 70, 20, next, "quiet"); });
    const height = Math.ceil(line + 38 + 116 + 70 + 34), all = `${title}. The usual picture takes ${ms(usual.time.k)} with Kotsubu and ${ms(usual.time.o)} with ${data.other.name}. ${numbers.slice(1).map(([, name, value, next]) => `${name}: ${value} ${next}`).join(". ")}.`;
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img"><title>${all}</title><style>${font && `@font-face{font-family:Grain;src:${font}}`}text{font-family:system-ui,-apple-system,"Segoe UI",sans-serif;fill:#f5f0df}.strong{font-weight:600}.big{font-family:Grain,system-ui,sans-serif;font-weight:600;letter-spacing:-.02em}.quiet,text.o{fill:#a5bfb3}.rule{stroke:#f5f0df40}.grains{fill:none;stroke-width:${short(STEP * .58)};stroke-linecap:round}.grains.k{stroke:#f5f0df}.grains.o{stroke:#86a698}</style><rect width="${WIDTH}" height="${height}" rx="24" fill="#0a2b21"/>${body.join("")}</svg>\n`;
}

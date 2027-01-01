// The picture in the READMEs: the first screens of the front page and of the page with the numbers as a static SVG. Phones show it at half its size, so all text is large.
import { headline, summary } from "./first.mjs";
import { ms } from "./stats.mjs";

const WIDTH = 720, EDGE = 40, GAP = 40, TRAY = (WIDTH - 2 * EDGE - GAP) / 2, ACROSS = 20, STEP = TRAY / ACROSS, SIDE = .84 * STEP;
const short = v => String(+v.toFixed(1)).replace(/^(-?)0\./, "$1.");

/** `font` is what comes after `src:` for the titles, or nothing for the letters of the system. */
export function overview(data, font = "") {
    const { usual, numbers } = summary(data), title = headline(data), counts = [usual.time.k, usual.time.o].map(v => Math.round(1000 / v)), body = [];
    const text = (x, y, size, value, kind = "") => body.push(`<text x="${short(x)}" y="${short(y)}" font-size="${size}"${kind && ` class="${kind}"`}>${value}</text>`);
    const lines = title.replace(", ", ",\n").split("\n"), TOP = 64 + 50 * lines.length, bottom = TOP + Math.ceil(Math.max(...counts) / ACROSS) * STEP;
    lines.forEach((line, i) => text(EDGE, 76 + 50 * i, 46, line, "big"));
    [["k", "Kotsubu"], ["o", data.other.name]].forEach(([who, name], n) => {
        const x = EDGE + n * (TRAY + GAP), tiles = Array.from({ length: counts[n] }, (_, i) => `M${short(x + i % ACROSS * STEP)} ${short(bottom - (Math.floor(i / ACROSS) + 1) * STEP)}h${short(SIDE)}v${short(SIDE)}h-${short(SIDE)}z`);
        body.push(`<path class="tiles ${who}" d="${tiles.join("")}"/><path class="rule" d="M${x} ${short(bottom + 12)}h${TRAY}"/>`);
        text(x, bottom + 68, 52, counts[n], `big ${who}`), text(x, bottom + 98, 20, name, "strong");
    });
    text(EDGE, bottom + 134, 20, "Pictures in one second", "quiet");
    const line = bottom + 162;
    body.push(`<path class="rule" d="M${EDGE} ${short(line)}h${WIDTH - 2 * EDGE}"/>`);
    numbers.forEach(([, name, value, next], i) => { const x = EDGE + (i & 1) * (TRAY + GAP), y = line + 38 + (i >> 1) * 116; text(x, y, 20, name, "quiet"), text(x, y + 42, 40, value, "big"), text(x, y + 70, 20, next, "quiet"); });
    const height = Math.ceil(line + 38 + 116 + 70 + 34), all = `${title}. The usual picture takes ${ms(usual.time.k)} with Kotsubu and ${ms(usual.time.o)} with ${data.other.name}. ${numbers.slice(1).map(([, name, value, next]) => `${name}: ${value} ${next}`).join(". ")}.`;
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img"><title>${all}</title><style>${font && `@font-face{font-family:Grain;src:${font}}`}text{font-family:system-ui,-apple-system,"Segoe UI",sans-serif;fill:#fff}.strong{font-weight:600}.big{font-family:Grain,system-ui,sans-serif;font-weight:600;letter-spacing:-.02em}.quiet,text.o{fill:#a3a3ad}text.k,.tiles.k{fill:#d4ff3a}.rule{stroke:#ffffff33}.tiles.o{fill:#5c5c67}</style><rect width="${WIDTH}" height="${height}" rx="24" fill="#08080a"/>${body.join("")}</svg>\n`;
}

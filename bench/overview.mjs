// The picture in the READMEs. GitHub and npm show a static SVG, and it links to the page. Phones show it at half its size, so all text is large.
import { facts, percent, share, timed, times } from "./stats.mjs";

const WIDTH = 720, FIELD = 332, GAP = WIDTH - 2 * FIELD - 8;

export function overview(data) {
    const all = timed(data), count = all.length, across = Math.ceil(Math.sqrt(count * 1.9)), step = FIELD / across, down = Math.ceil(count / across), body = [];
    const text = (x, y, size, value, kind = "") => body.push(`<text x="${x}" y="${y}" font-size="${size}"${kind && ` class="${kind}"`}>${value}</text>`);
    // Dots of the first n pictures: full rows and the rest of one more
    const dots = (x, y, n, kind) => {
        const full = Math.floor(n / across), rest = n % across, rect = (row, w, h) => w && h ? `<rect x="${x}" y="${(y + row * step).toFixed(2)}" width="${(w * step).toFixed(2)}" height="${(h * step).toFixed(2)}" fill="url(#${kind})"/>` : "";
        body.push(rect(0, across, full) + rect(full, rest, 1));
    };
    const TOP = 158, bottom = TOP + down * step, { faster, smaller, less } = facts(all);
    text(4, 26, 21, `${count.toLocaleString("en")} pictures: how many take less than 10 ms of CPU time?`, "quiet");
    [["k", "Kotsubu"], ["o", data.other.name]].forEach(([who, name], i) => {
        const x = 4 + i * (FIELD + GAP), n = all.filter(p => p[who] <= 10).length;
        text(x, 70, 21, name, "strong"), text(x, 132, 60, percent(share(all, who, 10)), "big");
        dots(x, TOP, count, `none${i}`), dots(x, TOP, n, who);
    });
    const line = bottom + 22;
    body.push(`<path class="rule" d="M4 ${line.toFixed(1)}H${WIDTH - 4}"/>`);
    [[`${times(faster)}×`, "as fast"], [`${percent(smaller)}`, "smaller files"], [`${percent(less)}`, "less memory"]].forEach(([value, name], i) => { text(4 + i * 244, line + 48, 36, value, "big"), text(4 + i * 244, line + 76, 21, name, "quiet"); });
    const height = Math.ceil(line + 92), pattern = (id, x) => `<pattern id="${id}" x="${x}" y="${TOP}" width="${step}" height="${step}" patternUnits="userSpaceOnUse"><circle cx="${step / 2}" cy="${step / 2}" r="${(step * .39).toFixed(2)}" class="${id.replace(/\d/, "")}"/></pattern>`;
    const title = `${percent(share(all, "k", 10))} of ${count} pictures take less than 10 ms with Kotsubu, and ${percent(share(all, "o", 10))} with ${data.other.name}. Kotsubu is ${times(faster)} times as fast, its files are ${percent(smaller)} smaller at the same quality, and it needs ${percent(less)} less memory.`;
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img"><title>${title}</title><style>text{font-family:system-ui,-apple-system,"Segoe UI",sans-serif;fill:#172821}.strong{font-weight:650}.big{font-weight:720;letter-spacing:-.03em}.quiet{fill:#53655d}.rule{stroke:#dce4df}.k{fill:#007657}.o{fill:#7f8c86}.none{fill:#dfe6e2}@media(prefers-color-scheme:dark){text{fill:#eff6f1}.quiet{fill:#acbcb4}.rule{stroke:#2b3b33}.k{fill:#1ea87b}.o{fill:#75837c}.none{fill:#26332d}}</style><defs>${pattern("k", 4)}${pattern("none0", 4)}${pattern("o", 4 + FIELD + GAP)}${pattern("none1", 4 + FIELD + GAP)}</defs>${body.join("")}</svg>\n`;
}

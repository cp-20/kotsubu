// The picture in the READMEs. GitHub and npm show a static SVG, and it links to the page.
import { logs, swarm, ticks } from "./swarm.mjs";

const WIDTH = 720, LEFT = 176, RIGHT = 640, RADIUS = 2.1;
const escape = text => String(text).replaceAll("&", "&amp;").replaceAll("<", "&lt;");
const ms = n => n.toFixed(n < 9.95 ? 1 : 0);

export function overview({ pictures, groups, engines, limit }) {
    const other = "other", done = (p, e) => Array.isArray(p.results[e]);
    const both = pictures.filter(p => done(p, "kotsubu") && done(p, other)), all = both.flatMap(p => [p.results.kotsubu[0], p.results[other][0]]);
    const low = Math.min(...all) * .9, high = Math.max(...all) * 1.05, x = logs(low, high, LEFT, RIGHT), body = [];
    const text = (x, y, value, kind = "", anchor = "start") => body.push(`<text x="${+x.toFixed(1)}" y="${y}" text-anchor="${anchor}"${kind && ` class="${kind}"`}>${escape(value)}</text>`);
    const dots = (list, kind, place) => body.push(`<path class="${kind}" d="${list.map(d => `M${d.x.toFixed(1)} ${place(d).toFixed(1)}h.01`).join("")}"/>`);

    text(12, 24, "● Kotsubu", "strong");
    text(LEFT, 24, "● " + engines[other].name, "other");
    text(708, 24, "Median", "", "end");
    let y = 62;
    const marks = [];
    for (const group of groups) {
        const list = both.filter(p => p.group === group.id);
        const [ours, theirs] = ["kotsubu", other].map(e => swarm(list, p => x(p.results[e][0]), RADIUS)), reach = dots => Math.max(...dots.map(d => d.h));
        const middle = y + Math.max(reach(ours), 12) + 4;
        dots(ours, "dots", d => middle - d.h - 3);
        dots(theirs, "dots others", d => middle + d.h + 3);
        text(12, middle + 5, group.name);
        text(708, middle - 3, ms(group.ms.kotsubu) + " ms", "strong", "end");
        text(708, middle + 14, ms(group.ms[other]) + " ms", "other", "end");
        y = middle + Math.max(reach(theirs), 12) + 12;
        marks.push(`<path class="rule" d="M12 ${y - 2}H708"/>`);
    }
    const labels = ticks(low, high, x, 40).map(v => `<path class="${v === limit ? "limit" : "rule"}" d="M${x(v).toFixed(1)} 52V${y - 2}"/><text x="${x(v).toFixed(1)}" y="46" text-anchor="middle" class="small">${v}${v === limit ? " ms" : ""}</text>`);
    const height = y + 6;
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${height}" viewBox="0 0 ${WIDTH} ${height}" role="img" aria-labelledby="title desc">
<title id="title">CPU time for ${both.length} pictures</title>
<desc id="desc">Each dot is one picture, on a logarithmic axis. ${escape(engines.kotsubu.name)} is above the middle of each row, ${escape(engines[other].name)} below. The dashed line is at ${limit} ms.</desc>
<style>
text{font:14px system-ui,sans-serif;fill:#253a33;font-variant-numeric:tabular-nums}
.small{font-size:12px;fill:#53655d}
.strong{font-weight:680;fill:#007657}
.other{fill:#66756e}
.dots{fill:none;stroke:#007657;stroke-width:${2 * RADIUS};stroke-linecap:round}
.others{stroke:#a3b0aa}
.rule{stroke:#e1e6e4}
.limit{stroke:#53655d;stroke-width:1.5;stroke-dasharray:5 4}
@media(prefers-color-scheme:dark){
text{fill:#dde9e3}
.small{fill:#acbcb4}
.strong{fill:#5dd8ab}
.other{fill:#9fb0a7}
.dots{stroke:#35bd90}
.others{stroke:#66756e}
.rule{stroke:#36423d}
.limit{stroke:#acbcb4}
}
</style>
${[...marks, ...labels, ...body].join("\n")}
</svg>
`;
}

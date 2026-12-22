import { summarize } from "./stats.mjs";

// GitHub and npm render a static SVG. The linked report exposes every
// workload, both output policies and the underlying samples offline.
export function summary(data) {
    const labels = { kotsubu: "Kotsubu", v215: "v" + data.environment.v215, v208: "v" + data.environment.v208 };
    const order = Object.keys(labels);
    const entries = data.qualities.map(q => summarize(data, "all", q));
    const body = [];
    const text = (x, y, value, klass = "", anchor = "start") =>
        body.push('<text class="' + klass + '" x="' + x + '" y="' + y + '" text-anchor="' + anchor + '">' + value + '</text>');
    const columns = [
        { key: "ratio", label: "Output / input", unit: "%", x: 183 },
        { key: "cpu", label: "Median CPU", unit: " ms", x: 456 },
    ];
    for (const col of columns) {
        col.max = Math.max(...entries.flatMap(stats => order.map(engine => stats[engine][col.key])));
        text(col.x, 28, col.label, "heading");
    }
    text(12, 28, "WebP", "heading");
    for (const [i, q] of data.qualities.entries()) {
        const y = 61 + i * 84;
        const stats = entries[i];
        body.push('<path class="rule" d="M12 ' + (y-20) + 'H708"/>');
        text(12, y + 23, "Q" + q, "heading");
        for (const [j, engine] of order.entries()) {
            const row = y + j * 22;
            text(88, row, labels[engine], engine === "kotsubu" ? "strong" : "");
            for (const col of columns) {
                const v = stats[engine][col.key];
                const width = Math.round(1700 * v / col.max) / 10;
                body.push('<rect x="' + col.x + '" y="' + (row-11) + '" height="12" width="' + width +
                    '" class="' + engine + '"/>');
                text(col.x + 246, row, v.toFixed(1) + col.unit, engine === "kotsubu" ? "strong" : "", "end");
            }
        }
    }
    return `<svg xmlns="http://www.w3.org/2000/svg" width="720" height="296" viewBox="0 0 720 296" role="img" aria-labelledby="title desc">
<title id="title">WebP size and CPU time for ${data.cases.length} images</title>
<desc id="desc">Kotsubu and two versions of wasm-image-optimization in local workerd. Each column uses a common zero baseline. Lower values are better.</desc>
<style>
text{font:14px system-ui,sans-serif;fill:#253a33;font-variant-numeric:tabular-nums}
.heading,.strong{font-weight:680}
.heading{font-size:16px}
.kotsubu,.strong{fill:#007657}
.v215{fill:#a26625}
.v208{fill:#6468a0}
.rule{stroke:#e1e6e4}
@media(prefers-color-scheme:dark){
text{fill:#dde9e3}
.kotsubu,.strong{fill:#5dd8ab}
.v215{fill:#f2b56a}
.v208{fill:#adb1f4}
.rule{stroke:#36423d}
}
</style>
${body.join("\n")}
</svg>\n`;
}

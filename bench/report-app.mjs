const byId = id => document.getElementById(id);
const data = JSON.parse(byId("dataset").textContent);
const env = data.environment;
const names = { kotsubu: "Kotsubu", keep: "Kotsubu", v208: "v" + env.v208, v215: "v" + env.v215 };
const digits = (value, n = 1) => value == null ? "—" : value.toFixed(n);
const ms = n => n == null ? "—" : digits(n, n < 10 ? 2 : 1) + " ms";
const percent = n => n == null ? "—" : digits(n) + "%";
const size = n => !n ? "0 B" : n < 1024 ? n + " B" : n < 1024 ** 2
    ? digits(n / 1024) + " KiB" : digits(n / 1024 ** 2, 2) + " MiB";
const mib = n => digits(n, n < 10 ? 2 : 1) + " MiB";
const rate = n => n == null ? "—" : digits(n) + "/s";
const score = n => digits(n, 4);
const metrics = {
    ratio: ["Output as a share of input", percent, false, 100],
    bytes: ["Total output size", size, false],
    cpu: ["Median CPU time", ms, false, 10],
    p95: ["95th percentile CPU time", ms, false, 10],
    batch: ["CPU per image in a batch", ms, false, 10],
    within: ["Requests within 10 ms of CPU", percent, true],
    throughput: ["Images per second", rate, true],
    wall: ["Median request latency", ms, false],
    ssim: ["Mean image similarity", score, true],
};
let quality = 90;
const policy = () => byId("policy").value;
const group = () => byId("group").value;
const series = () => [policy(), "v215", "v208"];
const selected = () => selectCases(data, group());
const allStats = () => data.qualities.map(q => summarize(data, group(), q));
function el(tag, text, cls) {
    const element = document.createElement(tag);
    if (text !== undefined) element.textContent = text;
    if (cls) element.className = cls;
    return element;
}
function write(id, text) {
    byId(id).textContent = text;
}

function chart(summaries) {
    const key = byId("metric").value;
    const [title, format, high, limit] = metrics[key];
    const keys = series();
    const maximum = scale(key, summaries.flatMap(set => keys.map(k => set[k][key])));
    const threshold = limit && limit < maximum;
    const { cases, input } = summaries[0][keys[0]];
    write("measure", title);
    write("direction", high ? "Higher is better" : "Lower is better");
    const suffix = key === "ratio" ? " · Original = 100%" : threshold ? " · Dashed mark at 10 ms" :
        key === "batch" ? " · " + data.batchSize + " images per request" : "";
    write("input", cases + " images · " + size(input) + " input" + suffix);
    const plot = byId("plot");
    const axis = el("div", undefined, "axis");
    const ticks = el("div");
    const axisValue = x => key === "bytes" ? size(Math.round(x)) : key === "ssim" ? digits(x, 1) : format(x);
    ticks.append(el("span", "0"), el("span", axisValue(maximum / 2)), el("span", axisValue(maximum)));
    axis.append(ticks);
    axis.setAttribute("aria-hidden", "true");
    plot.replaceChildren(axis);
    for (const [i, q] of data.qualities.entries()) {
        const level = el("div", "Q" + q, "level");
        if (q === 100) level.append(el("small", "Lossless"));
        const cluster = el("div", undefined, "cluster");
        const bars = el("div");
        for (const engine of keys) {
            const value = summaries[i][engine][key];
            const row = el("div", undefined, "bar");
            row.dataset.brand = engine;
            const track = el("span", undefined, "track" + (threshold ? " mark" : ""));
            track.setAttribute("aria-hidden", "true");
            const length = Math.max(0, Math.min(100, 100 * (value ?? 0) / maximum));
            track.style.setProperty("--length", length + "%");
            if (threshold) track.style.setProperty("--limit", 100 * limit / maximum + "%");
            track.append(el("span", undefined, "amount"));
            row.append(el("span", names[engine]), track, el("span", format(value)));
            bars.append(row);
        }
        cluster.append(level, bars);
        plot.append(cluster);
    }
    const failures = summaries.reduce((n, set) => n + keys.reduce((m, k) => m + set[k].failed, 0), 0);
    write("note", (policy() === "keep"
        ? "Only Kotsubu can retain the original or return a compact SVG here. Retained files may exceed the target dimensions."
        : "All three encoders target WebP with the same bounds. Q100 encodes the resized pixels losslessly.") +
        (failures ? " Failed conversions excluded: " + failures + "." : ""));
}

function table(id, title, lines) {
    const table = el("table");
    table.setAttribute("aria-label", title);
    const head = el("thead"), body = el("tbody"), header = el("tr");
    for (const label of [title, ...series().map(k => names[k])]) {
        const th = el("th", label);
        th.scope = "col";
        header.append(th);
    }
    head.append(header);
    for (const [label, value] of lines) {
        const tr = el("tr"), th = el("th", label);
        th.scope = "row";
        tr.append(th);
        for (const key of series()) tr.append(el("td", String(value(key))));
        body.append(tr);
    }
    table.append(head, body);
    byId(id).replaceChildren(table);
}

function detail(stats) {
    table("numbers", "Q" + quality, [
        ["Output", k => size(stats[k].bytes)],
        ["Output / input", k => percent(stats[k].ratio)],
        ["Files that grew", k => stats[k].growth],
        ["CPU median", k => ms(stats[k].cpu)],
        ["CPU p95", k => ms(stats[k].p95)],
        ["CPU ≤ 10 ms", k => percent(stats[k].within)],
        ["CPU in batch", k => ms(stats[k].batch)],
        ["Latency median", k => ms(stats[k].wall)],
        ["Throughput", k => rate(stats[k].throughput)],
        ["RGB SSIM", k => score(stats[k].ssim)],
        ["Lossless WebP", k => stats[k].lossless + "/" + stats[k].encoded],
        ["Loop changes", k => stats[k].loopChanges],
        ["Failed conversions", k => stats[k].failed],
    ]);
    const x = stats[policy()];
    const changed = series().some(k => stats[k].loopChanges);
    const policyNote = policy() === "keep" ?
        x.original + " originals, " + x.svg + " compact SVGs and " + x.encoded + " WebP files. " : "";
    write("checks", policyNote + (changed
        ? "Some finite GIF loops became infinite in wasm-image-optimization. Their sizes and timings are included."
        : "Frame counts, durations and loop counts are checked against each input.") +
        (quality !== 100 ? " At Q" + quality + ", Kotsubu may use lossless WebP for a small palette." : ""));
    for (const button of document.querySelectorAll("[data-q]"))
        button.setAttribute("aria-pressed", String(Number(button.dataset.q) === quality));
    table("capacity", "Footprint", [
        ["Wasm capacity", k => mib(stats[k].heap)],
        ["Process peak RSS", k => mib(stats[k].rss)],
        ["Bundle size", k => size(data.bundles[k].bytes)],
        ["Bundle, gzip", k => size(data.bundles[k].gzip)],
    ]);
    write("lite", "The kotsubu/lite bundle is " + size(data.bundles.lite.bytes) +
        " (" + size(data.bundles.lite.gzip) + " gzip). Timings use the full entry point.");
}

function inspect() {
    const item = data.cases.find(c => c.id === byId("image").value);
    if (!item) return;
    const { id, width, height, target, bytes, frames, duration } = item;
    const group = data.rows.filter(r => r.id === id && r.q === quality);
    const rows = Object.fromEntries(group.map(r => [r.engine, {
        ...r, ...aggregate([{ ...r, input: bytes }], data.batchSize),
    }]));
    write("source", width + " × " + height + " → " + target.join(" × ") + " · " + size(bytes) +
        (frames > 1 ? " · " + frames + " frames · " + duration + " ms · " +
            (item.loops ? item.loops + " plays" : "infinite loop") : ""));
    const shown = k => rows[k];
    table("individual", "Q" + quality, [
        ["Result", k => shown(k).action === "encoded" ? shown(k).mode : shown(k).action ?? "error"],
        ["Output", k => size(shown(k).bytes)],
        ["Output / input", k => percent(shown(k).ratio)],
        ["Median CPU", k => ms(shown(k).cpu)],
        ["CPU p95", k => ms(shown(k).p95)],
        ["RGB SSIM", k => score(shown(k).ssim)],
        ...(frames > 1 ? [
            ["Frames", k => shown(k).frames ?? "—"],
            ["Duration", k => shown(k).duration + " ms"],
            ["Plays", k => shown(k).loops === 0 ? "Infinite" : shown(k).loops ?? "—"],
        ] : []),
        ["Differences", k => shown(k).flags.join(", ") || "None"],
    ]);
}

function update() {
    const stats = allStats();
    chart(stats);
    detail(stats[data.qualities.indexOf(quality)]);
    const image = byId("image"), previous = image.value;
    image.replaceChildren(...selected().map(c => {
        const option = el("option", c.file);
        option.value = c.id;
        return option;
    }));
    if (selected().some(c => c.id === previous)) image.value = previous;
    inspect();
}
write("context", (data.smoke ? "Smoke test · " : "") + "Kotsubu " + env.kotsubu +
    " vs. wasm-image-optimization · Local workerd · One logical CPU");
write("machine", env.cpu + " · " + env.platform + " " + env.arch + " · workerd " + env.workerd +
    " · Wrangler " + env.wrangler + " · Node.js " + env.node + ". " + data.trials +
    " trials of " + data.rounds + " single requests per input and quality, plus one batch of " +
    data.batchSize + " conversions per trial. Each case runs once before sampling in a fresh process per workload and trial.");
write("release", "Kotsubu " + env.kotsubu + " · " + data.cases.length + " inputs · " +
    data.rows.length * data.rounds * data.trials + " timed single requests");
for (const id of ["metric", "group", "policy"]) byId(id).addEventListener("change", update);
byId("image").addEventListener("change", inspect);
for (const button of document.querySelectorAll("[data-q]")) {
    button.addEventListener("click", () => {
        quality = Number(button.dataset.q);
        update();
    });
}
byId("csv").addEventListener("click", () => {
    const url = URL.createObjectURL(new Blob([csv(data)], { type: "text/csv" }));
    const a = el("a");
    a.href = url;
    a.download = "kotsubu-benchmark.csv";
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
});
update();

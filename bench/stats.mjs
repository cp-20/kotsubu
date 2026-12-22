// Shared by the offline report, CSV exporter and tests.
export const variants = ["kotsubu", "keep", "v208", "v215"];

export function quantile(values, probability) {
    if (!values.length) return null;
    const sorted = values.slice().sort((a, b) => a - b);
    const position = probability * (sorted.length - 1);
    const lower = Math.floor(position);
    return sorted[lower] + (sorted[Math.ceil(position)] - sorted[lower]) * (position - lower);
}

export function aggregate(rows, batchSize) {
    const valid = rows.filter(r => r.status === 200);
    const total = (items, get) => items.reduce((sum, item) => sum + get(item), 0);
    const input = total(valid, r => r.input);
    const bytes = total(valid, r => r.bytes);
    const samples = valid.flatMap(r => r.samples);
    const cpu = samples.map(s => s[0] / 1000);
    const latency = samples.map(s => s[1] / 1000);
    const repeated = valid.flatMap(r => r.batches.map(([c]) => c / (1000 * batchSize)));
    const comparisons = valid.filter(r => r.ssim !== null);
    const onTime = cpu.filter(ms => ms <= 10).length;
    return {
        cases: rows.length, failed: rows.length - valid.length,
        changed: valid.filter(r => r.flags.length).length,
        loopChanges: valid.filter(r => r.flags.includes("loops")).length,
        encoded: valid.filter(r => r.action === "encoded").length,
        original: valid.filter(r => r.action === "original").length,
        svg: valid.filter(r => r.action === "svg").length,
        lossless: valid.filter(r => r.mode === "lossless").length,
        growth: valid.filter(r => r.bytes > r.input).length,
        input, bytes, ratio: input ? bytes / input * 100 : null,
        cpu: quantile(cpu, 0.5), p95: quantile(cpu, 0.95),
        wall: quantile(latency, 0.5),
        batch: quantile(repeated, 0.5),
        throughput: samples.length ? 1e6 * samples.length / total(samples, s => s[1]) : null,
        within: cpu.length ? 100 * onTime / cpu.length : null,
        onTime, samples: cpu.length,
        ssim: comparisons.length ? total(comparisons, r => r.ssim) / comparisons.length : null,
    };
}

export function selectCases(data, group) {
    return data.cases.filter(item => group === "all" || item.group === group);
}

export function summarize(data, group, q) {
    const input = new Map(selectCases(data, group).map(item => [item.id, item.bytes]));
    const rows = data.rows.filter(r => input.has(r.id) && r.q === q).map(r => ({ ...r, input: input.get(r.id) }));
    return Object.fromEntries(variants.map(key => {
        const chosen = row => row.engine === key && (group === "all" || group === row.group);
        const stats = aggregate(rows.filter(r => r.engine === key), data.batchSize);
        const memory = data.processes.filter(chosen);
        return [key, {
            ...stats,
            heap: Math.max(...data.heaps.filter(chosen).map(v => v.maximum)) / (1024 ** 2),
            rss: Math.max(...memory.map(v => v.high)) / 1024,
            idle: quantile(memory.map(v => v.idle / 1024), 0.5),
            control: quantile(memory.flatMap(v => v.control.map(([us]) => us / 1000)), 0.5),
        }];
    }));
}

export function scale(metric, values) {
    if (metric === "within") return 100;
    if (metric === "ssim") return 1;
    const maximum = Math.max(...values, metric === "ratio" ? 100 : 0.001);
    const step = 10 ** (Math.floor(Math.log10(maximum)) - 1);
    return Math.ceil(maximum / step) * step;
}

export function checkData(data) {
    function check(test, what) {
        if (!test) throw new Error("Invalid benchmark " + what);
    }
    function keys(obj, names) {
        check(Object.keys(obj).sort().join(" ") === names, "fields");
    }
    function verifySamples(samples, n) {
        check(samples.length === n && samples.every(s => s.length === 3 &&
            s.every(i => Number.isSafeInteger(i) && i >= 0) && s[0] && s[1]), "samples");
    }
    keys(data, "batchSize bundles cases environment heaps processes qualities rounds rows schema seed smoke trials");
    keys(data.environment, "arch compatibilityDate cpu kotsubu logicalCPUs miniflare node platform v208 v215 workerd wrangler");
    check(data.schema === 1 && data.environment.logicalCPUs === 1, "environment");
    check(data.qualities.join(",") === "90,95,100", "qualities");
    check(data.trials === (data.smoke ? 1 : 2) && data.rounds === (data.smoke ? 1 : 4), "trial design");
    check(data.batchSize === (data.smoke ? 2 : 4), "batch size");
    check(data.cases.length === (data.smoke ? 6 : 48), "case count");
    const groups = ["jpeg", "photo-png", "graphics", "svg", "gif-short", "gif-long"];
    const ids = new Map();
    for (const item of data.cases) {
        keys(item, "bytes duration file frames group height id loops sha256 target width");
        check(!ids.has(item.id) && /^[a-z]+-[a-z0-9-]+$/.test(item.id), "image id");
        check(item.file.startsWith(item.id + ".") && /^[a-z0-9-]+\.(png|jpg|gif|svg)$/.test(item.file), "file");
        check(groups.includes(item.group) && /^[0-9a-f]{64}$/.test(item.sha256), "source");
        check(item.bytes > 0 && item.width > 0 && item.height > 0 && item.frames > 0, "source dimensions");
        ids.set(item.id, item);
    }
    const seen = new Set();
    const outputs = new Set(variants.flatMap(e => data.cases.flatMap(item =>
        data.qualities.map(q => [item.id, q, e].join(".")))));
    for (const r of data.rows) {
        keys(r, "action batches bytes duration engine flags frames id loops mode q samples sha256 size ssim status type");
        const key = [r.id, r.q, r.engine].join(".");
        check(outputs.delete(key), key);
        verifySamples(r.samples, data.trials * data.rounds);
        verifySamples(r.batches, data.trials);
        check(/^[0-9a-f]{64}$/.test(r.sha256), "output digest");
        check(r.ssim === null || (Number.isFinite(r.ssim) && r.ssim >= -1 && r.ssim <= 1), "SSIM");
        const item = ids.get(r.id);
        if (r.status === 200) {
            check(["original", "svg", "encoded"].includes(r.action) && r.bytes > 0, "output");
            if (r.engine !== "keep") check(r.action === "encoded" && r.type === "image/webp", "forced output");
            else if (r.action === "original") check(r.sha256 === item.sha256 && item.bytes === r.bytes, "original");
            else check(r.bytes < item.bytes, "size policy");
            if (r.engine === "kotsubu" || r.engine === "keep") {
                check(!r.flags.length && r.frames === item.frames && r.loops === item.loops, "animation");
                check(r.q !== 100 || r.action !== "encoded" || r.mode === "lossless", "lossless mode");
            }
        } else check(r.flags.includes("conversion"), "missing error flag");
    }
    check(!outputs.size, "incomplete matrix");
    for (const v of data.processes) {
        keys(v, "control engine group high idle rss trial");
        const key = [v.group, v.engine, v.trial].join(".");
        check(!seen.has(key) && groups.includes(v.group) && variants.includes(v.engine), "duplicate process");
        check(Number.isInteger(v.trial) && v.trial >= 0 && v.trial < data.trials, "trial");
        check(v.high >= v.rss && v.high >= v.idle && v.idle > 0, "memory");
        verifySamples(v.control, data.smoke ? 1 : 8);
        seen.add(key);
    }
    check(seen.size === groups.length * variants.length * data.trials, "process count");
    seen.clear();
    for (const h of data.heaps) {
        keys(h, "engine group maximum");
        const key = h.group + "." + h.engine;
        check(!seen.has(key) && groups.includes(h.group) && variants.includes(h.engine), "heap probe");
        check(h.maximum > 0 && h.maximum % 65536 === 0, "heap capacity");
        seen.add(key);
    }
    check(seen.size === groups.length * variants.length, "heap count");
    keys(data.bundles, "keep kotsubu lite v208 v215");
    for (const v of Object.values(data.bundles)) {
        keys(v, "bytes gzip modules");
        check(v.bytes >= v.gzip && v.gzip > 0 && v.modules > 0, "bundle size");
    }
}

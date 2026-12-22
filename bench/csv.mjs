import { aggregate } from "./stats.mjs";

// One row per image, requested quality and engine. Column names carry units.
export function csv(data) {
    const records = [];
    const num = value => value == null ? "" : Number(value.toFixed(6));
    const cell = value => '"' + String(value ?? "").replaceAll('"', '""') + '"';
    const ids = new Map(data.cases.map(c => [c.id, c]));
    for (const row of data.rows) {
        const item = ids.get(row.id);
        const result = aggregate([{ ...row, input: item.bytes }], data.batchSize);
        const record = {
            input: item.file, workload: item.group, source_width: item.width, source_height: item.height,
            target_width: item.target[0], target_height: item.target[1],
            source_frames: item.frames, source_duration_ms: item.duration, source_plays: item.loops,
            engine: row.engine, version: data.environment[row.engine === "keep" ? "kotsubu" : row.engine],
            quality: row.q, status: row.status, action: row.action, content_type: row.type, encoding: row.mode,
            input_bytes: item.bytes, output_bytes: row.bytes, output_percent: num(result.ratio),
            cpu_p50_ms: num(result.cpu), cpu_p95_ms: num(result.p95), cpu_within_10ms_percent: num(result.within),
            batch_cpu_per_image_ms: num(result.batch), latency_p50_ms: num(result.wall),
            images_per_second: num(result.throughput), rgb_ssim: num(row.ssim), frames: row.frames,
            duration_ms: row.duration, plays: row.loops, flags: row.flags.join("|"),
        };
        if (!records.length) records.push(Object.keys(record).join(","));
        records.push(Object.values(record).map(cell).join(","));
    }
    return records.join("\r\n") + "\r\n";
}

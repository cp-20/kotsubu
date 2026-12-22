import { test } from "node:test";
import assert from "node:assert/strict";
import { engines, qualities, schedule, groups } from "./schedule.mjs";
import { aggregate, scale, quantile, summarize, checkData } from "./stats.mjs";

test("quality and order stay balanced across rounds", () => {
    const cases = Array.from({ length: 8 }, (_, i) => ({ id: "case" + i }));
    for (const trial of [0, 1]) {
        const slots = new Map();
        for (let round = 1; round <= 4; round++) {
            const jobs = schedule(cases, trial, round);
            assert.deepEqual(jobs, schedule(cases, trial, round));
            assert.equal(jobs.length, cases.length * qualities.length);
            for (const { item, q, sequence } of jobs) {
                assert.deepEqual(sequence.slice().sort(), engines.slice().sort());
                for (const [slot, engine] of sequence.entries()) {
                    const key = [item.id, q, engine].join(".");
                    if (!slots.has(key)) slots.set(key, []);
                    slots.get(key).push(slot);
                }
            }
        }
        assert.equal(slots.size, cases.length * qualities.length * engines.length);
        for (const values of slots.values()) assert.deepEqual(values.sort(), [0, 1, 2, 3]);
    }
});

test("CPU and byte summaries weight the correct observations", () => {
    const image = (input, bytes, cpu, wall, action) => ({
        input, bytes, action, status: 200, flags: [], ssim: 0.95,
        samples: cpu.map(value => [value, wall, 1]),
        batches: [[4000, 5000, 100]],
    });
    const stats = aggregate([
        image(10, 10, [5000, 3000], 7000, "original"),
        image(90, 40, [10000, 20000], 18000, "encoded"),
    ], 4);
    assert.equal(stats.ratio, 50);
    assert.equal(stats.cpu, 7.5);
    assert(Math.abs(stats.p95 - 18.5) < 1e-12);
    assert.equal(stats.within, 75);
    assert.equal(stats.throughput, 80);
    assert.equal(stats.batch, 1);
    assert.equal(stats.original, 1);
    assert.equal(stats.failed, 0);
    assert.equal(quantile([2, 6, 10], 0.25), 4);
    assert.equal(quantile([], 0.95), null);
});

test("retain growth, missing conversions and target violations in the report", () => {
    const summary = aggregate([{ status: 422, bytes: 0, input: 20, flags: ["conversion"] },
        { status: 200, bytes: 28, input: 20, samples: [[2, 5, 1]], batches: [[5, 7, 1]],
          ssim: null, flags: ["frames"] }], 4);
    assert.equal(summary.ratio, 140);
    assert.equal(summary.failed, 1);
    assert.equal(summary.changed, 1);
    assert.equal(summary.ssim, null);
    assert(scale("ratio", [70, 140]) >= 140);
    assert(scale("ratio", [20, 30]) >= 100);
    assert.equal(scale("within", [70]), 100);
    assert.equal(scale("ssim", [0.81, 0.99]), 1);
});

test("the release measurement covers every version, case, trial, quality and condition", async () => {
    const { default: data } = await import("./results/reference.json", { with: { type: "json" } });
    checkData(data);
    assert.equal(data.smoke, false);
    assert.equal(data.cases.length, 48);
    for (const group of groups) {
        assert.equal(data.cases.filter(c => c.group === group).length, 8);
        for (const q of qualities) {
            const rows = summarize(data, group, q);
            for (const id of engines) assert.equal(rows[id].failed, 0);
            assert(rows.keep.ratio <= 100);
            assert.equal(rows.kotsubu.changed, 0);
            if (q === 100) assert.equal(rows.kotsubu.lossless, 8);
        }
    }
    assert.throws(() => checkData({ ...data, rows: data.rows.slice(1) }));
    assert.throws(() => checkData({ ...data, rows: [data.rows[0], ...data.rows.slice(0, -1)] }));
    const fake = structuredClone(data);
    fake.rows[0].samples[0][0] = -1;
    assert.throws(() => checkData(fake));
});

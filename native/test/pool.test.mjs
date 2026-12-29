// Each job gets an answer, whatever happens to its thread. Otherwise, prove.sh would wait forever.
import assert from "node:assert/strict";
import { test as begin } from "node:test";
import { isMainThread } from "node:worker_threads";
import { answers } from "./pool.mjs";

// The threads load this file, too, and must not test anything.
const test = isMainThread ? begin : () => {};

/** What the threads of these tests do. The name of a job says how it ends. */
export async function work(job) {
    if (job === "throws") throw new Error("no memory");
    if (job === "exits") process.exit(7);
    if (job === "traps") new WebAssembly.Instance(new WebAssembly.Module(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 8, 1, 0, 10, 5, 1, 3, 0, 0, 11])));
    if (job === "loops") for (;;);
    return job;
}

async function all(jobs, broken, limit) {
    const found = Array(jobs.length);
    for await (const [number, answer] of answers(import.meta.url, jobs, null, broken, limit)) {
        assert(!(number in found), "a job has two answers");
        found[number] = answer;
    }
    return found;
}

// More of them than threads, so that others have to go on
const jobs = Array.from({ length: 12 }, (_, i) => [["throws", "exits", "traps"], ["right"]][i % 2]).flat();

test("a job whose thread ends has an answer, and the others go on", { timeout: 60_000 }, async () => {
    assert.deepEqual(await all(jobs, number => `broken ${jobs[number]}`), jobs.map(job => job === "right" ? job : `broken ${job}`));
});

test("the last job can end its thread, too", { timeout: 60_000 }, async () => {
    for (const job of ["throws", "exits", "traps"]) assert.deepEqual(await all([job], (_, error) => error instanceof Error), [true]);
});

test("without an answer for a broken job, everything ends", { timeout: 60_000 }, async () => {
    for (const job of ["throws", "exits"]) await assert.rejects(all(["right", job]));
});

test("a job that takes too long ends, too", { timeout: 60_000 }, async () => {
    assert.deepEqual(await all(["loops", "right"], (_, { message }) => message, 2), ["it took more than 2 s", "right"]);
});

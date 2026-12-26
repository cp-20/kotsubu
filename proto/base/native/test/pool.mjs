// Several threads at the same time. Each one has a z3 of its own.
import { availableParallelism } from "node:os";
import { Worker } from "node:worker_threads";

/** The answers of the function work() of a file for all jobs, in the order in which they are ready, with their numbers.
 * work() gets a job, and what is the same for all of them. The next jobs start with the first ones of the list. */
export async function* answers(file, jobs, shared) {
    const todo = [...jobs.entries()], ready = [], workers = [];
    let wake;
    const report = answer => {
        ready.push(answer);
        wake?.();
    };
    const count = Math.min(availableParallelism(), jobs.length);
    for (let i = 0; i < count; i++) {
        // Terms can be deep, and z3 calls itself for each part of them.
        const worker = new Worker(new URL("worker.mjs", import.meta.url), { workerData: { file, shared }, resourceLimits: { stackSizeMb: 64, maxOldGenerationSizeMb: 4096 } });
        worker.next = () => todo.length ? worker.postMessage(todo.shift()) : worker.terminate();
        worker.on("message", answer => {
            report(answer);
            worker.next();
        });
        worker.on("error", error => report({ error }));
        worker.next();
        workers.push(worker);
    }
    try {
        for (let left = jobs.length; left; left--) {
            if (!ready.length) await new Promise(done => wake = done);
            const { number, answer, error } = ready.shift();
            if (error) throw error;
            yield [number, answer];
        }
    } finally {
        await Promise.all(workers.map(worker => worker.terminate()));
    }
}

// Several threads at the same time. Each one has a z3 of its own.
import { availableParallelism } from "node:os";
import { Worker } from "node:worker_threads";

/** The answers of the function work() of a file for all jobs, in the order in which they are ready, with their numbers.
 * work() gets a job, and what is the same for all of them. The next jobs start with the first ones of the list. If a job breaks its
 * thread, broken() gives the answer instead, and another thread goes on with the next one. Without it, that ends everything.
 * A thread can also end without an error, because z3 ends the process when it has no memory left. Here, that is only the thread.
 * With a limit in seconds, a job that takes longer also breaks its thread. */
export async function* answers(file, jobs, shared, broken = null, limit = 0) {
    const todo = [...jobs.entries()], ready = [], workers = [];
    let wake, over = false;
    const report = answer => {
        ready.push(answer);
        wake?.();
    };
    const count = Math.min(availableParallelism(), jobs.length);
    const start = () => {
        let number = null, clock, late = false;
        // Terms can be deep, and z3 calls itself for each part of them.
        const worker = new Worker(new URL("worker.mjs", import.meta.url), { workerData: { file, shared }, resourceLimits: { stackSizeMb: 64, maxOldGenerationSizeMb: 4096 } });
        worker.next = () => {
            if (!todo.length) return worker.terminate();
            const job = todo.shift();
            [number] = job;
            worker.postMessage(job);
            if (limit) clock = setTimeout(() => {
                late = true;
                worker.terminate();
            }, 1000 * limit);
        };
        worker.on("message", answer => {
            clearTimeout(clock);
            if (late) return;
            number = null;
            report(answer);
            worker.next();
        });
        const lost = error => {
            clearTimeout(clock);
            if (number === null || over) return;
            report(broken ? { number, answer: broken(number, error) } : { error });
            number = null;
            if (broken && todo.length) start();
        };
        worker.on("error", lost);
        worker.on("exit", code => lost(new Error(late ? `it took more than ${limit} s` : `it ended with ${code}, and without an answer`)));
        worker.next();
        workers.push(worker);
    };
    for (let i = 0; i < count; i++) start();
    try {
        for (let left = jobs.length; left; left--) {
            if (!ready.length) await new Promise(done => wake = done);
            const { number, answer, error } = ready.shift();
            if (error) throw error;
            yield [number, answer];
        }
    } finally {
        over = true;
        await Promise.all(workers.map(worker => worker.terminate()));
    }
}

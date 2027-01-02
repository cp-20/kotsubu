// Node.js, Bun and Deno as a provider: threads do the work, because a conversion would stop all other requests
import { availableParallelism } from "node:os";
import { Worker } from "node:worker_threads";
import { clean } from "../../engine/clean.mjs";
import { Source } from "../../engine/input.mjs";
import { opening, stepsOf } from "../../engine/steps.mjs";
import all from "../../parts/node/all.mjs";
import { kept } from "../../serve/kept.mjs";
import { check } from "../../serve/known.mjs";
import { later, smallest } from "../../serve/later.mjs";
import { inLine } from "../../serve/line.mjs";
import { memory } from "../../serve/memory.mjs";
import { functions, team } from "../threads/team.mjs";
import { twice } from "../seconds.mjs";
import { folder } from "./folder.mjs";

/** How many bytes of sources may wait for their second conversion */
const MOST_LATER = 64 << 20;
/** How many bytes of sources may be in memory for each thread. That is enough for the next ones to be there when it's free. */
const MOST_READ = 16 << 20;
/** Large sources begin to become pictures while they come. */
const comes = opening(stepsOf(all));

// The threads don't keep the process alive when nobody waits for them. They need none of the options of the process: each of them would load what --import names, and
// with --input-type they wouldn't start at all.
function start({ message, gone }) {
    const worker = new Worker(new URL("./thread.mjs", import.meta.url), { execArgv: [] });
    worker.on("message", message).on("error", gone).on("exit", gone);
    return { send: (...all) => worker.postMessage(...all), hold: busy => busy ? worker.ref() : worker.unref(), end: () => worker.terminate() };
}

/** Each thread works on one picture at a time. What nobody waits for takes at most half of them, and only those that no visitor needs. */
export function visitors(count = Math.max(1, availableParallelism() - 1)) {
    let active = 0;
    const work = team(start, count, { visitors: () => active }), first = (input, { formats, ...options }) => input instanceof Source ? work.arriving({ options, formats }, input) : work({ input, options, formats });
    const second = (input, { formats, ...options }) => work({ input, options, formats }, { late: true }), { make, find, knows, improve } = later({ first, second, most: MOST_LATER });
    const once = kept(inLine(make, { most: count * MOST_READ, opens: comes })), alone = inLine((input, options) => second(input, smallest(options)));
    return twice({
        async first({ key, options, formats, open }) {
            active++;
            try {
                const before = find(key);
                if (before) return before;
                const { body, size, once: brief } = await open(), made = await once(key, body, { key, options: { ...options, formats }, improve: !brief }, size);
                return find(key) ?? made;
            } finally {
                active--;
                work.next();
            }
        },
        better: async (key, _, { options, formats, open }) => { if (knows(key)) return await improve(key); const { body, size } = await open(); return await alone(body, { ...options, formats }, size); },
        async alone({ options, formats, open }) { const { body, size } = await open(); return await alone(body, { ...options, formats }, size); },
    });
}

/** The same functions as in the other entry points, but the thread that calls them stays free. */
export const direct = functions(start, availableParallelism, 10_000, comes);

export function node(options = {}) {
    check(options, ["keep"]);
    const convert = visitors(), { keep } = options;
    return {
        async run(job) {
            if (job.task === "convert" && job.request) return await convert(job);
            const { body } = await job.open();
            if (job.task === "clean") { const data = await clean(body); return data ? { data } : null; }
            return await direct[job.task](body, job.options, job.formats);
        },
        cache: memory(),
        ...keep !== undefined && { keep: folder(keep) },
        // The process goes on.
        later() {},
    };
}

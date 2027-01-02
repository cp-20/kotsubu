// Node.js, Bun and Deno as a provider: threads do the work, because a conversion would stop all other requests
import { availableParallelism, totalmem } from "node:os";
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
import { packed, unpacked } from "./bytes.mjs";
import { folder } from "./folder.mjs";

/** How many bytes of sources may wait for their second conversion */
const MOST_LATER = 64 << 20;
/** How many bytes of sources may be in memory for each thread. That is enough for the next ones to be there when it's free. */
const MOST_READ = 16 << 20;
/** What a thread can need: 32 to 52 MB for most pictures, and up to 94 for photos of phones that become AVIF files with 2000 pixels. */
const EACH = 128 << 20;
/** What is left for everything else in the process, such as the sources that wait */
const OTHERS = 256 << 20;
/** Large sources begin to become pictures while they come. */
const comes = opening(stepsOf(all));

// The threads don't keep the process alive when nobody waits for them. They need none of the options of the process: each of them would load what --import names, and
// with --input-type they wouldn't start at all.
function start({ message, gone }) {
    const worker = new Worker(new URL("./thread.mjs", import.meta.url), { execArgv: [] });
    worker.on("message", answer => message(unpacked(answer))).on("error", gone).on("exit", gone);
    return { send: (work, moved) => worker.postMessage(packed(work, moved), moved), hold: busy => busy ? worker.ref() : worker.unref(), end: () => worker.terminate() };
}

/** How many threads there can be. `memory` is undefined if nobody can say whether there is a limit, and then there are only a few. */
export function threads(cpus = availableParallelism(), memory = allowed()) {
    return Math.max(1, Math.min(cpus - 1, Math.max(4, Math.floor(((memory ?? 0) - OTHERS) / EACH))));
}
function allowed() {
    // That of a container. It's 0 or a very large number if there is none.
    const limit = process.constrainedMemory?.();
    if (limit === undefined) return;
    // Deno may ask somebody for a permission, or refuse. Then only a limit counts.
    try { return Math.min(limit || Infinity, totalmem()); } catch { return limit || Infinity; }
}

/** Each thread works on one picture at a time. What nobody waits for takes at most half of them, and only those that no visitor needs. */
export function visitors(count = threads()) {
    let active = 0;
    const work = team(start, count, { visitors: () => active }), first = (input, { formats, ...options }) => input instanceof Source ? work.arriving({ options, formats }, input) : work({ input, options, formats });
    const second = (input, { formats, ...options }) => work({ input, options, formats }, { late: true }), { make, find, knows, improve } = later({ first, second, most: MOST_LATER });
    const once = kept(inLine(make, { most: count * MOST_READ, opens: comes })), alone = inLine((input, options) => second(input, smallest(options)));
    return twice({
        async first({ key, options, formats, open }) {
            active++;
            try {
                const better = async () => { if (knows(key)) return await improve(key); const { body, size } = await open(); return await alone(body, { ...options, formats }, size); };
                let made = find(key);
                if (!made) { const { body, size, once: brief } = await open(), file = await once(key, body, { key, options: { ...options, formats }, improve: !brief }, size); made = find(key) ?? file; }
                return { ...made, ...made.rough && { better } };
            } finally {
                active--;
                work.next();
            }
        },
        async alone({ options, formats, open }) { const { body, size } = await open(); return await alone(body, { ...options, formats }, size); },
    });
}

/** The same functions as in the other entry points, but the thread that calls them stays free. */
export const direct = functions(start, threads, 10_000, comes);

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

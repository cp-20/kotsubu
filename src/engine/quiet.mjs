const pause = ms => new Promise(done => setTimeout(done, ms));

/**
 * Work that can wait until nobody else needs the thread. Once it runs, it can't stop, so whoever comes meanwhile waits for it, but never for two of them. `visit` runs
 * the work for a visitor, and `spare` the other one: when there has been no visitor for `rest` ms, or never if that takes more than `patience` ms.
 *
 * Several objects of Cloudflare share one thread, and all of this. Each of them can end in the middle of its work, and then nobody takes it out again. So nothing
 * here waits for another object, and what is older than `gone` ms doesn't count.
 */
export function quiet({ rest, patience, gone = 30_000, step = 50 }) {
    const visitors = new Set();
    let last = -Infinity, running;
    function busy() {
        const now = Date.now();
        for (const one of visitors) if (now - one.since > gone) visitors.delete(one);
        return visitors.size > 0 || now - last < rest || running && now - running.since < gone;
    }
    // While something computes, the clock of a Worker stands still, and the timers of all others run out. They come right after it, before any new visitor.
    // So it only ends here after a timer of its own. By then, they have seen it and wait again.
    return {
        async visit(work) {
            const one = { since: Date.now() };
            visitors.add(one);
            try {
                return await work();
            } finally {
                pause(0).then(() => { visitors.delete(one); last = Date.now(); });
            }
        },
        async spare(work) {
            const until = Date.now() + patience;
            do { await pause(step); if (Date.now() > until) return; } while (busy());
            const one = running = { since: Date.now() };
            try {
                return await work();
            } finally {
                // New visitors come in this time.
                pause(step).then(() => { if (running === one) running = undefined; });
            }
        },
    };
}

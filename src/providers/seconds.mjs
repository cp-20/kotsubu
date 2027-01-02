// What all providers with second files have in common: which answers of theirs somebody asks for once more

/**
 * `first(job)` gives a result, with `unfinished` if there was no room to remember its source, and with a function `better` for the smaller one if there was. `alone(job)` gives the smallest
 * one of a picture that nobody remembers.
 */
export function twice({ first, alone }) {
    // By the function of a job that opens its source. Two visitors can ask for the same picture, and on Cloudflare, none of them can use what the other one has got.
    const open = new WeakMap();
    return async job => {
        if (job.hurry) {
            const { unfinished, better, ...made } = await first(job);
            if (better || unfinished) { open.set(job.open, { better }); made.rough = true; }
            return made;
        }
        const before = open.get(job.open);
        if (!before) return await alone(job);
        open.delete(job.open);
        return await before.better?.();
    };
}

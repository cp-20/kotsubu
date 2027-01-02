// What all providers with second files have in common: which answers of theirs somebody asks for once more

/**
 * `first(job)` gives a result, with `unfinished` if there was no room to remember its source, and with `rough` if there was. `better(key, where)` gives the smaller one of those, and `alone(job)`
 * the smallest one of a picture that nobody remembers.
 */
export function twice({ first, better, alone }) {
    const open = new Map();
    return async job => {
        if (job.hurry) {
            const { unfinished, where, ...made } = await first(job);
            if (made.rough || unfinished) { open.set(job.key, { unfinished, where }); made.rough = true; }
            // Somebody may never ask again.
            if (open.size > 1000) open.delete(open.keys().next().value);
            return made;
        }
        const before = open.get(job.key);
        if (!before) return await alone(job);
        open.delete(job.key);
        return before.unfinished ? undefined : await better(job.key, before.where, job);
    };
}

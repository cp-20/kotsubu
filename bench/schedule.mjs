export const engines = ["kotsubu", "keep", "v208", "v215"];
export const qualities = [90, 95, 100];
export const groups = ["jpeg", "photo-png", "graphics", "svg", "gif-short", "gif-long"];
export const seed = 0x51c0ffee;

export function shuffle(items, state) {
    const copy = items.slice();
    for (let i = copy.length - 1; i > 0; i--) {
        state = (Math.imul(1664525, state) + 1013904223) >>> 0;
        const j = (state * (i + 1) / 2 ** 32) | 0;
        [copy[i], copy[j]] = [copy[j], copy[i]];
    }
    return copy;
}

// All implementations see the same input before moving to the next.
// Across four rounds each occupies each slot exactly once per case.
// Reversing the starting square on odd trials varies the preceding job.
export function schedule(cases, trial, round) {
    const jobs = cases.flatMap(item => qualities.map(q => ({ item, q })));
    const order = shuffle(engines, seed + 313 * trial);
    if (trial % 2) order.reverse();
    return shuffle(jobs.map((job, i) => {
        const index = (i + round) % order.length;
        const sequence = [0, 1, 3, 2].map(offset => order[(index + offset) % order.length]);
        return { ...job, sequence };
    }), seed + 997 * trial + round);
}

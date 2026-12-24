// A logarithmic axis, and dots that make room for each other. The page and the picture in the READMEs use this.
export const logs = (low, high, from, to) => v => from + (Math.log(v) - Math.log(low)) / (Math.log(high) - Math.log(low)) * (to - from);

/** As many numbers for an axis as there is room for: 1, 2 and 5, only the powers of ten, or fewer of them.
    `at` is the axis, and `need` the least distance. */
export function ticks(low, high, at, need) {
    const powers = [-4, -3, -2, -1, 0, 1, 2, 3, 4, 5], inside = list => list.filter(v => v >= low * .999 && v <= high * 1.001);
    const sets = [powers.flatMap(n => [1, 2, 5].map(d => +(d + "e" + n))), ...[1, 2, 3].map(step => powers.filter(n => n % step === 0).map(n => +("1e" + n)))].map(inside);
    return sets.find(set => set.every((v, i) => !i || Math.abs(at(v) - at(set[i - 1])) >= need)) ?? sets.at(-1);
}

/** Dots at their values, moved up until they don't cover another one, or to both sides of the middle. */
export function swarm(items, position, radius, both) {
    const put = [];
    for (const [item, x] of items.map(item => [item, position(item)]).sort((a, b) => a[1] - b[1])) {
        const near = put.filter(d => x - d.x < 2 * radius), height = n => (both ? (n % 2 ? 1 : -1) * Math.ceil(n / 2) : n) * radius * .75;
        let n = 0;
        while (near.some(d => (x - d.x) ** 2 + (height(n) - d.h) ** 2 < (2 * radius - .5) ** 2)) n++;
        put.push({ item, x, h: height(n) });
    }
    return put;
}

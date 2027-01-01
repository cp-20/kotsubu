// Lines on flat places that the source doesn't have. An animation can keep what is on the screen if the change is small. Rests that
// form a line are easy to see on a flat place, although the mean error of a screen hardly says anything about them.

/** So many pixels in a row, column or diagonal count as a line. */
export const LENGTH = 12;

const lightOf = (data, channels) => Float32Array.from({ length: data.length / channels }, (_, i) => 0.2126 * data[channels * i] + 0.7152 * data[channels * i + 1] + 0.0722 * data[channels * i + 2]);

/** The strongest lines in a screen of w pixels across: how many levels their mean is from that of the pixels two rows or columns beside them, without what
 *  the source has there. Only pixels count whose 5 × 5 neighbors in the source are at most three levels apart. Both have RGB or RGBA. Returns the largest
 *  strength, its place, and how many pixels are on a line of at least `seen` levels. */
export function linesOf(shown, wanted, w, { channels = 4, seen = 5 } = {}) {
    const light = lightOf(wanted, channels), error = lightOf(shown, channels).map((x, i) => x - light[i]), h = light.length / w, isFlat = new Uint8Array(w * h);
    for (let y = 2; y < h - 2; y++) for (let x = 2; x < w - 2; x++) {
        let least = Infinity, most = -Infinity;
        for (let i = (y - 2) * w + x - 2; i < (y + 3) * w; i += w) for (let k = i; k < i + 5; k++) {
            least = Math.min(least, light[k]);
            most = Math.max(most, light[k]);
        }
        if (most - least <= 3) isFlat[y * w + x] = 1;
    }
    const found = { strength: 0, x: 0, y: 0, pixels: 0 };
    for (const [along, beside] of [[1, 2 * w], [w, 2], [w + 1, 2], [w - 1, 2]]) {
        const sums = new Float32Array(w * h), runs = new Int32Array(w * h);
        for (let i = 2 * w; i < w * (h - 2); i++) {
            if (!isFlat[i]) continue;
            const before = i - along, goesOn = isFlat[before];
            runs[i] = goesOn ? runs[before] + 1 : 1;
            sums[i] = (goesOn ? sums[before] : 0) + error[i] - (error[i - beside] + error[i + beside]) / 2;
            if (runs[i] < LENGTH) continue;
            const strength = Math.abs(sums[i] - (runs[i] > LENGTH ? sums[i - LENGTH * along] : 0)) / LENGTH;
            if (strength >= seen) found.pixels++;
            if (strength > found.strength) Object.assign(found, { strength, x: i % w, y: Math.floor(i / w) });
        }
    }
    return found;
}

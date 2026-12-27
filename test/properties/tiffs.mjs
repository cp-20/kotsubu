// TIFF files with samples of any meaning, from the writers of native/test/readers/. Each file knows the light that TIFF 6.0 gives to its samples.
import { closeLevels, extra, fadedPalette, fax, layout, lightness, oldLossless, opacity, palette, predicted, ranges, ycc, yccPlanes } from "../../native/test/readers/writers/tiff.mjs";

const clamp = v => Math.min(255, Math.max(0, v));

/** Planes of brightness and two colors for `across` × `down` pixels as light, for the usual weights and the full range */
function lightOf(planes, w, h, across, down) {
    const wide = w / across, tall = h / down;
    return Array.from({ length: w * h }, (_, i) => {
        const at = w * h + wide * Math.floor(i / w / down) + Math.floor(i % w / across), y = planes[i], cb = planes[at] - 128, cr = planes[at + wide * tall] - 128;
        return [y + 1.402 * cr, y - (0.114 * 1.772 * cb + 0.299 * 1.402 * cr) / 0.587, y + 1.772 * cb].map(clamp).concat(255);
    });
}

// Each takes random numbers, and gives { file, w, h, orientation, known } or a file `plain` with the same samples. Colors in `known` are multiplied by their alpha.
const makers = {
    layout, opacity(random) {
        const { one, often, some } = random, colors = one(["white", "black", "rgb", "inks", "lab", "lightness"]), bits = one({ lightness: [8], inks: [8, 16], lab: [8, 16] }[colors] ?? [8, 16, 32]), jpeg = bits === 8 && colors !== "inks" && often(20);
        const { straight, ...file } = opacity(random, colors, bits, often(75), !jpeg && often(50), jpeg ? 0 : some(2), jpeg);
        // The definition of L*a*b* leaves the light of a screen open.
        return colors === "lab" ? { ...file, known: undefined, plain: straight } : file;
    },
    fadedPalette: random => fadedPalette(random, random.one([4, 8]), random.often(50)),
    palette: random => palette(random, random.one([4, 8]), random.often(50), random.one([128, 255, 256, 65535])),
    lightness: random => lightness(random, ...random.one([[false, false, false], [false, false, true], [true, false, false], [true, true, false]])),
    ranges(random) {
        const { one, often } = random, ink = often(50), bits = one([8, 16]), jpeg = bits === 8 && often(30);
        return ranges(random, ink, bits, ink && bits === 16 ? one([null, false, true]) : often(50), jpeg, !jpeg && often(50));
    },
    closeLevels: random => closeLevels(random, ...random.one([[8, false], [16, false], [8, true]])),
    ycc(random) {
        const { one, often } = random, close = [[110, 75, 182], [155, 183, 71], [133, 73, 186], [124, 186, 65]];
        return ycc(random, one([[299, 587, 114], [212, 716, 72], [450, 100, 450], [2999, 5861, 1140], [2990, 5879, 1131]]), often(30), often(50), often(50) ? close : undefined);
    },
    yccPlanes(random) {
        const { one, often, between } = random, [across, down] = one([[2, 1], [2, 2], [4, 1], [4, 2], [4, 4]]), { planes, ...file } = yccPlanes(random, across, down, often(50), often(50), between(1, 8));
        return { ...file, known: lightOf(planes, file.w, file.h, across, down) };
    },
    fax: random => fax(random, random.one([1, 2, 4]), random.often(50), random.between(1, 8)),
    oldLossless(random) {
        const { one, often, between } = random, tiled = often(40);
        return oldLossless(random, one([1, 3]), between(1, 7), often(50) ? 0 : between(1, 7), !tiled && often(50), tiled);
    },
    predicted: random => predicted(random, random.one([1, 2, 4]), random.often(50)),
    extra: random => { const colors = random.between(1, 3); return extra(random, colors, random.often(50), colors === 3 ? random.one([4, 8]) : 8, random.between(1, 8), random.some(3)); },
};
export const tiffKinds = Object.keys(makers);
export const tiffOf = (kind, random) => makers[kind](random);

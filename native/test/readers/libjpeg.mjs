// libjpeg-turbo for the comparisons. run.sh builds it with the functions in libjpeg.c.
import library from "../../../build/readers/libjpeg.mjs";

const module = await library();
const spaces = { gray: 1, rgb: 2, ycc: 3, cmyk: 4, ycck: 5 };

// Do something with the places of these bytes in the memory of the module.
function placed(lists, run) {
    const places = lists.map(list => {
        const at = module._malloc(list.length || 1);
        module.HEAPU8.set(list, at);
        return at;
    });
    const found = run(...places);
    places.forEach(at => module._free(at));
    return found;
}

// The headers and the levels of a file, or { error }. libjpeg.c describes them.
export const levels = file => placed([file], at => {
    const text = module._levels_of(at, file.length), found = JSON.parse(module.UTF8ToString(text));
    module._free(text);
    return found;
});

// `size` samples of a file, with all components of a pixel next to each other, or null
export const samples = (file, size) => placed([file], at => {
    const found = module._samples_of(at, file.length);
    if (!found) return null;
    const list = module.HEAP16.slice(found >> 1, (found >> 1) + size);
    module._free(found);
    return list;
});

// A file with these samples, which have `count` components. The factors are pairs for each of them. Scans are those of
// writers/jpeg.mjs.
export function encoded({ w, h, count, samples }, { bits = 8, space, quality, factors, restart = 0, optimize = false, arithmetic = false, scans = [] }) {
    const script = scans.flatMap(({ parts, first, last, high, low }) => [parts.length, ...Array.from({ length: 4 }, (_, i) => parts[i] ?? 0), first, last, high, low]);
    return placed([Buffer.from(Uint16Array.from(samples).buffer), factors.flat(), script], (from, sizes, list) => {
        const at = module._file_of(from, w, h, count, bits, spaces[space], quality, sizes, restart, arithmetic ? 2 : +optimize, list, scans.length);
        if (!at) throw new Error("libjpeg doesn't like these settings.");
        const file = Buffer.from(module.HEAPU8.subarray(at + 4, at + 4 + module.HEAP32[at >> 2]));
        module._free(at);
        return file;
    });
}

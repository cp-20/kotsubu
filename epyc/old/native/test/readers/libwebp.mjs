// libwebp for the comparisons. run.sh builds it with the functions in libwebp.c.
import library from "../../../build/readers/libwebp.mjs";

const module = await library();

// Give these bytes and numbers to a function. It returns a picture, or null.
function ask(run, input, ...numbers) {
    const at = module._malloc(input.length);
    module.HEAPU8.set(input, at);
    const found = run(at, ...numbers);
    module._free(at);
    if (!found) return null;
    const [w, h, size] = module.HEAP32.subarray(found >> 2), bytes = Buffer.from(module.HEAPU8.subarray(found + 12, found + 12 + size));
    module._free(found);
    return { w, h, bytes };
}

// The pixels of a file as RGBA, or null
export function decoded(file) {
    const picture = ask(module._pixels_of, file, file.length);
    return picture && { w: picture.w, h: picture.h, pixels: picture.bytes };
}

// The planes of a lossy file in the order Y, U and V, or null
export const planes = file => ask(module._planes_of, file, file.length)?.bytes ?? null;

// A lossy file from RGB pixels, with these settings of WebPConfig
export function encoded({ w, h, rgb }, { quality, method, segments, sns, strength, sharpness, strong, auto, partitions, memory, preprocessing, limit, passes }) {
    const file = ask(module._file_of, rgb, w, h, quality, method, segments, sns, strength, sharpness, strong, auto, partitions, memory, preprocessing, limit, passes);
    if (!file) throw new Error("libwebp doesn't like these settings.");
    return file.bytes;
}

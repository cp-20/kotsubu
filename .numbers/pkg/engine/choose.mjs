import { replaces } from "./geometry.mjs";

// The smaller one of two files. The offer has no data if a conversion failed.
export function choose(current, offer) {
    return replaces(current.data.byteLength, offer?.data.byteLength ?? 0) ? offer : current;
}

import { createHash } from "node:crypto";

/** For --show-properties, keep every header. Conditions can fill more
 * than one JS string. When looking for a planted mistake keep the two
 * lines identifying the assertion and use a digest only to distinguish
 * otherwise identical reports from CBMC. When splitting a proof all
 * we need are the names. */
export function properties(keep, namesOnly) {
    let first = true, indented = false, row = 0, prefix = "", hash;
    function add(chunk) {
        for (let start = 0; start < chunk.length;) {
            if (first) indented = chunk[start] === 32;
            const end = chunk.indexOf(10, start);
            first = end >= 0;
            const next = first ? end + 1 : chunk.length;
            if (!indented) {
                keep(Buffer.from(chunk.subarray(start, next)));
                if (prefix.length < 9) prefix += chunk.toString("ascii", start, Math.min(next, start + 9 - prefix.length));
            } else if (!namesOnly) {
                if (row === 3) {
                    hash ??= createHash("sha256");
                    hash.update(chunk.subarray(start, first ? end : next));
                    if (first) keep(Buffer.from(hash.digest("hex") + "\n"));
                } else keep(Buffer.from(chunk.subarray(start, next)));
            }
            if (first) {
                row = prefix === "Property " ? 1 : indented && row > 0 && row < 3 ? row + 1 : 0;
                prefix = "";
                hash = null;
            }
            start = next;
        }
    }
    return { add, finish() { if (!first) add(Buffer.from("\n")); } };
}

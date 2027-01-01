// Damaged files between 8 and 32 MiB, for the limits that ordinary examples never reach: false sizes, lost ends and wrong bytes.
//     node test/properties/above.mjs [--dist FOLDER] [--seconds 60] [--seed 1]
// A conversion may fail with a status, but it may not stop the module, and the next ordinary picture has to be right. With a module of SANITIZE=1
// (native/compact.sh), it stops at any wrong access.
import { parseArgs } from "node:util";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { flat, flatJpeg } from "../inputs.mjs";
import { kinds, MiB, png, setSide, sides, small } from "../large-files.mjs";
import { engineOf } from "./engine.mjs";

const { values } = parseArgs({ options: { dist: { type: "string" }, seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" } } });
const engine = await engineOf(values.dist), makers = { ...Object.fromEntries(Object.entries(kinds).filter(([kind]) => kind !== "avif").map(([kind, [, make]]) => [kind, make])), ...small };
const other = png(90, 70, true), right = Buffer.from(engine.convert(other, { width: 50 }).data), end = Date.now() + 1000 * values.seconds, seen = {};
// Small files with many pixels or long sides
const larges = ["png", "interlaced", "webp", "tiff", "tiffFax", "tiffJpeg", "tiffWebp", "gif"].map(kind => `large ${kind}`);
for (let i = 0; Date.now() < end; i++) {
    const { one, often, between } = ownChance(+values.seed, i), kind = one([...Object.keys(makers), ...Object.keys(makers), ...larges, "flat jpeg", "flat jpeg"]), size = between(1, 33) * MiB - between(0, 999), what = [kind, size];
    let file;
    if (kind === "flat jpeg") {
        // Small files that have all of these pixels
        const side = () => one([between(1, 400), between(8000, 8300), between(1, 16384), 16384]), w = side(), h = side(), form = { progressive: often(40), alone: often(30), lossless: often(5), sampling: one([[[2, 2], [1, 1], [1, 1]], [[1, 1], [1, 1], [1, 1]], [[1, 1]], [[2, 1], [1, 1], [1, 1]], [[1, 2], [1, 1], [1, 1]], [[4, 1], [1, 1], [1, 1]], [[1, 1], [2, 2], [1, 2]], [[2, 2], [1, 1], [1, 1], [2, 2]]]) };
        what.push(w, h, JSON.stringify(form));
        file = flatJpeg(w, h, form);
    } else if (kind.startsWith("large ")) {
        const side = () => one([between(1, 400), between(1, 400), between(8180, 8200), between(1, 16384), between(16360, 16390)]), h = side(), w = Math.min(side(), Math.ceil(60000000 / h));
        what.push(w, h);
        file = flat[kind.slice(6)](w, h);
    } else file = makers[kind](size);
    const own = what.length;
    if (often(60) && sides[kind]) for (const place of sides[kind](file)) if (often(70)) { const value = one([0, 1, 4096, 8191, 8192, 8193, 12240, 16320, 16384, 32768, 65535, between(1, 65535)]); setSide(file, place, value); what.push(`side ${value}`); }
    // Most of the structure is at the beginning and at the end.
    for (let n = often(50) ? between(1, 12) : 0; n; n--) { const at = one([between(0, 900), between(0, file.length - 1), file.length - 1 - between(0, 900)]), value = one([0, 1, 127, 128, 255, between(0, 255)]); file[at] = value; what.push(`${at} = ${value}`); }
    if (often(40)) { file = file.subarray(0, between(1, file.length)); what.push(`cut to ${file.length}`); }
    let status = "fine";
    const options = { width: one([0, 1, 300, 1200]), height: one([0, 0, 200]), format: one(["webp", "png", "jpeg"]), quality: one([50, 90, 100]), careful: one([0, 0, 1]) };
    try { engine.convert(file, options); } catch (error) {
        status = /^status \d+$/.exec(error.message)?.[0];
        if (!status) { console.log(`seed ${values.seed}, example ${i}: ${error.message}\n${what.join(", ")} ${JSON.stringify(options)}`); process.exit(1); }
    }
    if (what.length === own && status === "status 422") { console.log(`seed ${values.seed}, example ${i}: a good file is refused\n${what.join(", ")} ${JSON.stringify(options)}`); process.exit(1); }
    seen[`${kind}: ${status}`] = (seen[`${kind}: ${status}`] ?? 0) + 1;
    if (!right.equals(engine.convert(other, { width: 50 }).data)) { console.log(`seed ${values.seed}, example ${i}: the next picture is another one\n${what.join(", ")} ${JSON.stringify(options)}`); process.exit(1); }
}
console.log(Object.entries(seen).sort().map(([name, count]) => `${name}: ${count}`).join("\n"));

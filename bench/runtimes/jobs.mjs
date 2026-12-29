// node bench/runtimes/jobs.mjs FOLDER [--smoke | --every=N]: what each host converts. A line of jobs.txt: name, file, 1 for SVG, width, height, quality, format (0 WebP, 1 PNG, 2 JPEG)
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { scope, present } from "../pictures.mjs";
import { identify, jpegStart } from "../../src/engine/policy.mjs";

const folder = resolve(process.argv[2]), large = { bytes: 0 }, { there } = present(scope().chosen.filter(p => p.kind !== "avif")), lines = [], seen = {};
mkdirSync(folder, { recursive: true });
for (const [i, p] of there.entries()) {
    const file = readFileSync(p.path), kind = identify(file), path = join(folder, `${i}.${kind}`), n = seen[p.group] = (seen[p.group] ?? 0) + 1;
    writeFileSync(path, kind === "jpeg" ? file.subarray(Math.max(0, jpegStart(file))) : file);
    const add = (side, format) => lines.push([`${p.id} ${side} ${["webp", "png", "jpeg"][format]}`, path, kind === "svg" ? 1 : 0, side, side, 80, format].join("\t"));
    add(360, 0), add(1000, 0);
    if (["large", "phone"].includes(p.group) && kind === "jpeg" && file.length > large.bytes) large.bytes = file.length, large.line = lines.at(-1);
    // The other formats for a few of each kind. JPEG files can't hold an animation.
    if (n <= 3) { add(360, 1); if (!["recordings", "small"].includes(p.group)) add(360, 2); }
}
writeFileSync(join(folder, "jobs.txt"), lines.join("\n") + "\n");
// For the memory: the largest file of a photo
writeFileSync(join(folder, "memory.txt"), large.line + "\n");
console.log(`${there.length} pictures, ${lines.length} conversions`);

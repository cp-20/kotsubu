// Are the files of a new build larger than those of an old one? A writer can make bad choices that keep every pixel, so only this shows them.
//     node test/properties/sizes.mjs OLD NEW [--part 0/40] [--most 1] [--options '{"format":"png"}'] [--pictures 2000]
// OLD and NEW are copies of dist/. Each animation of turns.mjs in this part, and so many pictures, may be `most` percent larger, but at least 64 bytes.
import { parseArgs } from "node:util";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { engineOf } from "./engine.mjs";
import { fileOf } from "./files.mjs";
import { picture } from "./pictures.mjs";
import { turns } from "./turns.mjs";

const { values, positionals: [old, now] } = parseArgs({ allowPositionals: true, options: { part: { type: "string", default: "0/40" }, most: { type: "string", default: "1" }, options: { type: "string" }, pictures: { type: "string", default: "2000" } } });
if (!old || !now) throw new Error("two builds are needed: OLD NEW");
const [before, after] = await Promise.all([old, now].map(engineOf)), [lane, lanes] = values.part.split("/").map(Number), most = 1 + values.most / 100;
const settings = values.options ? [JSON.parse(values.options)] : [{ format: "png" }, { quality: 100 }, { quality: 80 }], larger = [], sums = settings.map(() => [0, 0, 0]);
function compare(name, file) {
    settings.forEach((options, i) => {
        const [a, b] = [before, after].map(engine => engine.convert(file, options).data.length);
        sums[i][0] += a, sums[i][1] += b, sums[i][2]++;
        if (b > a * most && b > a + 64) larger.push([b / a, `${name} with ${JSON.stringify(options)}: ${b} instead of ${a} bytes`]);
    });
}
for (const { a, b, g, la, lb, w, h, gif } of turns(lane, lanes)) compare(`${a}/${b} on ${g}, ${la} and ${lb} frames, ${w} × ${h}`, gif);
for (let i = 0; i < values.pictures; i++) {
    const random = ownChance(lane + 1, i), one = picture(random, { most: 12000 });
    compare(`picture ${i} of part ${lane}, ${one.w} × ${one.h}`, fileOf({ w: one.w, h: one.h, frames: [{ x: 0, y: 0, ...one }] }, { kind: "png" }, before));
}
larger.sort(([a], [b]) => b - a).slice(0, 12).forEach(([times, text]) => console.log(`+${(100 * times - 100).toFixed(1)} %: ${text}`));
sums.forEach(([a, b, n], i) => console.log(`${JSON.stringify(settings[i])}: ${n} files with ${b} instead of ${a} bytes (${(100 * b / a - 100).toFixed(2)} %)`));
console.log(`${larger.length} files are more than ${values.most} % larger`);
process.exitCode = larger.length ? 1 : 0;

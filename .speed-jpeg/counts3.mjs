// For each picture with lanes: what a block takes. node counts3.mjs PACKAGE ID...
import { readFileSync, existsSync } from "node:fs"; const [pack, ...ids] = process.argv.slice(2), folder = process.cwd() + "/bench/local/pictures/", m = await import(pack + "/node.mjs"); await m.warmUp?.();
for (const id of ids) { const c = [0, 0, 0, 0, 0]; let scale = -1, calls = 0; globalThis.lanesSeen = (s, ...v) => { scale = s; calls++; v.forEach((x, i) => c[i] += x >>> 0); };
    await m.convert(readFileSync(folder + id + ".jpg"), { format: "webp", quality: 80, width: 360 }); const b = c[4];
    console.log(`${id}: scale ${scale}, ${calls} calls, ${b} blocks; for each: rounds ${(c[0] / b).toFixed(2)}, stops ${(c[1] / b).toFixed(3)}, odd ${(c[2] / b).toFixed(2)}, bits ${(c[3] / b).toFixed(0)}`); }
process.exit(0);

// node smooth.mjs GROUP N: the pictures of a group with the most blocks that change slowly (skies, skin), and the calmest part of 120 x 90 in each
import { readFileSync } from "node:fs"; import { createRequire } from "node:module"; import { resolve } from "node:path"; const sharp = createRequire(import.meta.url)("sharp"), repo = resolve(import.meta.dirname, "../..");
const [group, n] = process.argv.slice(2), out = [];
for (const p of JSON.parse(readFileSync(repo + "/bench/pictures.json")).filter(p => p.id.startsWith(group + "/"))) {
    const { data, info: { width: w, height: h } } = await sharp(`${process.env.HOME}/kotsubu-lab/bench-pictures/${p.id}.jpg`).rotate().resize({ width: 360, withoutEnlargement: true }).greyscale().raw().toBuffer({ resolveWithObject: true });
    const soft = []; for (let y = 0; y + 8 <= h; y += 8) for (let x = 0; x + 8 <= w; x += 8) { let lo = 255, hi = 0; for (let j = 0; j < 8; j++) for (let i = 0; i < 8; i++) { const v = data[(y + j) * w + x + i]; lo = Math.min(lo, v); hi = Math.max(hi, v); } if (hi - lo >= 2 && hi - lo <= 8 && lo > 30) soft.push([x, y]); }
    let best = [0, 0, 0]; for (let y = 0; y + 90 <= h; y += 16) for (let x = 0; x + 120 <= w; x += 16) { const c = soft.filter(([a, b]) => a >= x && a < x + 120 && b >= y && b < y + 90).length; if (c > best[0]) best = [c, x, y]; }
    out.push([soft.length / (w * h / 64), `${p.id}:${best[1]},${best[2]},120,90`]);
}
console.log(out.sort((a, b) => b[0] - a[0]).slice(0, +n).map(o => o[1]).join(" "));

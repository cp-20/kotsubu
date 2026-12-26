// node rig/real.mjs PACKAGE WIDTH PART PARTS OUT: the pixels that Kotsubu itself makes of the public pictures, without losses, as raw BGRA
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from "node:fs"; import { resolve } from "node:path"; import { createRequire } from "node:module";
const [pack, width, part, parts, out] = process.argv.slice(2), sharp = createRequire(process.cwd() + "/")("sharp"), { convert } = await import(resolve(pack, "dist/node.mjs")); sharp.concurrency(1); sharp.cache(false);
const where = process.env.PICTURES, rows = []; mkdirSync(out, { recursive: true });
const files = ["photos", "large", "screens", "drawings"].flatMap(g => readdirSync(`${where}/${g}`).sort().map(f => [g, f])).filter((_, i) => i % parts === +part);
for (const [g, f] of files) try {
    const r = await convert(readFileSync(`${where}/${g}/${f}`), { format: "webp", width: +width, height: 8192, quality: 100 });
    const { data, info: { width: w, height: h } } = await sharp(Buffer.from(r.data)).ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    for (let k = 0; k < data.length; k += 4) { if (!data[k + 3]) data.fill(0, k, k + 4); const t = data[k]; data[k] = data[k + 2]; data[k + 2] = t; }
    const p = new Uint32Array(data.buffer, data.byteOffset, w * h), colors = new Set(p), id = g + "-" + f.replace(/\..*/, "");
    writeFileSync(`${out}/${id}`, data); rows.push([id, g, w, h, colors.size, r.data.length, r.data.length].join(" "));
} catch (e) { console.log(f, String(e).slice(0, 100)); }
writeFileSync(`${out}/list-${part}.txt`, rows.join("\n") + "\n");

import { readFileSync } from "node:fs"; import { resolve } from "node:path"; import { createRequire } from "node:module"; import { tokens, text } from "./tokens.mjs";
const lab = process.env.HOME + "/kotsubu-lab", sharp = createRequire(process.cwd() + "/package.json")("sharp"), { convert } = await import(resolve(process.argv[2], "node.mjs")), m = await (await import(resolve("../work/why.mjs"))).default();
const show = async (name, w, h, rgba) => {
    const bgra = Buffer.from(rgba); for (let k = 0; k < bgra.length; k += 4) { bgra[k] = rgba[k + 2]; bgra[k + 2] = rgba[k]; if (!rgba[k + 3]) bgra.writeUInt32LE(0, k); }
    const p = m._malloc(bgra.length + 16); m.HEAPU8.set(bgra, p); const at = m._why(p, w, h) >> 2, n = [...new Uint32Array(m.HEAPU8.buffer).subarray(at, at + 20)];
    console.log(`\n${name} ${w}×${h}: kind ${n[0]}, way ${["groups", "each row", "none"][n[1]] ?? n[1]}, rate ${n[2]}, trial ${n[3]}:${n[4]}\n  measured: palette patient ${n[5]} plain ${n[6]} | direct kind ${n[12]}: none patient ${n[7]} plain ${n[8]}, groups ${n[9]}, each patient ${n[10]} plain ${n[11]}`);
    const file = Buffer.from(m.HEAPU8.slice(m._flat(), m._flat() + n[13])); console.log("  ours  ", text(tokens(file)));
    for (const [k, o] of [["sharp palette", { palette: true, colours: 256, effort: 10, compressionLevel: 9, dither: 0 }], ["sharp, no filter", { compressionLevel: 9, adaptiveFiltering: false }], ["sharp, filters", { compressionLevel: 9, adaptiveFiltering: true }]]) console.log("  " + k, text(tokens(await sharp(rgba, { raw: { width: w, height: h, channels: 4 } }).png(o).toBuffer())));
    m._free(p);
};
for (const [id, width] of [["drawings/107.svg", 1000], ["screens/051.png", 128], ["large/029.jpg", 1000], ["drawings/025.svg", 360], ["screens/066.png", 360]]) { const r = await convert(readFileSync(`${lab}/bench-pictures/${id}`), { format: "png", width }), { data, info } = await sharp(Buffer.from(r.data)).ensureAlpha().raw().toBuffer({ resolveWithObject: true }); console.log(`${id}: package ${r.data.length}`); await show(id, info.width, info.height, data); }
for (const [w, h] of [[333, 257], [320, 240], [200, 160]]) { const d = Buffer.alloc(4 * w * h); for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { const i = Math.floor((x / w + y / h) * 32) % 32; d.set([i, (17 * i + 39) & 255, (29 * i + 155) & 255, 255], 4 * (y * w + x)); } await show("32 colors", w, h, d); }
process.exit(0);

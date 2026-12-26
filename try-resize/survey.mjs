// How much of the work for columns is new: node survey.mjs GROUP
import sharp from "sharp"; import { pictures, folder } from "../bench/pictures.mjs";
const g = process.argv[2], W = 360, tot = {}; let list = [];
for (const p of pictures.filter(p => p.group === g)) {
    const { data, info: { width: w, height: h } } = await sharp(folder + p.file).ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    if (w <= W && h <= W) continue;
    const [ow, oh] = h * W <= W * w ? [W, Math.max(1, Math.floor(h * W / w))] : [Math.max(1, Math.floor(w * W / h)), W];
    const side = (a, b) => { const m = Math.min(11, Math.max(1, Math.floor(a / (2 * b)))); return m - (a & ~m & 1); };
    let bw = side(w, ow), bh = side(h, oh); if (bw < 2 || bh < 2) bw = bh = 1;
    const px = new Uint32Array(data.buffer, data.byteOffset, w * h), step = w / ow, s = Math.max(1, step), rows = Math.floor(h / bh), r = { id: p.id, w, h, ow, bw };
    const eq = new Uint32Array(w + 1), hq = new Uint32Array(w + 1);
    let whole = 0; const fresh = { 16: 0, 8: 0, 4: 0, 2: 0 }, flat = { 16: 0, 4: 0 }; let sameLine = 0, changed = 0, runs = 0;
    for (let y = 0; y < rows; y++) {
        // Rows of blocks: equal if all their source rows are (sums could be equal in more cases)
        let any = 0, open = 0;
        for (let x = 0; x < w; x++) {
            let e = y > 0, f = x > 0;
            for (let k = 0; e && k < bh; k++) if (px[(y * bh + k) * w + x] !== px[((y - 1) * bh + k) * w + x]) e = false;
            for (let k = 0; f && k < bh; k++) if (px[(y * bh + k) * w + x] !== px[(y * bh + k) * w + x - 1]) f = false;
            eq[x + 1] = eq[x] + !e; hq[x + 1] = hq[x] + !f; any |= !e; if (!e) { changed++; if (!open) runs++; } open = !e;
        }
        if (!any) { whole++; continue; }
        for (const n of [16, 8, 4, 2]) for (let i = 0; i < ow; i += n) {
            const a = Math.max(0, Math.floor((i + .5) * step - 3 * s)), b = Math.min(w, Math.ceil((Math.min(i + n, ow) - .5) * step + 3 * s)), k = Math.min(n, ow - i);
            if (eq[b] - eq[a]) { fresh[n] += k; if (n in flat && hq[b] - hq[a + 1] === 0) flat[n] += k; }
        }
    }
    r.lines = rows; r.whole = +(whole / rows).toFixed(3); for (const n in fresh) r["f" + n] = +(fresh[n] / rows / ow).toFixed(3); r.flat16 = +(flat[16] / rows / ow).toFixed(3); r.flat4 = +(flat[4] / rows / ow).toFixed(3); r.chg = +(changed / rows / w).toFixed(3); r.run = +(changed / (runs || 1)).toFixed(1);
    list.push(r); const c = rows * w / bw, k = bw > 1 ? "blocks" : "pixels"; for (const kk of [k, "all"]) { const t = tot[kk] ??= { c: 0, whole: 0, f16: 0, f8: 0, f4: 0, f2: 0, flat16: 0, flat4: 0, chg: 0 }; t.c += c; for (const n in t) if (n !== "c") t[n] += c * r[n]; }
}
for (const k in tot) { const t = tot[k]; console.log(k, Object.entries(t).map(([n, v]) => n === "c" ? `samples ${(v / 1e6).toFixed(1)}M` : `${n} ${(100 * v / t.c).toFixed(1)}%`).join(" ")); }
list.sort((a, b) => b.w * b.lines / b.bw - a.w * a.lines / a.bw); for (const r of list.slice(0, 22)) console.log(JSON.stringify(r));

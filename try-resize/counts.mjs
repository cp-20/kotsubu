// The least number of products, loads and stores (16 bytes each) for a reduction, next to those of the code. Opaque pixels, no repeated rows.
// Unit: per 16 source pixels.
const side = (a, b) => { const m = Math.min(11, Math.max(1, Math.floor(a / (2 * b)))); return m - (a & ~m & 1); };
const taps = (from, to, even) => { const s = from / to, S = Math.max(1, s); let most = 0, sum = 0;
    for (let i = 0; i < to; i++) { const c = (i + .5) * s - .5, a = Math.max(0, Math.ceil(c - 3 * S)), b = Math.min(from, Math.floor(c + 3 * S) + 1); sum += b - a; most = Math.max(most, b - (even ? a & ~1 : a)); }
    return { mean: sum / to, pairs: Math.ceil(most / 2) }; };
export function lanczos(w, h, ow, oh) {
    let bw = side(w, ow), bh = side(h, oh); if (bw < 2 || bh < 2) bw = bh = 1;
    const W = Math.ceil(w / bw), H = Math.ceil(h / bh), x = taps(W, ow, 1), y = taps(H, oh, 0), unit = 16 / (w * h), r = {};
    const put = (n, products, loads, stores) => r[n] = [products, loads, stores].map(v => +(v * unit).toFixed(1));
    // Each weight that isn't zero for three channels, eight products at a time; each source byte loaded once, and nothing stored but the result
    put("least", 3 * (x.mean * ow * H + y.mean * ow * oh) / 8, w * h / 4, ow * oh / 4);
    const step = bh > 1 && bw > 1 ? { loads: w * h / 4 + W / 2 * h / 2, stores: W / 2 * h / 2 } : { loads: w * h / 4, stores: w * h / 2 };
    put("today", x.pairs * ow * H + 4 * y.pairs * ow / 4 * oh, step.loads + 1.5 * x.pairs * ow * H + 5 * y.pairs * ow / 4 * oh, step.stores + ow / 2 * H + ow / 4 * oh);
    const g = y.mean / 4 + .75, pack = bw > 1 ? { loads: step.loads + W / 2 * H, stores: step.stores + 1.5 * W / 2 * H * .5 * 2 / 2 } : { loads: w * h / 4, stores: 3 * w * h / 16 };
    put("strips", .75 * x.pairs * ow * H + 6 * g * ow / 4 * oh, pack.loads + x.pairs * ow * H + 7 * g * ow / 4 * oh, pack.stores + 1.5 * ow * H / 4 + ow / 4 * oh);
    return { block: `${bw}x${bh}`, pairs: `${x.pairs}, ${y.pairs}`, ...r };
}
export function area(w, h, ow, oh) {
    const sx = w / ow, sy = h / oh, unit = 16 / (w * h), r = {}, put = (n, products, loads, stores) => r[n] = [products, loads, stores].map(v => +(v * unit).toFixed(1));
    // Rows that lie across the edge of two new ones, and columns: only these need products, and one for each finished sum
    const cut = (n, m) => { let c = 0; for (let i = 1; i < m; i++) if (i * n % m) c++; return c; };
    let pairs = 0, rows = 0; for (let i = 0; i < ow; i++) { const a = Math.floor(i * w / ow), b = Math.ceil((i + 1) * w / ow); pairs = Math.max(pairs, Math.ceil((b - a) / 2)); }
    for (let i = 0; i < oh; i++) rows += Math.ceil((i + 1) * h / oh) - Math.floor(i * h / oh);
    put("least", 3 * (2 * cut(h, oh) * w + 2 * cut(w, ow) * oh) / 8, w * h / 4, ow * oh / 4);
    const groups = Math.ceil(rows / oh / 4);
    put("today", 2 * w / 4 * rows + pairs * ow * oh, w / 4 * rows + 2 * (groups - 1) * w / 4 * oh + 2 * pairs * ow * oh, 2 * groups * w / 4 * oh + ow * oh / 4);
    put("dots", w / 4 * rows + pairs * ow * oh, w / 4 * rows + 2 * pairs * ow * oh, 2 * w / 4 * oh + ow * oh / 4);
    return { pairs, rows: +(rows / oh).toFixed(2), ...r };
}
if (import.meta.main) for (const f of [lanczos, area]) { console.log("\n" + f.name + " (products, loads, stores for 16 source pixels)"); for (const s of [2, 8 / 3, 3, 3.5, 4, 5, 16 / 3, 6, 8]) console.log(String(s.toFixed(2)).padEnd(5), JSON.stringify(f(Math.round(360 * s), Math.round(240 * s), 360, 240))); }

// Pictures where many pixels are neither opaque nor invisible: shadows, glows, smooth edges, and areas that one can see through
const clamp = v => v < 0 ? 0 : v > 255 ? 255 : Math.round(v);

/** Shapes of one or two colors on nothing. Each has a soft edge of some pixels, and maybe a shadow below it. */
export function softPicture({ some, one, often, between }, w, h) {
    const color = () => one([[0, 0, 0], [0, 0, 0], [255, 255, 255], [128, 128, 128], [some(256), some(256), some(256)]]), shapes = Array.from({ length: between(1, 5) }, () => {
        const wide = between(1, Math.max(2, w)), high = between(1, Math.max(2, h));
        return { round: often(50), x: some(w), y: some(h), wide, high, edge: one([0.7, 1, 1, 2, 5, 12, 40]), most: one([255, 255, 200, 128, 60, 20, 3]), color: color(), other: color(), slope: one([0, 0, 1 / w, 1 / h]) };
    }), noise = one([0, 0, 0, 1, 4]), pixels = new Uint32Array(w * h);
    if (often(60)) { const s = shapes.at(-1); shapes.unshift({ ...s, x: s.x + some(4), y: s.y + some(6), edge: between(4, 24), most: between(20, 160), color: [0, 0, 0], other: [0, 0, 0] }); }
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        let all = [0, 0, 0], seen = 0;
        for (const s of shapes) {
            const dx = Math.abs(x + 0.3 - s.x), dy = Math.abs(y + 0.3 - s.y), far = s.round ? (Math.hypot(dx / s.wide, dy / s.high) * 2 - 1) * Math.min(s.wide, s.high) / 2 : Math.max(dx - s.wide / 2, dy - s.high / 2);
            const a = Math.max(0, Math.min(1, 0.5 - far / s.edge)) * s.most / 255, part = Math.min(1, x * s.slope);
            all = all.map((v, k) => v * (1 - a) + a * (s.color[k] * (1 - part) + s.other[k] * part)), seen = seen * (1 - a) + a;
        }
        const alpha = clamp(255 * seen), [r, g, b] = alpha ? all.map(v => clamp(v / seen + (noise && some(2 * noise + 1) - noise))) : [0, 0, 0];
        pixels[y * w + x] = (r | g << 8 | b << 16 | alpha << 24) >>> 0;
    }
    return { w, h, pixels };
}

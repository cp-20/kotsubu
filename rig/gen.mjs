import { writeFileSync, mkdirSync } from "node:fs"; const out = process.argv[2]; mkdirSync(out, { recursive: true }); const rows = [];
const put = (id, w, h, f) => { const p = new Uint32Array(w * h), s = new Set(); for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) s.add(p[i] = f(x, y) >>> 0); writeFileSync(`${out}/${id}`, p); rows.push([id, "drawings", w, h, s.size, 1, 1].join(" ")); };
// an ellipse with 9 shades, as in an icon
for (const [n, a, b, thick] of [[1, 150, 150, 24], [2, 170, 90, 12], [3, 60, 160, 30]]) put("ring-" + n, 360, 360, (x, y) => { const d = Math.abs(Math.hypot((x - 180) / a, (y - 180) / b) - 1) * Math.min(a, b) - thick / 2, c = Math.max(0, Math.min(8, Math.round((d + .5) * 8))); return 0xff000000 + c * 0x1f1f1f; });
for (const [n, k, m] of [[1, 5, 2], [2, 9, 4], [3, 2, 5], [4, 7, 3]]) put("slant-" + n, 360, 360, (x, y) => { const t = (x * m + y * k) % (90 * m) / m, c = t < 8 ? t : t < 40 ? 8 : t < 48 ? 48 - t : 0; return 0xff000000 + Math.floor(c) * 0x1f1f1f; });
let s = 1; const r = () => (s = Math.imul(s, 1103515245) + 12345 >>> 0) >>> 16;
for (const [n, a, b] of [[1, 45, 45], [2, 36, 30], [3, 64, 48]]) { const t = Array.from({ length: a * b }, () => r() % 8 ? 0 : r() % 24); put("tile-" + n, 360, 360, (x, y) => 0xff000000 + t[(y % b) * a + x % a] * 0x0a0a0a); }
writeFileSync(out + "/list.txt", rows.join("\n") + "\n");

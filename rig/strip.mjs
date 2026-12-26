import { resolve } from "node:path";
const w = 256, h = 256, shapes = { test: [16, 210, 42, 220, 6, 3, 6, 5, 32], wide: [16, 210, 42, 220, 8, 3, 9, 5, 32], thin: [16, 210, 42, 220, 6, 3, 6, 5, 20], tall: [16, 210, 90, 220, 7, 4, 11, 7, 80], small: [16, 210, 42, 220, 4, 2, 4, 3, 32] };
for (const a of process.argv.slice(2)) { const [name, file] = a.split("="), e = await (await import(resolve(file))).default(), at = e._malloc(w * h * 4), out = [];
for (const [k, [x0, x1, y0, y1, px, qx, py, qy, top]] of Object.entries(shapes)) { const p = new Uint32Array(w * h);
for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { let r, g, b; if (y < top) r = x, g = y, b = 101; else r = g = b = x > x0 && x < x1 && y > y0 && y < y1 && x % px < qx && y % py < qy ? 85 : 255; p[y * w + x] = (255 << 24 | r << 16 | g << 8 | b) >>> 0; }
e.HEAPU8.set(new Uint8Array(p.buffer), at); out.push(`${k} ${e._size_of(at, w, h, -2)}`); } console.log(name.padEnd(10), out.join("  ")); }

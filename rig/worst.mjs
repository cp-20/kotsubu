// worst.mjs NAME=MODULE...: time per pixel for pictures that make much work
import { resolve } from "node:path"; import { cpus } from "node:os";
const m = []; for (const x of process.argv.slice(2)) { const [name, file] = x.split("="); m.push([name, await (await import(resolve(file))).default()]); }
let seed = 1; const some = n => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0, (seed >>> 8) % n);
const w = 440, sizes = [440, 1700], P = {
    noise: () => () => 0xff000000 | some(1 << 24),
    "noise of 300 colors": () => { const c = Array.from({ length: 300 }, () => 0xff000000 | some(1 << 24)); return () => c[some(300)]; },
    "noise of 200 colors": () => { const c = Array.from({ length: 200 }, () => 0xff000000 | some(1 << 24)); return () => c[some(200)]; },
    "runs of 2 to 4 of 400 colors": () => { const c = Array.from({ length: 400 }, () => 0xff000000 | some(1 << 24)); let k = 0, now; return () => (k-- > 0 || (k = 1 + some(3), now = c[some(400)]), now); },
    "runs of 2 to 4 of 100 colors": () => { const c = Array.from({ length: 100 }, () => 0xff000000 | some(1 << 24)); let k = 0, now; return () => (k-- > 0 || (k = 1 + some(3), now = c[some(100)]), now); },
    "words from a list": () => { const words = Array.from({ length: 500 }, () => Array.from({ length: 4 + some(6) }, () => 0xff000000 | some(1 << 24))); let q = []; return () => { if (!q.length) q = [...words[some(500)]]; return q.shift(); }; },
    "tiles of noise": () => { const c = Array.from({ length: 24 * 24 }, () => 0xff000000 | some(1 << 24)); return (x, y) => c[y % 24 * 24 + x % 24]; },
    "stripes of 5 colors": () => { const c = Array.from({ length: 5 }, () => 0xff000000 | some(1 << 24)); return (x, y) => c[(x + (y >> 4)) % 5]; },
    "slanted stripes of 300 colors": () => { const c = Array.from({ length: 300 }, () => 0xff000000 | some(1 << 24)); return (x, y) => c[(x + y) % 300]; },
    "tiles with some noise": () => { const c = Array.from({ length: 24 * 24 }, () => 0xff000000 | some(200)); return (x, y) => some(300) ? c[y % 24 * 24 + x % 24] : 0xff000000 | some(1 << 24); },
    "dithered gradient": () => (x, y) => { const g = (x + y >> 3) + some(2) & 255; return 0xff000000 | g * 0x10101; },
    "noise with alpha": () => () => some(1 << 24) | some(256) << 24,
};
console.log("CPU", cpus()[0].model);
for (const h of sizes) for (const [name, make] of Object.entries(P)) {
    const f = make(), p = new Uint32Array(w * h); for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) p[y * w + x] = f(x, y);
    const r = m.map(([, e]) => { const at = e._malloc(p.byteLength); e.HEAPU8.set(new Uint8Array(p.buffer), at); return { at, best: Infinity, size: 0 }; });
    for (let k = 0; k < 5; k++) for (const [j, [, e]] of m.entries()) { const t = performance.now(); r[j].size = e._size_of(r[j].at, w, h, -2); r[j].best = Math.min(r[j].best, performance.now() - t); }
    for (const [j, [, e]] of m.entries()) e._free(r[j].at);
    console.log(`${w}x${h}`, name.padEnd(30), r.map((x, j) => `${m[j][0]} ${x.size} ${x.best.toFixed(2)} ms ${(1e6 * x.best / w / h).toFixed(1)} ns/px`).join(" | "));
}

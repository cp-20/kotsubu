// count.mjs STREAM...: what the lanes do (build with CFLAGS=-DCOUNT)
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
const m = await createRequire(import.meta.url)(`${process.cwd()}/build/inf/${process.env.V ?? "l4"}.cjs`)();
for (const f of process.argv.slice(2)) {
    const data = readFileSync(`../streams/${f}`), p = m._malloc(data.length + 64), c = m._counts_of() >> 2;
    m.HEAPU8.set(data, p); m.HEAPU32.fill(0, c, c + 16);
    for (let i = 0; i < 9; i++) m._inflate_all(p, data.length, 0);
    const T = m._times_of() >> 3; m.HEAPF64.fill(0, T, T + 8); m.HEAPU32.fill(0, c, c + 16);
    const t0 = performance.now(); m._inflate_all(p, data.length, 0); console.log(f, 'ms', (performance.now() - t0).toFixed(2), 'tables follow join put', [...m.HEAPF64.slice(T, T + 5)].map(x => x.toFixed(2)).join(' '));
    if (process.env.ONLY_TIME) continue;
    const names = (process.env.NAMES ?? "turns rows walked met missed tables refused records hard").split(" "), v = m.HEAPU32.slice(c, c + 16);
    console.log(f, (data.length >> 10) + " KB", names.map((n, i) => `${n} ${v[i]}`).join(", "));
    m._free(p);
}

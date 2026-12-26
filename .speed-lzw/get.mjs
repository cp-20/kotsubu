// The public recordings (GIF files) of the benchmark
import { mkdirSync, writeFileSync, existsSync } from "node:fs"; import { dirname } from "node:path";
import { folder, pictures } from "../bench/pictures.mjs";
const queue = pictures.filter(p => p.group === "recordings"), all = queue.length;
await Promise.all(Array.from({ length: 6 }, async () => {
    for (let p; (p = queue.shift());) {
        const file = folder + p.file; if (existsSync(file)) continue;
        let r; for (let i = 0; i < 9 && !r?.ok; i++) { if (i) await new Promise(k => setTimeout(k, 3000 * i)); r = await fetch(p.url).catch(() => null); }
        if (!r?.ok) throw new Error(p.url);
        mkdirSync(dirname(file), { recursive: true }); writeFileSync(file, Buffer.from(await r.arrayBuffer()));
    }
}));
console.log(all, "recordings in", folder);

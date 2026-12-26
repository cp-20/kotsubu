// get.mjs FOLDER: the public screenshots of the benchmark, and those ten photos that streams.mjs takes
import { createHash } from "node:crypto";
import { mkdirSync, writeFileSync } from "node:fs";
import { pictures } from "../bench/pictures.mjs";
const root = process.argv[2], photos = pictures.filter(p => p.group === "photos").sort((a, b) => a.file < b.file ? -1 : 1), step = Math.floor(photos.length / 10);
const list = [...pictures.filter(p => p.group === "screens"), ...photos.filter((_, i) => i % step === 0).slice(0, 10)];
mkdirSync(root + "/screens", { recursive: true }); mkdirSync(root + "/photos", { recursive: true });
await Promise.all(Array.from({ length: 12 }, async () => {
    for (let p; (p = list.shift());) for (let i = 0; ; i++) {
        const data = await fetch(p.url).then(r => r.ok ? r.arrayBuffer() : null).then(b => b && Buffer.from(b)).catch(() => null);
        if (data && createHash("sha256").update(data).digest("hex") === p.sha256) { writeFileSync(`${root}/${p.file}`, data); break; }
        if (i === 9) throw new Error(p.url);
        await new Promise(done => setTimeout(done, 1500 * (i + 1)));
    }
}));

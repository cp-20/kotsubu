// The public JPEG files only
import { mkdirSync, writeFileSync, existsSync } from "node:fs"; import { dirname, resolve } from "node:path"; import { createHash } from "node:crypto";
const { pictures, folder } = await import(resolve("bench/pictures.mjs")), list = pictures.filter(p => p.group === "large" || p.group === "photos");
await Promise.all(Array.from({ length: 8 }, async () => { for (let p; (p = list.pop());) { const f = folder + p.file; if (existsSync(f)) continue;
    for (let n = 0; ; n++) { try { const r = await fetch(p.url), d = Buffer.from(await r.arrayBuffer()); if (createHash("sha256").update(d).digest("hex") !== p.sha256) throw new Error("another file " + r.status); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, d); break; } catch (e) { if (n > 6) throw new Error(p.id + ": " + e.message); await new Promise(r => setTimeout(r, 3000 * (n + 1))); } } } }));

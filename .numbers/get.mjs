// node get.mjs PART/PARTS: download the pictures of this part, and check their hashes
import { createHash } from "node:crypto"; import { existsSync, mkdirSync, writeFileSync } from "node:fs"; import { dirname } from "node:path"; import { gone, mine, moving, stills } from "./list.mjs";
const [part, parts] = process.argv[2].split("/").map(Number), wanted = [...mine(stills, part, parts), ...mine(moving, part, parts)]; let bad = 0;
const queue = [...wanted]; await Promise.all(Array.from({ length: 8 }, async () => { for (let p; (p = queue.shift());) if (!existsSync(p.path)) { let ok = false; for (let i = 0; i < 6 && !ok; i++) try { if (i) await new Promise(r => setTimeout(r, 2000 * 2 ** i)); const d = Buffer.from(await (await fetch(p.url, { signal: AbortSignal.timeout(40000) })).arrayBuffer()); ok = !p.sha256 || createHash("sha256").update(d).digest("hex") === p.sha256; if (ok) { mkdirSync(dirname(p.path), { recursive: true }); writeFileSync(p.path, d); } } catch {} bad += !ok && !gone[p.id]; if (!ok) console.log("missing", p.id); } }));
    console.log(wanted.length, "pictures,", bad, "missing");
// Without this, the machine would measure for minutes, and show.mjs would refuse all of it.
process.exitCode = bad ? 1 : 0;

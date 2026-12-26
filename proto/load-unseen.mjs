// node load-unseen.mjs LIST FOLDER: load the pictures of the list, check them, and put the list with sources and licenses next to them
import { createHash } from "node:crypto"; import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { dirname } from "node:path";
const [file, folder] = process.argv.slice(2), list = JSON.parse(readFileSync(file)); let next = 0, bad = 0;
await Promise.all(Array.from({ length: 8 }, async () => { while (next < list.length) { const p = list[next++], to = `${folder}/${p.id}.${p.kind}`; if (existsSync(to)) continue; mkdirSync(dirname(to), { recursive: true });
    let data; for (let k = 0; k < 4 && !data; k++) { const r = await fetch(p.url).catch(() => null); if (r?.ok) data = Buffer.from(await r.arrayBuffer()); else await new Promise(r => setTimeout(r, 2000)); }
    if (!data || createHash("sha256").update(data).digest("hex") !== p.sha256) { bad++; console.log("wrong", p.id, p.url); } else writeFileSync(to, data); } }));
for (const g of new Set(list.map(p => p.id.split("/")[0]))) writeFileSync(`${folder}/${g}/list.json`, JSON.stringify(list.filter(p => p.id.startsWith(g + "/")), null, 1) + "\n");
console.log(list.length - bad, "of", list.length); process.exitCode = bad ? 1 : 0;

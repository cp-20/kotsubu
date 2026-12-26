// Fetches or makes a picture of the benchmark
import { createHash } from "node:crypto"; import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { dirname, resolve } from "node:path"; import sharp from "sharp";
const { pictures, folder } = await import(resolve(import.meta.dirname, "../bench/pictures.mjs"));
export const get = async p => { const f = folder + p.file; if (existsSync(f)) return f; let d;
    if (p.from) d = await sharp(await get(pictures.find(x => x.file === p.from))).keepIccProfile().toFormat(p.kind, p.options).toBuffer(); // like bench/fetch.mjs
    else for (let n = 0; !d; n++) try { const x = Buffer.from(await (await fetch(p.url)).arrayBuffer()); if (createHash("sha256").update(x).digest("hex") !== p.sha256) throw new Error("another file"); d = x; } catch (e) { if (n > 5) throw new Error(p.id + ": " + e.message); await new Promise(r => setTimeout(r, 2000 * (n + 1))); }
    mkdirSync(dirname(f), { recursive: true }); if (!existsSync(f)) writeFileSync(f, d); return f; }; // sharp may be reading a file that is there

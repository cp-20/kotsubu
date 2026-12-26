// The public drawings as lossless WebP files, in bench/local/pictures/drawings-webp
import { mkdirSync, writeFileSync } from "node:fs"; import sharp from "sharp"; import { folder, pictures } from "../bench/pictures.mjs";
mkdirSync(folder + "drawings-webp", { recursive: true }); let n = 0;
for (const p of pictures.filter(p => p.group === "drawings")) try { writeFileSync(folder + p.id.replace("drawings", "drawings-webp") + ".webp", await sharp(folder + p.file, { limitInputPixels: 4e7 }).webp({ lossless: true }).toBuffer()); n++; } catch (e) { console.log(p.id, e.message.slice(0, 80)); }
console.log(n + " drawings");

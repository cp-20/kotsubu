// More public pictures as WebP: drawings with lossy colors and a lossless mask, and recordings as lossless animations
import { mkdirSync, writeFileSync } from "node:fs"; import sharp from "sharp"; import { folder, pictures } from "../bench/pictures.mjs";
for (const [from, to, every, options] of [["drawings", "masks-webp", 4, { quality: 80 }], ["recordings", "animations-webp", 8, { lossless: true, effort: 2 }]]) {
    mkdirSync(folder + to, { recursive: true }); let n = 0;
    for (const p of pictures.filter(p => p.group === from).filter((p, i) => i % every === 0)) try {
        let s = sharp(folder + p.file, { limitInputPixels: 4e7, animated: from === "recordings" });
        if (from === "drawings") s = s.ensureAlpha(0.7);
        writeFileSync(folder + p.id.replace(from, to) + ".webp", await s.webp(options).toBuffer()); n++;
    } catch (e) { console.log(p.id, e.message.slice(0, 80)); }
    console.log(n, to);
}

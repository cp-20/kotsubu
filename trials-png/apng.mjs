// apng.mjs FOLDER: ten public recordings as animated PNG files, from Kotsubu (k*.png) and from ffmpeg with mixed filters (f*.png)
import { createHash } from "node:crypto"; import { execFileSync } from "node:child_process"; import { mkdirSync, writeFileSync } from "node:fs";
import { pictures } from "../bench/pictures.mjs"; import { convert } from "../build/old/node.mjs";
const out = process.argv[2]; mkdirSync(out, { recursive: true });
const all = pictures.filter(p => p.group === "recordings").sort((a, b) => a.file < b.file ? -1 : 1); let made = 0;
for (let i = 0; i < all.length && made < 10; i += 5) {
    const p = all[i], data = await fetch(p.url).then(r => r.ok ? r.arrayBuffer() : null).then(b => b && Buffer.from(b)).catch(() => null);
    if (!data || createHash("sha256").update(data).digest("hex") !== p.sha256 || data.length > 4e6) continue;
    const name = String(made).padStart(2, "0");
    try {
        writeFileSync(`${out}/${name}.gif`, data);
        writeFileSync(`${out}/k${name}.png`, (await convert(data, { format: "png", width: 480 })).data);
        execFileSync("ffmpeg", ["-v", "error", "-y", "-i", `${out}/${name}.gif`, "-t", "4", "-vf", "scale=480:-2", "-pred", "mixed", "-plays", "0", "-f", "apng", `${out}/f${name}.png`]);
        made++;
    } catch (e) { console.log(p.file, String(e).slice(0, 200)); }
}
console.log(made, "recordings");

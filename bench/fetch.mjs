// node bench/fetch.mjs [--more] [--smoke | --every=N]: get the pictures that are missing in bench/local/pictures
//
// All of them have about 270 MB. The run that the options stand for may need less.
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import sharp from "sharp";
import { folder, pictures } from "./pictures.mjs";
import { scope } from "./settings.mjs";

// One website stores the same JPEG picture in two ways, and which one comes depends on the server.
const right = (p, data) => [p.sha256, p.other].includes(createHash("sha256").update(data).digest("hex"));

async function download(p) {
    for (let attempt = 0; ; attempt++) {
        const response = await fetch(p.url).catch(error => ({ status: error.message }));
        if (response.ok) return Buffer.from(await response.arrayBuffer());
        if (attempt === 3) throw new Error(`${p.url}: ${response.status}`);
        await new Promise(resolve => setTimeout(resolve, 2000 * (attempt + 1)));
    }
}

async function get(p) {
    const file = join(folder, p.file);
    if (existsSync(file) && (p.from || right(p, readFileSync(file)))) return;
    // The colors stay as they are, also with a profile.
    const data = p.from ? await sharp(join(folder, p.from)).keepIccProfile().toFormat(p.kind, p.options).toBuffer() : await download(p);
    if (!p.from && !right(p, data)) throw new Error(`${p.url}: this is another file now`);
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(file, data);
}

const { chosen } = scope();
const downloads = pictures.filter(p => !p.from && chosen.some(c => c === p || c.from === p.file)), made = chosen.filter(p => p.from);
for (const queue of [downloads, made])
    await Promise.all(Array.from({ length: 6 }, async () => { while (queue.length) await get(queue.shift()); }));
console.log(chosen.length, "pictures are in", folder);

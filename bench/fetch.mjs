// node bench/fetch.mjs [--more] [--smoke | --every=N]: get the pictures that are missing in bench/local/pictures
//
// All of them have about 270 MB. The run that the options stand for may need less.
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { setDefaultAutoSelectFamilyAttemptTimeout } from "node:net";
import { dirname, join } from "node:path";
import sharp from "sharp";
import { folder, pictures } from "./pictures.mjs";
import { scope } from "./settings.mjs";

// Node.js only waits 250 ms for a connection. That isn't enough for a server at the other end of the world.
setDefaultAutoSelectFamilyAttemptTimeout(5000);

const right = (p, data) => createHash("sha256").update(data).digest("hex") === p.sha256;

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
// Some websites refuse the machines of GitHub, for example. The other pictures still come.
const missing = [];
for (const queue of [downloads, made])
    await Promise.all(Array.from({ length: 6 }, async () => { while (queue.length) { const p = queue.shift(); await get(p).catch(error => missing.push(`${p.id}: ${error.message}`)); } }));
console.log(chosen.filter(p => existsSync(join(folder, p.file))).length, "of", chosen.length, "pictures are in", folder);
if (missing.length) {
    console.error(`Missing:\n${missing.join("\n")}`);
    process.exitCode = 1;
}

// node bench/fetch.mjs [--smoke | --every=N] [--part=I/N]: get the pictures that are missing in bench/local
//
// All public ones together have about 1.2 GB. The run that the options stand for may need less.
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { setDefaultAutoSelectFamilyAttemptTimeout } from "node:net";
import { dirname } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import sharp from "sharp";
import { pictures, scope } from "./pictures.mjs";

// Node.js only waits 250 ms for a connection. That isn't enough for a server at the other end of the world.
setDefaultAutoSelectFamilyAttemptTimeout(5000);

const right = (p, data) => !p.sha256 || createHash("sha256").update(data).digest("hex") === p.sha256;

async function download(p) {
    for (let attempt = 0; ; attempt++) {
        const response = await fetch(p.url).catch(error => ({ status: error.message }));
        if (response.ok) return Buffer.from(await response.arrayBuffer());
        if (attempt === 5) throw new Error(`${p.url}: ${response.status}`);
        await sleep(2000 * 2 ** attempt);
    }
}

async function get(p) {
    if (existsSync(p.path) && right(p, readFileSync(p.path))) return;
    // The colors stay as they are, also with a profile.
    const make = () => p.from ? sharp(p.folder + p.from).autoOrient().keepIccProfile().toFormat(p.kind, p.options).toBuffer() : download(p);
    let data = await make();
    // Now and then, a server answers with something else once.
    if (!right(p, data)) { await sleep(5000); data = await make(); }
    if (!right(p, data)) throw new Error(`${p.url}: this is another file now`);
    mkdirSync(dirname(p.path), { recursive: true });
    writeFileSync(p.path, data);
}

const { chosen } = scope(), isSource = p => !p.from && chosen.some(c => c === p || c.folder === p.folder && c.from === p.file);
// Some websites refuse the machines of GitHub, for example, or have another file now. The other pictures still come, and the
// results name those that are missing.
const missing = [];
for (const queue of [pictures.filter(isSource), chosen.filter(p => p.from)])
    await Promise.all(Array.from({ length: 6 }, async () => { while (queue.length) { const p = queue.shift(); await get(p).catch(error => missing.push(`${p.id}: ${error.message}`)); } }));
console.log(chosen.filter(p => existsSync(p.path)).length, "of", chosen.length, "pictures are in bench/local");
if (missing.length) console.error(`Missing:\n${missing.join("\n")}`);

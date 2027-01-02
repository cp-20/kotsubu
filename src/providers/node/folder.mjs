// Files that stay in a folder when the process ends, for the option keep. Several processes can share it.
import { createHash, randomUUID } from "node:crypto";
import { mkdir, readFile, readdir, rename, rm, stat, utimes, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { KotsubuError } from "../../errors.mjs";

// Nothing else in this folder is ours, so nothing else is ever deleted. What is only half written has another name.
const OURS = /^[0-9a-f]{40}\.kotsubu$/, HALF = /^[0-9a-f]{40}\.kotsubu\.[0-9a-f-]{36}$/, HOUR = 3_600_000;

/** `bytes` is for all files together. If there are more, those go that nobody has asked for the longest. */
export function folder(path, { bytes = 2 ** 30 } = {}) {
    if (typeof path !== "string" || !path) throw new KotsubuError("INVALID_OPTIONS", 'The option keep is the path of a folder: node({ keep: "./pictures" }).');
    if (!(bytes > 0)) throw new KotsubuError("INVALID_OPTIONS", "bytes must be a number above 0.");
    const file = key => join(path, createHash("sha256").update(key).digest("hex").slice(0, 40) + ".kotsubu");
    let used, turn = Promise.resolve();
    /** What is there, also from other processes. Files can go meanwhile. */
    async function clean(most) {
        const all = [];
        for (const name of await readdir(path)) {
            const at = join(path, name), one = (OURS.test(name) || HALF.test(name)) && await stat(at).catch(() => {});
            if (!one) continue;
            if (HALF.test(name)) { if (Date.now() - one.mtimeMs > HOUR) await rm(at, { force: true }); } else all.push({ at, size: one.size, time: one.mtimeMs });
        }
        all.sort((a, b) => a.time - b.time);
        used = all.reduce((sum, { size }) => sum + size, 0);
        for (const { at, size } of all) { if (used <= most) break; await rm(at, { force: true }); used -= size; }
    }
    return {
        async get(key) {
            const at = file(key), all = await readFile(at).catch(() => {});
            if (!all) return;
            // A line with the name and the headers, and then the file
            const end = all.indexOf(10), { name, headers, size } = JSON.parse(all.subarray(0, Math.max(0, end)).toString() || "{}");
            if (name !== key || all.length !== end + 1 + size) return;
            const now = new Date();
            utimes(at, now, now).catch(() => {});
            return new Response(all.subarray(end + 1), { headers });
        },
        async set(key, response) {
            const data = Buffer.from(await response.arrayBuffer()), all = Buffer.concat([Buffer.from(JSON.stringify({ name: key, headers: [...response.headers], size: data.length }) + "\n"), data]), at = file(key), half = `${at}.${randomUUID()}`;
            if (all.length > bytes) return;
            await mkdir(path, { recursive: true });
            try {
                await writeFile(half, all);
                // Whoever reads it meanwhile has the old one, or the new one, but never a part.
                await rename(half, at);
            } catch (error) { await rm(half, { force: true }); throw error; }
            await (turn = turn.then(async () => { if (used === undefined || (used += all.length) > bytes) await clean(bytes * .95); }).catch(() => {}));
        },
        async delete(key) { await rm(file(key), { force: true }); },
    };
}

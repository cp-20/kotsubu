import { life, shared } from "./lifetime.mjs";

/** The newest results, for one process */
export function memory(most = 64 << 20) {
    const all = new Map();
    let used = 0;
    const drop = key => { used -= all.get(key)?.data.length ?? 0; all.delete(key); };
    return {
        async get(key) {
            const found = all.get(key);
            if (!found) return;
            drop(key);
            if (found.until < Date.now()) return;
            all.set(key, found);
            used += found.data.length;
            return new Response(found.data, { headers: found.headers });
        },
        async set(key, response) {
            const says = response.headers.get("Cache-Control") ?? "", seconds = life(says), data = new Uint8Array(await response.arrayBuffer());
            if (!shared(says) || !seconds || data.length > most) return;
            drop(key);
            all.set(key, { data, headers: [...response.headers], until: Date.now() + 1000 * seconds });
            used += data.length;
            for (const old of all.keys()) { if (used <= most) break; drop(old); }
        },
        async delete(key) { drop(key); },
    };
}

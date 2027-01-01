/**
 * The same work only once: a new page has many visitors at the same time, and all of them want the same pictures. Results stay for a few
 * seconds, because a conversion stops everything else, so the others only ask when it has ended.
 */
export function kept(work, { files = 8, bytes = 1 << 20, ms = 10_000 } = {}) {
    const all = new Map();
    return (key, body, options) => {
        const now = Date.now();
        for (const [name, { since }] of all) if (all.size > files || since < now - ms) all.delete(name);
        const before = all.get(key);
        if (before) { body.cancel?.().catch(() => {}); return before.result; }
        const result = work(body, options), forget = () => { if (all.get(key)?.result === result) all.delete(key); };
        all.set(key, { since: now, result });
        result.then(({ data }) => { if (!data || data.length > bytes) forget(); }, forget);
        return result;
    };
}

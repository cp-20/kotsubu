import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { setTimeout as wait } from "node:timers/promises";

const registry = "https://registry.npmjs.org/kotsubu";

// A successful npm publish can precede both public metadata and tarball
// availability. Retry reads only. A different archive needs human review.
export async function verifyPublished({ version, file, request = fetch, pause = wait, attempts = 64 }) {
    const integrity = "sha512-" + createHash("sha512").update(file).digest("base64");
    const tarball = registry + "/-/kotsubu-" + version + ".tgz";
    async function read(url, method) {
        let res;
        try {
            // Even two slow reads on each attempt leave time for setup in the 90-minute job.
            res = await request(url, { signal: AbortSignal.timeout(10000), cache: "no-store" });
            // fetch resolves at the headers. The connection can still break during the body.
            if (res.ok) return await res[method]();
        } catch {
            return;
        }
        // The status still decides whether to retry if the error stream has already closed.
        await res.body?.cancel().catch(() => {});
        if (![404, 408, 429].includes(res.status) && res.status < 500)
            throw new Error("Public registry returned HTTP " + res.status);
    }

    for (let i = 0; i < attempts; i++) {
        if (i) await pause(Math.min(60000, 5000 * 2 ** (i - 1)));
        const metadata = await read(registry, "json");
        const dist = metadata?.versions?.[version]?.dist;
        if (!dist) continue;
        if (dist.integrity !== integrity || dist.tarball !== tarball)
            throw new Error("Registry integrity or tarball URL differs from the release candidate.");
        if (metadata["dist-tags"]?.latest !== version) continue;
        const download = await read(tarball, "arrayBuffer");
        if (!download) continue;
        if (!file.equals(Buffer.from(download))) throw new Error("Downloaded bytes differ from the release candidate.");
        return;
    }
    throw new Error("Publication unconfirmed. Check the registry status before considering a new publish.");
}

if (import.meta.main) {
    const { version } = JSON.parse(readFileSync("package.json", "utf8"));
    const file = readFileSync("artifacts/kotsubu-" + version + ".tgz");
    await verifyPublished({ version, file });
    console.log("Verified kotsubu@" + version + ", the latest tag, SHA-512 and all downloaded bytes.");
}

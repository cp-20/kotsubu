// node unseen.mjs OUT.json [EACH=13]: new screens and drawings from the repositories and commits of the public ones, ordered by a hash of the path
import { execFileSync } from "node:child_process"; import { createHash } from "node:crypto"; import { readFileSync, writeFileSync } from "node:fs";
const [out, each = 13] = process.argv.slice(2), known = JSON.parse(readFileSync("bench/pictures.json")), hash = x => createHash("sha256").update(x).digest("hex");
const urls = new Set(known.map(p => decodeURIComponent(p.url))), digests = new Set(known.map(p => p.sha256)), list = [];
const api = path => JSON.parse(execFileSync("gh", ["api", path], { encoding: "utf8", maxBuffer: 1 << 28 }));
const walk = (repo, sha, before = "") => { const t = api(`repos/${repo}/git/trees/${sha}?recursive=1`); if (!t.truncated) return t.tree.filter(e => e.type === "blob").map(e => before + e.path);
    return api(`repos/${repo}/git/trees/${sha}`).tree.flatMap(e => e.type === "tree" ? walk(repo, e.sha, before + e.path + "/") : e.type === "blob" ? [before + e.path] : []); };
for (const [group, end] of [["screens", ".png"], ["drawings", ".svg"]]) {
    const sources = new Map(); for (const p of known.filter(p => p.id.startsWith(group + "/"))) { const [, repo, sha] = p.url.match(/githubusercontent\.com\/([^/]+\/[^/]+)\/([0-9a-f]+)\//); sources.set(repo, { sha, license: p.license }); }
    const chosen = [];
    for (const [repo, { sha, license }] of sources) {
        const files = walk(repo, sha).filter(f => f.toLowerCase().endsWith(end)), raw = f => `https://raw.githubusercontent.com/${repo}/${sha}/${f}`, order = files.filter(f => !urls.has(raw(f))).sort((a, b) => hash("kotsubu unseen " + a) < hash("kotsubu unseen " + b) ? -1 : 1);
        let n = 0; for (const f of order) { if (n >= +each) break;
            const url = `https://raw.githubusercontent.com/${repo}/${sha}/${f.split("/").map(encodeURIComponent).join("/")}`, r = await fetch(url); if (!r.ok) { console.log("skipped", r.status, url); continue; }
            const data = Buffer.from(await r.arrayBuffer()), sha256 = hash(data); if (digests.has(sha256) || (end === ".png" && data.readUInt32BE(0) !== 0x89504e47)) { console.log("skipped (known or no PNG)", f); continue; }
            digests.add(sha256); n++; chosen.push({ kind: end.slice(1), bytes: data.length, sha256, title: f.split("/").pop(), author: repo, license, url });
        }
        console.log(group, repo, files.length, "files,", n, "chosen");
    }
    chosen.forEach((p, i) => list.push({ id: `${group}/${String(i).padStart(3, "0")}`, ...p }));
}
writeFileSync(out, JSON.stringify(list, null, 1) + "\n"); console.log(list.length, "pictures,", (list.reduce((s, p) => s + p.bytes, 0) / 1e6).toFixed(1), "MB");

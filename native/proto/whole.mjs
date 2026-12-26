// node whole.mjs OUT PACKAGE...: ms and bytes of each public still picture (Q80, 360 px), packages in turns, the best round of each
import { createHash } from "node:crypto"; import { writeFileSync } from "node:fs"; import { cpus } from "node:os"; import { resolve } from "node:path"; import sharp from "sharp";
import { pictures } from "../../bench/pictures.mjs";
const [out, ...packs] = process.argv.slice(2), [part, parts] = process.env.SHARD.split("/").map(Number), options = { format: "webp", quality: (q => { if (!/^\d+$/.test(q)) throw Error("Q is one quality, not " + q); return +q; })(process.env.Q ?? "80"), width: +(process.env.WIDTH ?? 360) };
const some = pictures.filter(p => process.env.KINDS ? process.env.KINDS.split(",").includes(p.group) : !["photos-avif", "recordings"].includes(p.group)).filter((_, i) => i % parts === part), engines = [];
for (const p of packs) { const m = await import(resolve(p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
const get = async p => { for (let n = 0; ; n++) { const r = await fetch(p.url).catch(e => ({ status: e.message })); if (r.ok) return Buffer.from(await r.arrayBuffer()); if (n === 9) throw Error(p.url + ": " + r.status); await new Promise(done => setTimeout(done, 3000 * (n + 1))); } };
const rows = [];
for (const p of some) {
    let bytes = await get(p); if (!p.from && createHash("sha256").update(bytes).digest("hex") !== p.sha256) throw Error("another file: " + p.url);
    if (p.from) bytes = await sharp(bytes, { limitInputPixels: false }).keepIccProfile().toFormat(p.kind, p.options).toBuffer();
    try { await engines[0](bytes, options); } catch (e) { console.log("not converted by the old one:", p.id, e.code); const others = await Promise.all(engines.map(f => f(bytes, options).then(() => "ok", e => e.code))); console.log(others.join(" ")); continue; }
    const best = packs.map(() => Infinity), sizes = [], same = []; let moves;
    for (let all = 0, still = 0; all < 1500 && (all < 100 || still < 12); still++)
        for (let k = 0; k < packs.length; k++) { const e = (k + still) % packs.length, t = performance.now(), r = await engines[e](bytes, options), ms = performance.now() - t; all += ms / packs.length; sizes[e] = r.data.length; moves = Buffer.from(r.data).includes("ANMF"); same[e] ??= createHash("sha1").update(r.data).digest("base64").slice(0, 12); if (ms < best[e] * .995) still = 0; best[e] = Math.min(best[e], ms); }
    rows.push({ id: p.id, group: p.group, best, sizes, same, moves });
}
writeFileSync(out, JSON.stringify({ cpu: cpus()[0].model, packs, rows })); process.exit(0);

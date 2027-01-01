// node final.mjs PART/PARTS OUT: what somebody gets without a quality from the version before (numbers/base) and from this one (dist), for all public stills and recordings. All files come from the source.
// Points are those of SSIMULACRA2 against a PNG file of the same size, on white. Each picture is in `rows` or `movies`, or in `out` with the reason. show.mjs checks this against the list.
import { execFile } from "node:child_process"; import { createHash } from "node:crypto"; import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"; import { availableParallelism, tmpdir } from "node:os"; import { join } from "node:path"; import { promisify } from "node:util"; import sharp from "sharp";
import { programs, save } from "../bench/quality.mjs"; import { mine, moving, stills } from "./list.mjs"; import * as now from "../dist/node.mjs"; import * as before from "./base/node.mjs";
const run = promisify(execFile), [part, parts] = process.argv[2].split("/").map(Number), tools = await programs(), temp = mkdtempSync(join(tmpdir(), "final-")), rows = [], movies = [], out = []; sharp.concurrency(1); sharp.cache(false);
const accept = ["avif", "webp"], ways = { webp: {}, auto: { accept }, jpeg: { format: "jpeg" }, avif: { format: "avif" } }, versions = [["0", before], ["", now]], code = e => e.code ?? String(e).slice(0, 80);
async function still(p) { const file = readFileSync(p.path), both = [];
    for (const side of [360, 1000]) { const id = p.id.replace("/", "-") + side, right = join(temp, id + "-right.png"), made = join(temp, id + "-made.png"), box = { width: side, height: side }, look = (f, background = "white") => sharp(f, { limitInputPixels: false }).flatten({ background }), points = async (a, b) => +Number((await run(join(tools, "ssimulacra2"), [a, b])).stdout).toFixed(2);
        const png = await now.convert(file, { ...box, format: "png" }); if (png.frames > 1) return out.push({ id: p.id, why: "moves" });
        await save(look(png.data), right); const row = { id: p.id, group: p.group, side, w: png.width, h: png.height, kind: p.kind };
        // With pixels that are neither opaque nor transparent, WebP files also get points in front of black.
        const alpha = await sharp(png.data).ensureAlpha().extractChannel(3).raw().toBuffer(), dark = join(temp, id + "-dark.png"); row.soft = alpha.some(a => a && a < 255); if (row.soft) { row.black = {}; await save(look(png.data, "black"), dark); }
        for (const [name, o] of Object.entries(ways)) for (const [which, api] of versions) { const { data, format } = await api.convert(file, { ...box, ...o }); await save(look(data), made); row[name + which] = [data.length, await points(right, made), format, createHash("sha256").update(data).digest("hex").slice(0, 12)]; if (row.soft && name === "webp") { await save(look(data, "black"), made); row.black[name + which] = await points(dark, made); } }
        for (const f of [right, made, dark]) rmSync(f, { force: true }); both.push(row); }
    rows.push(...both); }
/** An animation by its times: each frame is only decoded when it's needed, because all of them can take gigabytes */
async function film(webp) { const { delay = [100] } = await sharp(webp, { animated: true, limitInputPixels: false }).metadata(), ends = []; let sum = 0; for (const d of delay) ends.push(sum += Math.max(d, 1)); return { n: delay.length, ends, sum, look: i => sharp(webp, { page: i, limitInputPixels: false }).flatten({ background: "white" }), when: t => { const i = ends.findIndex(e => t < e); return i < 0 ? delay.length - 1 : i; } }; }
/** Both sizes, with the points of up to 12 frames, spread over the whole animation. A version that refuses a file has its error instead of numbers. */
async function movie(p) { const file = readFileSync(p.path), exact = { format: "webp", lossless: true };
    for (const side of [360, 1000]) { const box = { width: side, height: side }, row = { id: p.id, side }, id = p.id.replace("/", "-") + side, made = join(temp, id + "-made.png"), right = k => join(temp, `${id}-right${k}.png`); let picks = [], times = [], source;
        try { source = await film(Buffer.from((await now.convert(file, { ...box, ...exact })).data)); } catch (e) { row.unseen = code(e); }
        if (source?.n < 2) { out.push({ id: p.id, side, why: "one frame" }); continue; }
        if (source) { const { n, ends } = source, some = Math.min(12, n); picks = [...new Set(Array.from({ length: some }, (_, k) => Math.round(k * (n - 1) / (some - 1))))]; times = picks.map(i => ((i ? ends[i - 1] : 0) + ends[i]) / 2); for (const [k, i] of picks.entries()) await save(source.look(i), right(k)); row.n = n; }
        const seen = new Map;
        async function points({ data, format }) { const key = createHash("sha256").update(data).digest("hex"); if (!source) return []; if (seen.has(key)) return seen.get(key); let back;
            // For the longest ones, our own reader of AVIF animations has a limit.
            try { back = await film(format === "avif" ? Buffer.from((await now.convert(data, exact)).data) : data); } catch (e) { row.unread = code(e); return []; }
            const l = []; for (const [k, t] of times.entries()) { await save(back.look(back.when(t * back.sum / source.sum)), made); l.push(+Number((await run(join(tools, "ssimulacra2"), [right(k), made])).stdout).toFixed(2)); } seen.set(key, l); return l; }
        for (const name of ["webp", "auto", "avif"]) for (const [which, api] of versions) try { const r = await api.convert(file, { ...box, ...ways[name] }), data = Buffer.from(r.data); row[name + which] = [data.length, await points({ data, format: r.format }), r.format]; } catch (e) { row[name + which] = code(e); }
        for (const k of picks.keys()) rmSync(right(k), { force: true }); rmSync(made, { force: true });
        const wrong = Object.values(row).find(v => typeof v === "string" && v !== p.id && !/^[A-Z_]+$/.test(v)); if (wrong) out.push({ id: p.id, side, why: wrong }); else movies.push(row); } }
const each = async (list, many, work) => { const queue = mine(list, part, parts); await Promise.all(Array.from({ length: many }, async () => { for (let p; p = queue.shift();) if (!existsSync(p.path)) out.push({ id: p.id, why: "no file" }); else try { await work(p); } catch (e) { out.push({ id: p.id, why: code(e) }); } })); };
await each(stills, availableParallelism(), still); await each(moving, 3, movie);
writeFileSync(process.argv[3], JSON.stringify({ rows, movies, out })); console.log(rows.length / 2, "stills,", movies.length, "recordings in both sizes, left out:", out.map(o => `${o.id} ${o.why}`).join(", ")); rmSync(temp, { recursive: true });

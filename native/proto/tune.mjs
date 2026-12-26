// node tune.mjs LIST.json: bytes at the same quality for variants of the encoder. LIST = [{ name, module, knobs: { 3: 11 }, ... }]
// EVERY, FROM, WIDTH, Q, SETS, SHARD=i/n, BUTTER=1, OUT. Scores are kept by the hash of the file, so only new results are measured.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync, appendFileSync } from "node:fs";
import { createRequire } from "node:module";
import { basename, resolve } from "node:path";
const env = process.env, lab = env.LAB ?? env.HOME + "/kotsubu-lab", repo = resolve(import.meta.dirname, "../..");
const sharp = createRequire(import.meta.url)("sharp"); sharp.concurrency(1); sharp.cache(false);
const width = +(env.WIDTH ?? 360), every = +(env.EVERY ?? 8), from = +(env.FROM ?? 0), [part, parts] = (env.SHARD ?? "0/1").split("/").map(Number);
const qualities = (env.Q ?? "50,65,80,90,95").split(",").map(x => { if (!/^\d+$/.test(x)) throw Error("no quality: " + x); return +x; }), variants = JSON.parse(readFileSync(process.argv[2]));
const store = env.CACHE ?? resolve(repo, "../cache"), cache = `${store}/${width}`, scores = `${store}/scores`; mkdirSync(cache, { recursive: true }); mkdirSync(scores, { recursive: true });
const temp = `/tmp/proto-${process.pid}`; mkdirSync(temp);
const list = JSON.parse(readFileSync(env.PICTURES ?? repo + "/bench/pictures.json"));
const files = (env.SETS ?? "photos,large,screens,drawings").split(",").flatMap(group => list.filter(p => p.id.startsWith(group + "/")).filter((_, i) => i % every === from)
    .map(p => ({ ...p, group, id: basename(p.id), name: p.id + "." + (p.kind === "jpeg" ? "jpg" : p.kind) }))).filter((_, i) => i % parts === part);
if (env.ONLY) files.splice(0, files.length, ...files.filter(p => env.ONLY.split(",").includes(p.id)));
const picture = async p => { // the file on the lab server, or from the internet
    if (lab) return readFileSync(`${lab}/bench-pictures/${p.name}`);
    for (let n = 0; ; n++) {
        const r = await fetch(p.url).catch(e => ({ status: e.message }));
        if (r.ok) { const data = Buffer.from(await r.arrayBuffer()); if (p.sha256 && createHash("sha256").update(data).digest("hex") !== p.sha256) throw Error("another file: " + p.url); return data; }
        if (n === 9) throw Error(p.url + ": " + r.status);
        await new Promise(done => setTimeout(done, 3000 * (n + 1)));
    }
};
const modules = {};
for (const v of variants) modules[v.module ?? "now"] ??= await (await import(resolve(repo, "build/proto", (v.module ?? "now") + ".mjs"))).default();
const log = `${scores}/${part}-${parts}-${width}.jsonl`, known = new Map();
for (const f of readdirSync(scores)) for (const l of readFileSync(`${scores}/${f}`, "utf8").split("\n")) if (l) { try { const [k, v] = JSON.parse(l); known.set(k, { ...known.get(k), ...v }); } catch {} }
const run = (...a) => execFileSync(...a, { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }), at = lab + "/rate/metric/";
const found = env.METRIC && Object.fromEntries(["ssimulacra2", "butteraugli_main"].map(n => [n, run("find", [env.METRIC, "-name", n, "-type", "f"]).trim().split("\n")[0]]));
const metric = (name, ...rest) => found ? (() => { for (let n = 0; ; n++) try { return run(found[name], rest); } catch (e) { if (n === 2) throw e; } })() : run(at + "ld.so", ["--library-path", at + "lib", at + name, ...rest]);
const rows = [];
for (const p of files) {
    const { group, id } = p;
    const png = `${cache}/${group}-${id}.png`, raw = png + ".raw", side = png + ".json";
    if (!existsSync(side)) {
        const { data, info } = await sharp(await picture(p), { limitInputPixels: false, density: 96 }).rotate().toColourspace("srgb").resize({ width, withoutEnlargement: true }).flatten({ background: "white" }).raw({ depth: "uchar" }).toBuffer({ resolveWithObject: true });
        const rgb = await sharp(data, { raw: info }).toColourspace("srgb").removeAlpha().raw().toBuffer();
        await sharp(rgb, { raw: { width: info.width, height: info.height, channels: 3 } }).png({ compressionLevel: 1 }).toFile(png);
        writeFileSync(raw, rgb); writeFileSync(side, JSON.stringify({ w: info.width, h: info.height }));
    }
    const { w, h } = JSON.parse(readFileSync(side)), rgb = readFileSync(raw), row = { group, id, w, h, points: {}, ms: {}, stats: {} };
    if (Math.min(w, h) < 8) { console.error("too thin to measure", id, w, h); continue; }
    for (const v of variants) {
        const m = modules[v.module ?? "now"], pixels = m._malloc(4 * w * h), to = m._malloc(8 * w * h + 4096), k = m._knobs() >> 2;
        for (let i = 0; i < w * h; i++) { m.HEAPU8[pixels + 4 * i] = rgb[3 * i + 2]; m.HEAPU8[pixels + 4 * i + 1] = rgb[3 * i + 1]; m.HEAPU8[pixels + 4 * i + 2] = rgb[3 * i]; m.HEAPU8[pixels + 4 * i + 3] = 255; }
        row.points[v.name] = []; row.ms[v.name] = []; row.stats[v.name] = [];
        for (const q of qualities) {
            m.HEAPF32.fill(NaN, k, k + 80);
            // A knob is a number, or a list of [quality, value] with straight lines in between.
            for (const [i, x] of Object.entries(v.knobs ?? {})) m.HEAPF32[k + +i] = typeof x === "number" ? x : (() => { let j = 1; while (j < x.length - 1 && x[j][0] < q) j++; const [a, b] = [x[j - 1], x[j]]; return a[1] + (b[1] - a[1]) * (Math.min(Math.max(q, a[0]), b[0]) - a[0]) / (b[0] - a[0]); })();
            m.HEAP32.fill(0, m._numbers() >> 2, (m._numbers() >> 2) + 64);
            const size = m._encode(pixels, w, h, q, to); if (!size) throw Error("no result for " + id);
            const bytes = Buffer.from(m.HEAPU8.slice(to, to + size)), key = createHash("sha1").update(id + width).update(bytes).digest("base64").slice(0, 16);
            row.stats[v.name].push(Array.from(m.HEAP32.slice(m._numbers() >> 2, (m._numbers() >> 2) + 64)));
            if (env.TIMES) { let best = Infinity; for (let n = 0; n < +env.TIMES; n++) { const t = performance.now(); m._encode(pixels, w, h, q, to); best = Math.min(best, performance.now() - t); } row.ms[v.name].push(best); }
            let s = known.get(key) ?? {};
            if (s.s === undefined || env.BUTTER && s.b === undefined) {
                const back = await sharp(bytes).toColourspace("srgb").removeAlpha().raw().toBuffer();
                if (s.s === undefined) { let sum = 0; for (let i = 0; i < back.length; i++) sum += (rgb[i] - back[i]) ** 2; s.p = 10 * Math.log10(255 * 255 * back.length / sum); }
                await sharp(back, { raw: { width: w, height: h, channels: 3 } }).png({ compressionLevel: 0 }).toFile(temp + "/d.png");
                s.s ??= Number(metric("ssimulacra2", png, temp + "/d.png"));
                if (env.BUTTER) s.b = Number(/3-norm: ([\d.]+)/.exec(metric("butteraugli_main", png, temp + "/d.png", "--pnorm", "3"))[1]);
                known.set(key, s); appendFileSync(log, JSON.stringify([key, s]) + "\n");
            }
            row.points[v.name].push({ q, bytes: size, score: s.s, psnr: s.p, butter: s.b });
        }
        m._free(pixels); m._free(to);
    }
    rows.push(row);
}
writeFileSync(env.OUT ?? "/dev/stdout", JSON.stringify(rows));

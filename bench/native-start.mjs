// What native.mjs starts as a process of its own:
//   node bench/native-start.mjs kotsubu|sharp IN OUT SIDE [warm | JSON]  one picture, and nothing else, or warmUp() before it. JSON has what sharp needs for an animation or an SVG file
//   node bench/native-start.mjs memory|rate NAME [--every=N] …   the largest memory for each picture, or pictures per second on all CPUs
const [what, ...rest] = process.argv.slice(2);
if (what === "kotsubu") {
    const { readFileSync, writeFileSync } = await import("node:fs"), { convert, warmUp } = await import("../dist/node.mjs"), [from, to, side, warm] = rest;
    if (warm) await warmUp();
    writeFileSync(to, (await convert(readFileSync(from), { format: "webp", quality: 80, width: +side, height: +side })).data);
} else if (what === "sharp") {
    const { default: sharp } = await import("sharp"), [from, to, side, exact] = rest;
    if (exact) { const { width, height, ...more } = JSON.parse(exact); await sharp(from, { limitInputPixels: false, ...more }).autoOrient().resize(width, height, { fit: "fill" }).webp({ quality: 80 }).toFile(to); }
    else await sharp(from).autoOrient().resize(+side, +side, { fit: "inside", withoutEnlargement: true }).webp({ quality: 80 }).toFile(to);
} else {
    const { mkdtempSync, readFileSync, rmSync, writeFileSync } = await import("node:fs"), { availableParallelism, tmpdir } = await import("node:os"), { join } = await import("node:path"), { Worker, isMainThread, threadId, workerData } = await import("node:worker_threads");
    const { present, scope } = await import("./pictures.mjs"), { still } = await import("./quality.mjs"), { bySharp, ffmpeg, ffmpegArguments, kotsubu, run } = await import("./others.mjs"), { default: sharp } = await import("sharp");
    const name = isMainThread ? rest[0] : workerData.name, cpus = availableParallelism(), box = { width: 360, height: 360 }, log = console.log; console.log = () => {};
    const list = present(scope().chosen).there.filter(p => still.includes(p.group)), temp = isMainThread ? mkdtempSync(join(tmpdir(), "rate-")) : workerData.temp, to = n => join(temp, `${threadId}-${n}.webp`);
    sharp.cache(false);
    // The size of each result is known before, as in most programs.
    const targets = isMainThread && (name !== "kotsubu") ? new Map(await Promise.all(list.map(async p => { const about = await sharp(p.path, { limitInputPixels: false }).metadata(), { width: w, height: h } = about.autoOrient, by = p.kind === "svg" ? 360 / Math.max(w, h) : Math.min(1, 360 / Math.max(w, h)); return [p.id, { about, width: Math.max(1, Math.round(w * by)), height: Math.max(1, Math.round(h * by)) }]; }))) : null;
    const work = name === "kotsubu" ? await kotsubu().then(convert => (p, n) => convert(p.path, to(n), box)) : name === "ffmpeg" ? await ffmpeg().then(program => (p, n) => run(program, ffmpegArguments(p.path, to(n), targets.get(p.id)))) : (p, n) => bySharp(p.path, to(n), targets.get(p.id));
    if (what === "memory") {
        // The largest resident memory while a picture is converted, less that of Node.js itself. One process converts all of them, like a server.
        const status = key => +new RegExp(`${key}:\\s+(\\d+)`).exec(readFileSync("/proc/self/status", "utf8"))[1] / 1024, before = status("VmRSS"), most = {};
        for (const p of list) { writeFileSync("/proc/self/clear_refs", "5"); await work(p, 0).catch(() => {}); most[p.id] = +(status("VmHWM") - before).toFixed(1); }
        log(JSON.stringify({ node: +before.toFixed(1), most, after: +(status("VmRSS") - before).toFixed(1) }));
    } else {
        // All CPUs have work all the time: Kotsubu in a thread for each of them, sharp in its own threads, FFmpeg in processes.
        const next = isMainThread ? new Int32Array(new SharedArrayBuffer(8)) : workerData.next, passes = name === "kotsubu" ? 60 : name === "ffmpeg" ? 5 : 10, lane = async n => { for (let i; (i = Atomics.add(next, 0, 1)) < passes * list.length;) await work(list[i % list.length], n).catch(() => {}); };
        for (const p of list) if (name === "kotsubu") await work(p, 0).catch(() => {}); // warm
        if (!isMainThread) { Atomics.add(next, 1, 1), Atomics.notify(next, 1); while (Atomics.load(next, 1) < 100) Atomics.wait(next, 1, Atomics.load(next, 1), 50); await lane(0); process.exit(0); }
        else {
            let started, ended;
            if (name === "kotsubu") {
                const workers = Array.from({ length: cpus }, () => new Worker(new URL(import.meta.url), { argv: process.argv.slice(2), workerData: { name, next, temp } })); ended = Promise.all(workers.map(w => new Promise((done, no) => { w.once("exit", done), w.once("error", no); })));
                while (Atomics.load(next, 1) < cpus) await new Promise(done => setTimeout(done, 20));
                started = performance.now(), Atomics.store(next, 1, 100), Atomics.notify(next, 1);
            } else { if (name === "sharp-threads") sharp.concurrency(cpus); for (const p of list.slice(0, 40)) if (name !== "ffmpeg") await work(p, 0).catch(() => {}); started = performance.now(), ended = Promise.all(Array.from({ length: cpus }, (_, n) => lane(n))); }
            await ended; log(JSON.stringify(+(passes * list.length / (performance.now() - started) * 1000).toFixed(2)));
        }
    }
    if (isMainThread) rmSync(temp, { recursive: true, force: true }); process.exit(0);
}

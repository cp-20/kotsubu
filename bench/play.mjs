// The script of the front page: one real second with a tile for each picture, sliders between two pictures, and Kotsubu itself for one's own picture.
const find = (selector, root = document) => root.querySelector(selector), each = (selector, root = document) => [...root.querySelectorAll(selector)];

/* ---- One second ---- */
const ACROSS = 16, race = find(".race"), there = Number(race.dataset.tiles), rows = Math.ceil(there / ACROSS), again = find("#again");
const lanes = each(".lane", race).map(lane => {
    const wall = find(".wall", lane), n = Number(wall.dataset.n), tiles = Array.from({ length: n }, () => document.createElement("i"));
    wall.append(...tiles);
    return { wall, tiles, n, out: find(".n", lane), done: 0 };
});
/** All tiles are as large as they can be so that the first wall has room for all of its own. */
function layout() {
    const { clientWidth: w, clientHeight: h } = lanes[0].wall;
    let across = 4;
    while (across < 60 && w / across * Math.ceil(lanes[0].n / across) > h) across++;
    const side = w / across, gap = Math.max(2, side * .05);
    for (const { wall, tiles } of lanes) {
        const left = parseFloat(getComputedStyle(wall).paddingLeft) || 0, fit = Math.max(1, Math.floor((wall.clientWidth - left) / side + .02));
        tiles.forEach((tile, n) => { const i = n % there; Object.assign(tile.style, {
            width: `${side - gap}px`, height: `${side - gap}px`, left: `${left + n % fit * side}px`, bottom: `${Math.floor(n / fit) * side}px`,
            backgroundSize: `${ACROSS * 100}% auto`, backgroundPosition: `${i % ACROSS / (ACROSS - 1) * 100}% ${Math.floor(i / ACROSS) / (rows - 1) * 100}%`,
        }); });
    }
}
let run = 0;
function start() {
    const me = ++run, began = performance.now();
    for (const lane of lanes) { lane.done = 0; for (const tile of lane.tiles) tile.classList.remove("on"); }
    const step = now => {
        if (me !== run) return;
        const t = now - began;
        for (const lane of lanes) {
            const until = Math.floor(lane.n * Math.max(0, Math.min(1, t / 1000)));
            while (lane.done < until) lane.tiles[lane.done++].classList.add("on");
            lane.out.textContent = lane.done;
        }
        if (t < 1000) requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
}
layout(); addEventListener("resize", layout); again.hidden = false; again.addEventListener("click", start);
if (matchMedia("(prefers-reduced-motion: reduce)").matches) for (const { tiles } of lanes) for (const tile of tiles) tile.classList.add("on");
else { const picture = new Image(); picture.onload = picture.onerror = () => setTimeout(start, 300); picture.src = "wall.avif"; }

/* ---- Waiting ---- */
const sides = find(".sides"), calm = matchMedia("(prefers-reduced-motion: reduce)").matches, both = each(".side", sides).map(side => ({ side, end: Number(side.dataset.end), out: find(".n", side), bars: each(".bars i", side).map(bar => [bar, Number(bar.dataset.from), Number(bar.dataset.to)]) }));
function waited(ms) {
    for (const { side, end, out, bars } of both) {
        side.classList.toggle("there", ms >= end);
        out.textContent = `${(Math.min(ms, end) / 1000).toFixed(1)} s`;
        for (const [bar, from, to] of bars) bar.style.setProperty("--done", Math.max(0, Math.min(1, (ms - from) / (to - from))));
    }
}
let turn = 0;
function wait() {
    const me = ++turn, began = performance.now(), step = () => {
        if (me !== turn) return;
        const ms = performance.now() - began;
        waited(ms);
        if (both.some(({ end }) => ms < end)) requestAnimationFrame(step);
    };
    step();
}
// It begins when somebody sees the middle of it, and again with a click. Without motion, both pictures are there.
if (!calm && globalThis.IntersectionObserver) {
    waited(0);
    new IntersectionObserver((all, observer) => { if (all.some(one => one.isIntersecting)) { observer.disconnect(); wait(); } }, { rootMargin: "-45% 0px -45% 0px" }).observe(sides);
    sides.addEventListener("click", wait);
}

/* ---- Before and after ---- */
for (const slide of each(".slide")) find("input", slide).addEventListener("input", e => slide.style.setProperty("--at", `${e.target.value}%`));

/* ---- One's own picture ---- */
/** The package as npm has it, in a thread of its own. It compiles the modules from the network, as a browser does best. Safari needs other instructions first, see relaxed.mjs. */
const thread = `
RELAXED
const at = "https://cdn.jsdelivr.net/npm/kotsubu@VERSION/dist/";
async function load(name) {
    const answer = await fetch(at + "wasm/" + name + ".wasm");
    return knows() ? WebAssembly.compileStreaming(answer) : WebAssembly.compile(await withoutRelaxed(new Uint8Array(await answer.arrayBuffer())));
}
const open = async () => {
    const [{ compose }, { instantiate }, { joined }, core, ...wasm] = await Promise.all([import(at + "engine/compose.mjs"), import(at + "engine/instance.mjs"), import(at + "engine/links.mjs"), ...["core", "read-jpeg", "read-png", "read-webp", "read-gif", "read-svg", "avif-read", "heic", "write-webp", "avif-write"].map(load)]);
    const kinds = [{ reads: "jpeg" }, { reads: "png" }, { reads: "webp" }, { reads: "gif" }, { reads: "svg" }, { reads: "avif", module: "avifRead" }, { reads: "heic", module: "heic" }, { writes: "webp" }, { writes: "avif", module: "avif" }];
    return compose(kinds.map((kind, i) => ({ ...kind, wasm: wasm[i] })), list => joined(core, list.map(part => part.wasm)), part => () => instantiate(part.wasm));
};
let kotsubu;
onmessage = async ({ data: bytes }) => {
    try {
        kotsubu ??= open(); const { convert } = await kotsubu;
        if (!bytes) return;
        // This is the picture on the left if the browser can't show the file itself, without losses.
        if (bytes.show) return postMessage({ seen: (await convert(bytes.show, { width: 1549, height: 1549, lossless: true })).data });
        const options = { width: 1600, height: 1600, accept: "image/avif,image/webp", cpuMs: Infinity };
        // The first time has the start of the modules, too. The second one is what a warm Worker takes.
        await convert(bytes.slice(), options); const began = performance.now(), result = await convert(bytes, options);
        postMessage({ ...result, took: performance.now() - began });
    } catch (error) { postMessage({ error: error.message }); }
};`;
const drop = find(".drop"), say = find("b", drop), result = find(".result"), size = n => n < 1e6 ? `${(n / 1000).toFixed(n < 1e4 ? 1 : 0)} KB` : `${(n / 1e6).toFixed(1)} MB`;
let worker, file, shown = [];
const ready = () => worker ??= Object.assign(new Worker(URL.createObjectURL(new Blob([thread], { type: "text/javascript" })), { type: "module" }), { onerror: () => show({ error: "Kotsubu didn't load" }) });
// It starts to load when somebody gets close.
for (const event of ["pointerenter", "focusin"]) drop.addEventListener(event, () => { if (!worker) ready().postMessage(null); }, { once: true });
function show({ data, contentType, width, height, took, error, seen }) {
    if (!file) return;
    if (seen) { shown.push(find("img", result).src = URL.createObjectURL(new Blob([seen], { type: "image/webp" }))); return; }
    drop.classList.remove("busy");
    if (error) { say.textContent = error.replace(/\.$/, ""); result.classList.remove("on"); return; }
    for (const url of shown) URL.revokeObjectURL(url);
    const now = file, made = new Blob([data], { type: contentType }), [before, after] = each("img", result), [from, to] = each("b > i", result), less = 1 - data.length / file.size;
    // Most browsers can't show a HEIC file. Safari can, but below the other picture, it only shows a part of a large one. So the thread makes a picture of it.
    const other = async () => { before.onerror = null; worker.postMessage({ show: new Uint8Array(await now.arrayBuffer()) }); };
    shown = [file, made].map(blob => URL.createObjectURL(blob)); after.src = shown[1]; before.onerror = other; if (/hei[cf]$/.test(file.type)) { before.removeAttribute("src"); other(); } else before.src = shown[0];
    from.textContent = size(file.size); find("b > small", result).textContent = file.name === "iphone.heic" ? "iPhone" : "Yours"; to.textContent = size(data.length);
    find(".slide", result).style.setProperty("--ratio", width / height); find("#less").textContent = `${Math.max(0, Math.floor(100 * less))}%`; find("#what").textContent = `smaller, as ${contentType.split("/")[1].replace("+xml", "").toUpperCase().replace("WEBP", "WebP")} with ${width} × ${height} pixels`; find("#took").textContent = took < 1000 ? `${took.toFixed(took < 9.95 ? 1 : 0)} ms` : `${(took / 1000).toFixed(1)} s`;
    Object.assign(find("#save"), { href: shown[1], download: `${file.name.replace(/\.[^.]*$/, "")}.${contentType.split("/")[1].replace("jpeg", "jpg").replace("svg+xml", "svg")}` });
    say.textContent = "Drop another one"; result.classList.add("on"); drop.classList.add("small"); result.scrollIntoView({ block: "nearest", behavior: "smooth" });
}
async function take(chosen) {
    if (!chosen) return;
    file = chosen; say.textContent = "One moment"; drop.classList.add("busy"); ready().onmessage = e => show(e.data);
    const bytes = new Uint8Array(await chosen.arrayBuffer()); worker.postMessage(bytes, [bytes.buffer]);
}
find("input", drop).addEventListener("change", e => take(e.target.files[0]));
find(".phone button").addEventListener("click", async e => {
    ready(); say.textContent = "One moment"; drop.classList.add("busy");
    try { const answer = await fetch(e.currentTarget.dataset.from); if (!answer.ok) throw 0; take(Object.assign(await answer.blob(), { name: "iphone.heic" })); }
    catch { file = {}; show({ error: "That photo didn't load" }); }
});
for (const name of ["dragover", "dragleave", "drop"]) drop.addEventListener(name, e => { e.preventDefault(); drop.classList.toggle("over", name === "dragover"); if (name === "drop") take(e.dataTransfer.files[0]); });

// node bench/verify.mjs [--smoke | --every=N]: read every result with another program, and compare it with the source
//
// sharp (libvips) reads both files and makes the reference: the source in the size of the result,
// with its own Lanczos filter. The similarity is the mean SSIM of the brightness of all frames, in
// front of white, and also of black if something is transparent. Writes results.json, which has
// one line for each picture and is all that the report needs.
//
// Two things about drawings differ in librsvg, which sharp uses for them: it has other fonts, and
// it doesn't show the background of the whole drawing, as browsers do.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, statSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import sharp from "sharp";
import { folder, groups } from "./pictures.mjs";
import { scope, settings } from "./settings.mjs";

const { root, chosen: pictures } = scope();
const main = settings[0].id;

/** The background that an SVG file asks for */
const backgroundOf = svg => svg.toString().match(/<svg\s[^>]*?[\s;"']background(?:-color)?\s*:\s*([^;"']+)/)?.[1];

/** All frames as RGBA, in this size if there is one */
async function decode(data, size, background) {
    const options = { animated: true, ignoreIcc: true, limitInputPixels: false };
    let image = sharp(data, options).autoOrient();
    if (size) image = image.resize(size.w, size.h, { fit: "fill", kernel: "lanczos3", fastShrinkOnLoad: false });
    if (background) image = image.flatten({ background });
    const { pages = 1, delay = [], loop } = await sharp(data, options).metadata();
    const { data: raw, info } = await image.toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    const w = info.width, h = info.height / pages, frame = 4 * w * h;
    return { w, h, delay: pages > 1 ? delay : [], loop: pages > 1 ? loop : undefined, frames: Array.from({ length: pages }, (_, i) => raw.subarray(i * frame, (i + 1) * frame)) };
}

function brightness(pixels, behind) {
    const out = new Float64Array(pixels.length / 4);
    for (let i = 0, k = 0; i < out.length; i++, k += 4) {
        const a = pixels[k + 3] / 255;
        out[i] = a * (.299 * pixels[k] + .587 * pixels[k + 1] + .114 * pixels[k + 2]) + (1 - a) * behind;
    }
    return out;
}

/** The structural similarity (Wang et al., 2004) of squares of 7 × 7 pixels, or of the whole if it's smaller */
function similarity(a, b, w, h) {
    const side = Math.min(7, w, h), n = side * side, stride = w + 1, c1 = 2.55 ** 2, c2 = 7.65 ** 2;
    // Sums of everything above and to the left, so that each square takes four numbers
    const sums = Array.from({ length: 5 }, () => new Float64Array(stride * (h + 1)));
    const [sa, sb, saa, sbb, sab] = sums;
    for (let y = 0; y < h; y++) for (let x = 0, ra = 0, rb = 0, raa = 0, rbb = 0, rab = 0; x < w; x++) {
        const p = a[y * w + x], q = b[y * w + x], i = (y + 1) * stride + x + 1, up = i - stride;
        sa[i] = sa[up] + (ra += p); sb[i] = sb[up] + (rb += q);
        saa[i] = saa[up] + (raa += p * p); sbb[i] = sbb[up] + (rbb += q * q); sab[i] = sab[up] + (rab += p * q);
    }
    let total = 0;
    for (let y = side; y <= h; y++) for (let x = side; x <= w; x++) {
        const i = y * stride + x, up = i - side * stride, of = s => (s[i] - s[i - side] - s[up] + s[up - side]) / n;
        const p = of(sa), q = of(sb), vp = of(saa) - p * p, vq = of(sbb) - q * q, v = of(sab) - p * q;
        total += (2 * p * q + c1) * (2 * v + c2) / ((p * p + q * q + c1) * (vp + vq + c2));
    }
    return total / ((w - side + 1) * (h - side + 1));
}

function compare(a, b, w, h) {
    if (Buffer.compare(a, b) === 0) return 1;
    let clear = false;
    for (let i = 3; i < a.length && !clear; i += 4) clear = a[i] < 255 || b[i] < 255;
    const behind = clear ? [255, 0] : [255];
    return behind.reduce((sum, v) => sum + similarity(brightness(a, v), brightness(b, v), w, h), 0) / behind.length;
}

const sum = list => list.reduce((a, b) => a + b, 0);
const median = v => { const s = [...v].sort((a, b) => a - b), n = s.length; return n ? (s[n - 1 >> 1] + s[n >> 1]) / 2 : null; };
const { rows, empty, firsts, heaps, ...run } = JSON.parse(readFileSync(join(root, "measure.json")));
const own = Object.keys(run.engines).filter(id => run.engines[id].name.startsWith("Kotsubu")), wrong = [], results = {};
let checked = 0;
for (const p of pictures) {
    const source = readFileSync(join(folder, p.file)), svg = p.file.endsWith(".svg"), least = svg && source.includes("<text") ? .3 : .8;
    let reference;
    const measured = rows.filter(r => r.id === p.id && r.setting === main);
    assert.deepEqual(measured.map(r => r.engine).sort(), Object.keys(run.engines).sort(), "Missing or repeated measurement for " + p.id);
    for (const row of measured) {
        if (row.error) continue;
        const data = readFileSync(join(root, "outputs", row.engine, main, p.id));
        assert.equal(createHash("sha256").update(data).digest("hex"), row.sha256);
        const result = await decode(data);
        reference = reference?.w === result.w && reference.h === result.h ? reference : await decode(source, result, svg && backgroundOf(source));
        const differs = row.differs = [reference.frames.length !== result.frames.length && "frames", sum(reference.delay) !== sum(result.delay) && "duration", reference.loop !== result.loop && "repetitions"].filter(Boolean);
        if (reference.frames.length === result.frames.length)
            row.similarity = +(sum(reference.frames.map((f, i) => compare(f, result.frames[i], result.w, result.h))) / result.frames.length).toFixed(5);
        if (own.includes(row.engine) && (differs.length || row.similarity < least)) wrong.push(`${row.id}: ${differs.join(", ")} similarity ${row.similarity}`);
        checked++;
    }
}

// { setting: { picture: { engine: [milliseconds, bytes, similarity, what differs] or the error } } }
for (const row of rows) {
    const checks = row.differs ? [row.similarity ?? null, ...(row.differs.length ? [row.differs] : [])] : [];
    ((results[row.setting] ??= {})[row.id] ??= {})[row.engine] = row.error ?? [+median(row.cpu).toFixed(2), row.bytes, ...checks];
}
for (const [id, engine] of Object.entries(run.engines)) {
    const first = firsts.filter(f => f.engine === id).map(f => [f.cpu, results[main][f.id][id][0]]).filter(([, later]) => typeof later === "number");
    Object.assign(engine, { first: +median(first.map(([a, b]) => a - b)).toFixed(2), memory: Object.fromEntries(heaps.filter(h => h.engine === id).map(h => [h.group, h.bytes])) });
}
// What a request takes without a conversion, as the median of each group
const idle = Object.fromEntries(groups.map(g => [g.id, median(pictures.filter(p => p.group === g.id && empty[p.id]).map(p => median(empty[p.id])))]).filter(([, ms]) => ms != null).map(([id, ms]) => [id, +ms.toFixed(2)]));
// The list of pictures doesn't have the sizes of the files that fetch.mjs makes.
const sizes = Object.fromEntries(pictures.filter(p => p.from && results[main][p.id]).map(p => [p.id, statSync(join(folder, p.file)).size]));
const lines = (value, depth) => depth && value && typeof value === "object" && !Array.isArray(value)
    ? "{\n" + Object.entries(value).map(([k, v]) => JSON.stringify(k) + ":" + lines(v, depth - 1)).join(",\n") + "\n}" : JSON.stringify(value);
writeFileSync(join(root, "results.json"), lines({ ...run, empty: idle, settings, sizes, results }, 3) + "\n");
console.log(checked, "results checked");
if (wrong.length) { console.error("Look at these:\n" + wrong.join("\n")); process.exitCode = 1; }

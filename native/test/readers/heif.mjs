// Do our package and other programs show the same for AVIF and HEIC files? native/proofs/Spec has no definition of these
// formats. The pictures come from libaom, x265 (through ffmpeg) and libvips. The decoders of ffmpeg say what their samples are, and
// writers/heif.mjs puts them into files. Our own AVIF files have to look right in other programs, too.
import sharp from "sharp";
import { convert, metadata } from "../../../dist/node.mjs";
import { cut, partOf } from "../../../test/part.mjs";
import { all as profiles, profileWith } from "../../../test/properties/profiles.mjs";
import { alike, bySharp, check, compare, distances, each, encoded, ffmpegMovies, ffmpegPlanes, finish, fromPlanes, levels, lights, oursMoving, turned } from "./programs.mjs";
import { chance, forEachFrame, many, movie, ownChance, parts, pixels, pngFile } from "./sources.mjs";
import { alpha, colors, cropped, depth, fromAvif, fromStream, grid, heif, mirrored, orientTracks, rotated, size } from "./writers/heif.mjs";

const seed = Number(process.env.SEED ?? 1), random = chance(60 + seed), { one, often, between } = random;
// Our reader for AVIF and HEIC files has factors with 13 bits.
const inexact = 0.55;
const libheif = async files => (await bySharp(files, { animated: false })).map(found => found && { ...found, pixels: found.screens[0] });

/* ---- Files around pictures from libaom and x265 ---- */

// How many pixels share their colors, if there are any, and the bits of each sample
const layouts = {
    gray: [0, 0, 8], yuv420p: [2, 2, 8], yuv422p: [2, 1, 8], yuv444p: [1, 1, 8], gray10le: [0, 0, 10], yuv420p10le: [2, 2, 10], yuv422p10le: [2, 1, 10], yuv444p10le: [1, 1, 10],
    gray12le: [0, 0, 12], yuv420p12le: [2, 2, 12], yuv422p12le: [2, 1, 12], yuv444p12le: [1, 1, 12], gbrp: [1, 1, 8],
};
const spaces = { 0: "gbr", 1: "bt709", 6: "smpte170m", 9: "bt2020nc" };
const codecs = {
    // With x265, a picture has at least as many pixels as its largest block.
    hvc1: {
        format: "heic", encoder: "libx265", stream: "hevc", least: 32, layouts: Object.keys(layouts), read: fromStream,
        options: ({ wide, quality }) => ["-x265-params", `log-level=none:info=0:pools=none:frame-threads=1:ctu=32:hash=1:range=${wide ? "full" : "limited"}:${quality ? `crf=${quality}` : "lossless=1"}`],
    },
    // ffmpeg doesn't write RGB with libaom, but libvips does.
    av01: {
        format: "avif", encoder: "libaom-av1", stream: "avif", least: 1, layouts: Object.keys(layouts).slice(0, -1), read: fromAvif,
        options: ({ wide, matrix, quality, speed = 8 }) => ["-still-picture", "1", "-cpu-used", String(speed), "-crf", String(quality), ...quality ? [] : ["-aom-params", "lossless=1"],
            "-colorspace", spaces[matrix], "-color_range", wide ? "pc" : "tv", "-color_primaries", "bt709", "-color_trc", "iec61966-2-1"],
    },
};
const demuxers = { hevc: "hevc", avif: "mov" };

// A picture as an item for a file, and its planes. x265 says which sum they have. For 12 bits and a very low quality, ffmpeg gets
// another one, so nobody knows the right planes. Then there are none.
async function item(random, codec, w, h, info, rgb) {
    rgb ??= Buffer.from(pixels(random, w, h, { opaque: true }).filter((_, i) => i % 4 < 3));
    const { encoder, stream, read, options } = codecs[codec], [across, down, bits] = layouts[info.layout];
    const data = await encoded({ w, h, rgb }, encoder, info.layout, stream, options(info)), [{ planes, fault }] = await ffmpegPlanes([data], demuxers[stream], /mismatch/);
    if (fault === "mismatch") return null;
    if (fault) throw new Error(fault);
    return { ...read(data, across === 2 ? 3 - down : 3 * across, bits), planes };
}

// Tiles of the same size as a single picture, whose last row and column can be cut off
function joined(tiles, columns, tw, th, w, h, { layout }) {
    const [across, down] = layouts[layout], planes = across ? [[1, 1], [across, down], [across, down]] : [[1, 1]];
    let start = 0;
    return planes.flatMap(([x, y]) => {
        const [cw, ch] = [tw / x, th / y], from = start;
        start += cw * ch;
        return many(Math.ceil(h / y), row => many(Math.ceil(w / x), column => tiles[columns * Math.floor(row / ch) + Math.floor(column / cw)].planes[from + cw * (row % ch) + column % cw])).flat();
    });
}

// How each orientation is written: first the turns, then the mirror
const turns = { 1: [], 2: [mirrored(1)], 3: [rotated(2)], 4: [mirrored(0)], 5: [rotated(1), mirrored(0)], 6: [rotated(3)], 7: [rotated(3), mirrored(0)], 8: [rotated(1)] };

// A 'prem' reference means that the colors already include the alpha factor. White has the same samples as the mask.
async function premultiplied(random, codec, bits) {
    const { format } = codecs[codec], { between } = random, w = between(33, 49), h = between(33, 49), orientation = between(1, 8);
    const layout = bits === 8 ? "gray" : `gray${bits}le`, info = { layout, wide: true, matrix: 1, quality: 0 };
    const values = many(w * h, i => i < 256 ? i : random.some(256));
    const mask = await item(random, codec, w, h, info, Buffer.from(values.flatMap(a => [a, a, a])));
    const rgb = codec === "hvc1" && bits === 8;
    const picture = rgb ? await item(random, codec, w, h, { ...info, layout: "gbrp", matrix: 0 },
        Buffer.from(values.flatMap(a => [a, a >> 1, a >> 2]))) : mask;
    const items = [
        { type: codec, data: picture.data, properties: [size(w, h), depth(rgb ? 3 : 1, bits), colors(1, 13, rgb ? 0 : 1, true), picture.decoder, ...turns[orientation]], uses: { prem: [2] } },
        { type: codec, data: mask.data, properties: [size(w, h), depth(1, bits), mask.decoder, alpha, ...turns[orientation]], uses: { auxl: [1] }, hidden: true },
    ];
    const known = many(w * h, i => {
        const a = mask.planes[i] * 255 / (2 ** bits - 1);
        return rgb ? [...[2, 0, 1].map(channel => picture.planes[channel * w * h + i]), a] : [a, a, a, a];
    });
    return { file: heif(items, format), format, w, h, known, orientation, most: inexact,
        kind: `${format} with premultiplied alpha, ${bits} bits, orientation ${orientation}` };
}

// The alpha image has its own dimensions (HEIF, 6.9.1). Constant regions
// survive both enlargement and reduction. The two tiles have different levels.
async function scaledAlpha(random, bits) {
    const tiled = bits === 12, w = tiled ? 64 : 2 * random.between(16, 38), h = tiled ? 32 : 2 * random.between(12, 35);
    const top = 2 ** bits - 1;
    const info = { layout: bits === 8 ? "gray" : `gray${bits}le`, wide: true, matrix: 1, quality: 0 };
    const picture = await item(random, "av01", w, h, info, random.noise(3 * w * h));
    const items = [{ type: "av01", data: picture.data, properties: [size(w, h), depth(1, bits), picture.decoder, colors(1, 13, 1, true)] }];
    const [width, height] = bits === 8 ? [w / 2, h / 2] : [2 * w, 2 * h], across = tiled ? width / 2 : width;
    const opacity = [];
    if (tiled) items.push({ type: "grid", data: grid(1, 2, width, height), properties: [size(width, height), depth(1, bits), alpha],
        uses: { dimg: [3, 4], auxl: [1] }, hidden: true });
    for (const value of tiled ? [43, 201] : [117]) {
        const mask = await item(random, "av01", across, height, info, Buffer.alloc(3 * across * height, value));
        const properties = [size(across, height), depth(1, bits), mask.decoder];
        if (!tiled) properties.push(alpha);
        items.push({ type: "av01", data: mask.data, properties, uses: tiled ? {} : { auxl: [1] }, hidden: true });
        opacity.push(mask.planes[0] * 255 / top);
    }
    const known = many(w * h, i => {
        const a = opacity[tiled && i % w >= w / 2 ? 1 : 0], c = a * picture.planes[i] / top;
        return [c, c, c, a];
    });
    return { file: heif(items, "avif"), format: "avif", w, h, known, most: inexact,
        kind: `AVIF with ${width} × ${height} alpha, ${bits} bits` };
}

// Cut the last pixel from each row of a 4:2:2 picture. A half turn then puts
// the only pixel of the last pair at the start, by itself.
async function oddWidth(random, bits) {
    const w = 2 * random.between(17, 32), h = 2 * random.between(16, 24);
    const layout = bits === 8 ? "yuv422p" : `yuv422p${bits}le`, wide = random.often(50), matrix = random.one([1, 6, 9]);
    const { data, decoder, planes } = await item(random, "hvc1", w, h, { layout, wide, matrix, quality: 0 }, random.noise(3 * w * h));
    const properties = [size(w, h), depth(3, bits), decoder, colors(1, 13, matrix, wide), cropped(w, h, 0, 0, w - 1, h), rotated(2)];
    const light = fromPlanes(planes, w, h, { across: 2, down: 1, matrix, smooth: true, left: true }, levels(bits, wide));
    return { file: heif([{ type: "hvc1", data, properties }], "heic"), format: "heic", w: w - 1, h, known: light.filter((_, i) => i % w !== w - 1),
        orientation: 3, most: inexact, kind: `rotated ${layout} cropped to ${w - 1} × ${h}` };
}

// A file of its own random numbers, or null if nobody knows what it shows
async function file(random, codec) {
    const { some, one, often, between } = random, { format, least } = codecs[codec], layout = one(codecs[codec].layouts), [across, down, bits] = layouts[layout], wide = often(50), matrix = layout === "gbrp" ? 0 : one([1, 6, 9]);
    const info = { layout, wide, matrix, quality: often(60) ? 0 : between(1, 50), speed: between(6, 8) }, orientation = often(50) ? between(2, 8) : 1, tiled = often(20), clear = often(25), items = [];
    // x265 needs whole groups of pixels with the same color. AV1 permits a part at the edge.
    let [w, h] = [across, down].map(n => (n || 1) * between(Math.ceil(least / (n || 1)), 45)), samples;
    const heic = format === "heic";
    if (!heic && !tiled) {
        if (across === 2 && often(50)) w--;
        if (down === 2 && often(50)) h--;
    }
    const shared = [depth(across ? 3 : 1, bits), colors(1, 13, matrix, wide)];
    if (tiled) {
        const [rows, columns] = [between(1, 3), between(1, 3)], tiles = [];
        [w, h] = [[columns, across], [rows, down]].map(([count, n]) => 64 * count - (n || 1) * some(32 / (n || 1)));
        for (let i = 0; i < rows * columns; i++) tiles.push(await item(random, codec, 64, 64, info));
        if (tiles.includes(null)) return null;
        samples = joined(tiles, columns, 64, 64, w, h, info);
        items.push({ type: "grid", data: grid(rows, columns, w, h), properties: [size(w, h), ...shared], uses: { dimg: tiles.map((_, i) => i + 2) } },
            ...tiles.map(({ data, decoder }) => ({ type: codec, data, properties: [size(64, 64), ...shared, decoder], hidden: true })));
    } else {
        const picture = await item(random, codec, w, h, info);
        if (!picture) return null;
        samples = picture.planes;
        items.push({ type: codec, data: picture.data, properties: [size(w, h), ...shared, picture.decoder] });
    }
    // AVIF 2.2.3 allows offsets if the whole picture is also visible as a second item.
    const crop = often(40) && w > 2 && h > 2, offset = crop && (heic || !tiled && !clear && often(50));
    const x = offset ? (heic && across === 2 ? 2 * some(w >> 2) + 1 : some(w >> 1)) : 0, y = offset ? some(h >> 1) : 0;
    const width = crop ? between(1, w - x) : w, height = crop ? between(1, h - y) : h;
    const transforms = [...crop ? [cropped(w, h, x, y, width, height)] : [], ...turns[orientation]];
    if (!heic && (x || y)) items.push({ ...items[0], properties: [...items[0].properties] });
    items[0].properties.push(...transforms);
    // H.265 puts the color of 2 x 1 pixels where the left one is. That of 2 x 2 pixels can have another place, but phones have it in the middle.
    const light = fromPlanes(samples, w, h, { across, down, matrix, smooth: true, left: heic && across > down }, levels(bits, wide));
    if (clear) {
        // It needs as many bits as the colors.
        const { data, decoder, planes } = await item(random, codec, w, h, { layout: `gray${layout.match(/\d\dle$/) ?? ""}`, wide: true, matrix: 1, quality: 0 }), most = 2 ** bits - 1;
        items.push({ type: codec, data, properties: [size(w, h), depth(1, bits), decoder, alpha, ...transforms], uses: { auxl: [1] }, hidden: true });
        light.forEach((p, i) => p.forEach((v, j) => { p[j] = v * planes[i] / most; }));
    }
    const known = crop ? many(width * height, i => light[(y + Math.floor(i / width)) * w + x + i % width]) : light;
    return { file: heif(items, format), format, w: width, h: height, known, orientation, most: inexact,
        kind: `${format}: ${JSON.stringify(info)}${tiled ? ", tiles" : ""}${clear ? ", alpha" : ""}${crop ? `, crop ${[x, y, width, height]}` : ""}, orientation ${orientation}`, without: ["libheif"] };
}

/* ---- Parts of pictures ---- */

const shown = async (file, options) => sharp((await convert(file, { format: "png", ...options })).data).ensureAlpha().raw().toBuffer({ resolveWithObject: true });
const places = ({ one, some }) => [0, 1].map(() => one([0, 1, 0.5, some(1001) / 1000]));
const partAt = (w, h, x, y, [px, py], orientation) => partOf(w, h, x, y, Math.round(65536 * px) / 65536, Math.round(65536 * py) / 65536, orientation);

// A part without a reduction has the same pixels as the whole picture. Nobody decodes cells outside of it.
async function partsOf(files) {
    await each(files.map((about, i) => [about, i]), async ([{ file, w, h, orientation = 1, kind }, i]) => {
        const random = ownChance(seed, `part ${i}`), { data: whole, info: { width, height } } = await shown(file);
        for (let n = 0; n < 3; n++) {
            const [x, y] = [1 + random.some(width), 1 + random.some(height)], at = places(random);
            // Only the shape changes if the box is at least as large as the part.
            const [a, b] = [Math.ceil(8192 * Math.min(1, x / y)), Math.ceil(8192 * Math.min(1, y / x))], exact = partAt(width, height, a, b, at, 1);
            const { data, info } = await shown(file, { width: a, height: b, fit: "cover", position: { x: at[0], y: at[1] } });
            check(info.width === exact.w && info.height === exact.h && data.equals(cut(whole, width, exact)), `a part is different: ${kind}, ${w} × ${h} turned by ${orientation}, ${JSON.stringify([a, b, at, exact])}`, file);
        }
    });
    console.log(`parts of ${files.length} files`);
}

// Pictures of many cells, as phones make them, that get smaller. A part of one looks like the same part as a file with a clean aperture says it. Large reductions begin with the average
// of 2 × 2 or 4 × 4 pixels, and a part has to begin at one of these then, which is up to half a pixel of the result away.
async function partsOfGrids(codec, count) {
    const far = [];
    await each(many(count, i => i), async i => {
        const random = ownChance(seed, `grid ${codec} ${i}`), { between, one, often } = random, { format } = codecs[codec], layout = one(["yuv420p", "yuv420p", "yuv444p", "yuv420p10le"]), [across, , bits] = layouts[layout];
        const [rows, columns] = [between(9, 24), between(9, 24)], [w, h] = [64 * columns - 2 * random.some(16), 64 * rows - 2 * random.some(16)], orientation = between(1, 8);
        // Slopes that go on from one cell to the next, so that half a pixel doesn't matter much. With losses, because cells that share their data count as often as they are used.
        const wave = (at, n, period) => 128 + 100 * Math.sin(2 * Math.PI * at / n * period), kinds = 4, info = { layout, wide: true, matrix: 1, quality: 15 };
        const tiles = await Promise.all(many(kinds, k => item(random, codec, 64, 64, info, Buffer.from(many(64 * 64, p => [wave(p % 64, 64, 1), wave(Math.floor(p / 64), 64, 1), 60 * k + 30]).flat()))));
        const shared = [depth(across ? 3 : 1, bits), colors(1, 13, 1, true)], which = many(rows * columns, () => random.some(kinds));
        const all = (transforms, hidden) => ({ type: "grid", data: grid(rows, columns, w, h), properties: [size(w, h), ...shared, ...transforms], uses: { dimg: which.map(k => k + 2) }, hidden });
        // The last one is there for AVIF 2.2.3, as above.
        const build = transforms => heif([all(transforms), ...tiles.map(({ data, decoder }) => ({ type: codec, data, properties: [size(64, 64), ...shared, decoder], hidden: true })), all([])], format);
        const at = places(random), by = one([1, 1.5, 2, 3, 4, 7, 8, 9, 16]), [W, H] = orientation > 4 ? [h, w] : [w, h], x = Math.max(1, Math.floor(W * (often(50) ? 1 : 0.3 + random.some(70) / 100) / by)), y = Math.max(1, Math.floor(H * (often(50) ? 1 : 0.3 + random.some(70) / 100) / by));
        const part = partAt(w, h, x, y, at, orientation), about = `${format} with ${columns} × ${rows} cells, ${layout}, ${w} × ${h} turned by ${orientation} to ${x} × ${y} at ${at}, ${JSON.stringify(part)}`;
        const got = await shown(build(turns[orientation]), { width: x, height: y, fit: "cover", position: { x: at[0], y: at[1] } });
        const right = await shown(build([cropped(w, h, part.x, part.y, part.w, part.h), ...turns[orientation]]), { width: x, height: y, fit: "cover" });
        let sum = 0;
        for (let j = 0; j < got.data.length; j++) sum += Math.abs(got.data[j] - right.data[j]);
        const mean = sum / got.data.length;
        far.push(mean);
        check(got.info.width === Math.min(x, part.a) && got.info.height === Math.min(y, part.b) && got.data.length === right.data.length && mean < 5, `a part of a grid is different by ${mean}: ${about}`);
    });
    far.sort((a, b) => a - b);
    console.log(`parts of ${count} grids with ${codec}: ${far.filter(x => !x).length} are the same, and the others differ by ${far.at(-1).toFixed(2)} at most`);
}

/* ---- AVIF files from libvips ---- */

async function byVips() {
    const w = between(1, 70), h = between(1, 70), clear = often(50), rgba = pixels(random, w, h, { opaque: !clear }), lossless = clear || often(30), bitdepth = lossless ? 8 : one([8, 10, 12]);
    const options = { lossless, quality: between(1, 100), bitdepth, chromaSubsampling: one(["4:4:4", "4:2:0"]), effort: between(0, 4) };
    const image = sharp(rgba, { raw: { width: w, height: h, channels: 4 } }), data = await (clear ? image : image.removeAlpha()).avif(options).toBuffer();
    const about = { file: data, format: "avif", w, h, kind: `avif from libvips: ${JSON.stringify(options)}` };
    if (lossless) return { ...about, known: lights(rgba) };
    const [{ kind, planes }] = await ffmpegPlanes([data], "mov", /none/), [across, down, bits] = layouts[kind];
    // libheif repeats shared colors.
    return { ...about, known: fromPlanes(planes, w, h, { across, down, matrix: kind.startsWith("gbrp") ? 0 : 6, smooth: true }, levels(bits, true)), most: inexact, without: across > 1 ? ["libheif"] : [] };
}

/* ---- Animations ---- */

// Sequences from libaom. Round the end of each frame, even at half a millisecond.
async function sequences(count) {
    const rates = [[10, 1], [16, 1], [24, 1], [30000, 1001], [60000, 1001]];
    const files = await each(many(count, i => rates[i % rates.length]), async ([n, d]) => {
        const layout = one(Object.keys(layouts).slice(0, -1)), [across, down, bits] = layouts[layout], wide = often(50), matrix = one([1, 6, 9]), frames = between(2, 5);
        const [w, h] = [across, down].map(n => (n || 1) * between(8, 40)), rgb = Buffer.concat(many(frames, () => Buffer.from(pixels(random, w, h, { opaque: true }).filter((_, i) => i % 4 < 3))));
        const rate = `${n}/${d}`, end = i => Math.round(i * 1000 * d / n);
        const options = codecs.av01.options({ wide, matrix, quality: often(60) ? 0 : between(1, 50) }).slice(2), file = await encoded({ w, h, rgb, rate }, "libaom-av1", layout, "avif", options);
        const [{ planes }] = await ffmpegPlanes([file], "mov", /none/, frames);
        return { file, kind: `${frames} pictures at ${rate} with ${layout}, ${options.join(" ")}`, w, h, times: many(frames, i => end(i + 1) - end(i)),
            screens: parts([...planes], planes.length / frames).map(samples => fromPlanes(samples, w, h, { across, down, matrix, smooth: true }, levels(bits, wide))) };
    });
    let farthest = 0;
    const oriented = files.map(({ file }, i) => orientTracks(file, 1 + i % 8));
    for (const [i, result] of (await oursMoving(oriented)).entries()) {
        const { screens, error, times, w, h } = forEachFrame(result, files[i].times);
        const orientation = 1 + i % 8, file = oriented[i], { w: width, h: height, screens: known } = files[i];
        const kind = `${files[i].kind}, orientation ${orientation}`;
        const [across, down] = orientation > 4 ? [height, width] : [width, height];
        const about = await metadata(file);
        check(about.originalWidth === across && about.originalHeight === down && about.frames === known.length,
            `our package says something else about an animation: ${kind}`, file);
        const far = known.map((light, n) => distances(screens?.[n] && { w, h, pixels: screens[n] }, {
            w: across, h: down, pixels: turned(light, width, height, orientation),
        }) ?? { whole: 256, between: 256 });
        const most = Math.max(...far.flatMap(({ whole, between }) => [whole, between]));
        farthest = Math.max(farthest, most);
        check(most < inexact, `our package shows something else for an animation: ${kind}: ${error ?? most}`, file);
        check(screens?.length === known.length && String(times) === String(files[i].times), `our package shows it at other times: ${kind}: ${times}`, file);
    }
    console.log(`${count} animations from libaom. The farthest colors: ${farthest.toFixed(2)}`);
}

/* ---- Our own files ---- */

// Do AVIF results show the same as the lossless WebP results of the same conversions? Lossy ones only have about the same alpha and
// colors, where a still picture may be further away than an animation, whose alpha is exact. The two reduce animations in other ways, which can round a mean to the next level. libheif reads stills, and ffmpeg animations.
function meanDistance(a, b) {
    let sum = 0;
    for (let j = 3; j < a.length; j += 4) sum += (a[j] - b[j]) ** 2;
    return Math.sqrt(4 * sum / a.length);
}
// Pictures with a few pixels lose most of their alpha at a low quality. Of 9,000 random ones, 18 were farther away than the first part
// allows, all with a quality below 40, and the farthest one 1.31 times as far. Version 0.6.0 had 21 of them, up to 1.26 times.
const farthestAlpha = quality => (2 + 0.8 * (100 - quality)) * (quality < 40 ? 1.5 : 1);
// In a quarter of the frames, nothing changes.
function halting(film) {
    for (let i = 1; i < film.frames.length; i++) if (often(25)) {
        film.frames[i - 1].gone = 0;
        Object.assign(film.frames[i], { x: 0, y: 0, w: 1, h: 1, pixels: Buffer.alloc(4), gone: 0, blend: 1 });
    }
    return film;
}
async function results(count) {
    const files = await each(many(count, i => i), async i => {
        const source = pngFile(halting(movie(random, often(50) ? 1 : between(2, 7)))), options = often(50) ? { width: between(1, 40) } : {}, quality = often(50) ? 100 : between(1, 99);
        const [avif, webp] = await Promise.all(["avif", "webp"].map(format => convert(source, { ...options, format, quality: format === "avif" ? quality : 100 })));
        // Some sequences have a display matrix on both the color and alpha tracks.
        const orientation = webp.frames > 1 && i < count / 2 ? i % 8 + 1 : 1;
        const file = orientation === 1 ? Buffer.from(avif.data) : orientTracks(avif.data, orientation);
        return { file, webp: Buffer.from(webp.data), frames: webp.frames, quality, orientation, most: webp.frames > 1 && options.width ? 1 : 0 };
    });
    const all = files.map(({ file }) => file), moving = files.filter(({ frames }) => frames > 1), movies = (await ffmpegMovies(moving.map(({ file }) => file), "mov")).values();
    const [known, still, again] = await Promise.all([bySharp(files.map(({ webp }) => webp)), bySharp(all, { animated: false }), oursMoving(all)]);
    for (const [i, { file, quality, frames, orientation, most }] of files.entries()) {
        // A picture of an AVIF file takes some time.
        const { w, h, plays } = known[i], times = known[i].times.map(time => Math.max(1, time)), programs = frames > 1 ? { ffmpeg: movies.next().value } : { libheif: still[i] };
        const screens = orientation === 1 ? known[i].screens : known[i].screens.map(screen => Buffer.from(turned(parts([...screen], 4), w, h, orientation).flat()));
        for (const [name, result] of Object.entries({ ...programs, "our package": again[i] })) {
            const found = forEachFrame(result, times);
            const same = found?.screens?.length === frames && screens.every((screen, n) => quality === 100 && !most ? alike([screen], [found.screens[n]]) : screen.every((v, j) => (j % 4 < 3 ? quality < 100 || screen[j | 3] <= most : frames === 1 && quality < 100) || Math.abs(v - found.screens[n][j]) <= most))
                && (frames > 1 || quality === 100 || meanDistance(screens[0], found.screens[0]) < farthestAlpha(quality));
            check(same, `${name} shows something else for a result with ${frames} pictures, quality ${quality} and orientation ${orientation}: ${found?.error ?? ""}`, file);
            if (frames > 1) check(String(found?.times) === String(times), `${name} shows a result at other times: ${found?.times}, not ${times}`, file);
        }
        if (frames > 1) check(again[i].plays === plays, `our package plays a result ${again[i].plays} times, not ${plays}`, file);
    }
    console.log(`${count} AVIF results, ${moving.length} of them animations`);
}

// FFmpeg ignores color profiles, but what a file says about its colors must not change what FFmpeg makes of the samples. It takes those without losses for
// red, green and blue only next to the numbers of sRGB. All other programs here follow the profile, so they show something else.
const meanChange = (a, b) => many(a.length, i => Math.abs(a[i] - b[i])).reduce((sum, v) => sum + v, 0) / a.length;
async function profiled() {
    const w = 40, h = 24, frame = k => ({ x: 0, y: 0, w, h, pixels: Buffer.from(many(w * h, i => [6 * (i % w), 10 * Math.floor(i / w), 60 + 40 * k, 255]).flat()), delay: 100, unit: 1000, gone: 0, blend: 0 });
    const jobs = Object.entries(profiles).flatMap(([name, how]) => [1, 2].flatMap(count => [100, 80].map(quality => ({ name, how, quality, frames: many(count, frame) }))));
    const files = await each(jobs, async ({ how, quality, frames }) => Buffer.from((await convert(pngFile({ w, h, frames, plays: 0, profile: profileWith(how) }), { format: "avif", quality })).data));
    for (const [i, found] of (await ffmpegMovies(files, "mov")).entries()) {
        const { name, quality, frames } = jobs[i];
        const far = found?.screens.length === frames.length ? Math.max(...frames.map((frame, k) => meanChange(frame.pixels, found.screens[k]))) : Infinity;
        check(far <= (quality === 100 ? 0 : 2), `ffmpeg shows other colors with the profile ${name}, ${frames.length} pictures, quality ${quality}: ${far}`, files[i]);
    }
    console.log(`${files.length} AVIF results with ${Object.keys(profiles).length} profiles`);
}

// As many pixels as a source can have: twelve times the same tile, whose squares of 100 × 100 pixels have one color each
async function largest() {
    const squares = random.noise(3 * 100), side = 1000, info = { raw: { width: 10, height: 10, channels: 3 } };
    const tile = fromAvif(Buffer.from((await convert(await sharp(squares, info).resize(side, side, { kernel: "nearest" }).png().toBuffer(), { format: "avif", quality: 100 })).data));
    const tiles = many(12, () => ({ type: "av01", data: tile.data, properties: [size(side, side), tile.decoder], hidden: true }));
    const file = heif([{ type: "grid", data: grid(3, 4, 4 * side, 3 * side), properties: [size(4 * side, 3 * side), colors(1, 13, 0, true)], uses: { dimg: tiles.map((_, i) => i + 2) } }, ...tiles], "avif");
    const { originalWidth } = await metadata(file), { data } = await convert(file, { format: "png", width: 40 }), found = await sharp(data).removeAlpha().raw().toBuffer();
    const most = Math.max(...many(3 * 40 * 30, i => Math.abs(found[i] - squares[3 * (10 * (Math.floor(i / 120) % 10) + Math.floor(i / 3) % 10) + i % 3])));
    check(originalWidth === 4 * side && most <= 1, `the largest AVIF file is wrong by ${most}`, file);
    // Almost as many pixels as a result can have. Each square has 70 × 70 of them.
    const large = await convert(file, { format: "avif", width: 2800, quality: 80 }), seen = await sharp(large.data).removeAlpha().raw().toBuffer({ resolveWithObject: true });
    const far = Math.max(...many(3 * 40 * 30, i => Math.abs(seen.data[3 * (2800 * (35 + 70 * Math.floor(i / 120)) + 35 + 70 * (Math.floor(i / 3) % 40)) + i % 3] - squares[3 * (10 * (Math.floor(i / 120) % 10) + Math.floor(i / 3) % 10) + i % 3])));
    check(seen.info.width === 2800 && seen.info.height === 2100 && far <= 8, `the largest AVIF result is wrong by ${far}`, Buffer.from(large.data));
}

await largest();
await compare("AVIF files with resized alpha", await each([8, 10, 12], bits => scaledAlpha(ownChance(seed, bits), bits)), { libheif });
await compare("rotated 4:2:2 pictures", await each([8, 10, 12], bits => oddWidth(ownChance(seed, bits), bits)));
for (const [codec, count] of [["av01", 120], ["hvc1", 120]]) {
    await compare(`${codec} files with premultiplied alpha`, await each([8, 10, 12], bits => premultiplied(ownChance(seed, bits), codec, bits)));
    const files = (await each(many(count, i => i), i => file(ownChance(seed, i), codec))).filter(Boolean);
    check(files.length > 0.8 * count, `ffmpeg reads only ${files.length} of ${count} files with ${codec}`);
    await compare(`files with ${codec}`, files, { libheif });
    await partsOf(files);
    await partsOfGrids(codec, 60);
}
await compare("AVIF files from libvips", await each(many(100, () => 0), byVips), { libheif });
await sequences(40);
await results(150);
await profiled();
finish();

// Files for the rules that random ones rarely reach: how to recognize a format, how to shorten a drawing, which of two files is smaller, and
// what to do when memory runs out. Each has a name, the file, an operation and its options.
import sharp from "sharp";
import { animated, apngOf, flatJpeg, movie as colored, png, riff, svg } from "../../test/inputs.mjs";
import { gifOf, random, randomGif } from "../../test/screens.mjs";
import { kinds as above, MiB, small as eight } from "../../test/large-files.mjs";
import { source } from "../../test/memory-cases.mjs";
import { moving } from "./films.mjs";

const text = (...parts) => Buffer.from(parts.join("")), space = 'xmlns="http://www.w3.org/2000/svg"';
const shape = '<rect width="9" height="9" fill="#f00"/>', drawing = `<svg ${space} width="20" height="10">${shape}</svg>`;
const prefixed = `<a:svg xmlns:a="http://www.w3.org/2000/svg" width="20" height="10"><a:rect width="9" height="9"/></a:svg>`;
const type = '<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd"';

const heads = [
    drawing, " \n\r\t" + drawing, "\ufeff" + drawing, "\ufeff\ufeff" + drawing, "\v" + drawing, prefixed, "<svg/>", "<svg>", "<svg", "<svg\n/>", "<svg[/>", "<:svg/>", "<a:svg/>", "<a-svg/>", "<xsvg/>", "<svgs/>", "<SVG/>", "<a:b:svg/>",
    `<!-- a > b -->${drawing}`, `<!---->${drawing}`, `<!-->${drawing}`, `<!--->${drawing}`, `<!-- ${drawing} -->`, `<!-- ->${drawing}`, `<!-- --${drawing}`, `<?xml version="1.0"?>${drawing}`, `<?>${drawing}`, `<??>${drawing}`, `<?a > ?>${drawing}`, `<?a ${drawing}`,
    `${type}>${drawing}`, `<!DOCTYPE svg>${drawing}`, `<!DOCTYPE  \n svg>${drawing}`, `<!DOCTYPEsvg>${drawing}`, `<!DOCTYPE a:svg>${drawing}`, `<!DOCTYPE html>${drawing}`, `<!doctype svg>${drawing}`, "<!DOCTYPE svg>", "<!DOCTYPE svg", `<!DOCTYPE svg`, `<!DOCTYPE >${drawing}`,
    `<!DOCTYPE svg [ <!ENTITY a "]>"> ]>${drawing}`, `<!DOCTYPE svg [ <!-- ]> " --> <?a ]> ?> <!ENTITY a '"'> ] >${drawing}`, `<!DOCTYPE svg [ ${drawing}`, `<!DOCTYPE svg[]>${drawing}`, `<!DOCTYPE svg "${drawing}`, `<!DOCTYPE svg><!DOCTYPE svg>${drawing}`,
    `<html>${drawing}</html>`, `text ${drawing}`, "<", "< svg/>", "", "a", "BM", "GI", "GIF87a", "GIF89a", "GIF88a", "GIF89b", "RIFF1234WEBP", "RIFF1234WEB", "RIFF1234WAVE", "II*\0", "MM\0*", "II+\0", "MM\0+", "MM*\0", "II\0*",
].map((head, i) => [`head ${i}`, text(head)]);

const box = (size, ...names) => { const all = Buffer.concat([Buffer.alloc(4), text("ftyp", ...names)]); all.writeUInt32BE(size === undefined ? all.length : size); return all; };
const long = (size, ...names) => { const all = Buffer.concat([Buffer.from([0, 0, 0, 1]), text("ftyp"), Buffer.alloc(8), text(...names)]); all.writeBigUInt64BE(BigInt(size), 8); return all; };
const brands = [
    box(undefined, "avif", "\0\0\0\0"), box(undefined, "avis", "\0\0\0\0", "mif1"), box(undefined, "mif1", "\0\0\0\0", "avif"), box(undefined, "mif1", "\0\0\0\0", "heic"), box(undefined, "heix", "\0\0\0\0"), box(undefined, "hevc", "\0\0\0\0"), box(undefined, "hevx", "\0\0\0\0"),
    box(undefined, "isom", "avif", "mp41"), box(undefined, "isom", "\0\0\0\0", "mp41"), box(16, "mif1", "\0\0\0\0", "avif"), box(0, "mif1", "\0\0\0\0", "avif"), box(8, "avif", "\0\0\0\0"), box(1e9, "mif1", "\0\0\0\0", "avif"), box(undefined, "avif"), box(19, "isom", "\0\0\0\0", "avif"),
    long(28, "mif1", "\0\0\0\0", "avif"), long(24, "mif1", "\0\0\0\0", "avif"), long(2n ** 63n, "mif1", "\0\0\0\0", "avif"), long(28, "mif1", "avif", "heic"), long(28, "\0\0\0\0"),
].map((file, i) => [`brand ${i}`, file]);

// The first marker of a JPEG file can have more bytes FF in front of it.
const small = flatJpeg(40, 30, {}), more = Buffer.from([255, 255, 255]);
const jpegs = [small, Buffer.concat([more, small]), small.subarray(1), small.subarray(0, 2), small.subarray(0, 3), Buffer.concat([small.subarray(0, 2), Buffer.alloc(1), small]), Buffer.alloc(9, 255)].map((file, i) => [`start of a JPEG file ${i}`, file]);
const pngs = [4, 7, 8, 30].map(n => [`the first ${n} bytes of a PNG file`, png().subarray(0, n)]);

// Drawings that get shorter by a rule, and those that a rule leaves alone
const open = `<svg ${space} width="20" height="10"`, red = 'fill="#ff0000"', again = `<rect width="3" height="3" ${red}/><circle r="4" ${red}/><path d="M0 0h9v9z" fill="#00ff01"/>`;
const drawings = [
    `${open}>${again}</svg>`, `${open} fill="#123456">${again}</svg>`, `${open}><g>${again}</g></svg>`, `${open}><g ${red}><rect width="3" height="3" ${red}/></g><path d="M0 0h9v9z" ${red}/></svg>`, `${open}>${again}<path d="M1 1h3v3z"/></svg>`, `${open}>  ${again.replaceAll("><", ">\n\t <")}  </svg>`,
    `${open}><rect id="a" width="3" height="3" ${red}/>${again}</svg>`, `${open}><rect class="a" width="3" height="3" ${red}/>${again}</svg>`, `${open}><rect style="fill:#ff0000" width="3" height="3"/>${again}</svg>`, `${open}><text x="1" y="9">a   b</text>${again}</svg>`,
    `${open} xmlns:xlink="http://www.w3.org/1999/xlink" xml:space="preserve">${again}</svg>`, `${open}><svg>${again}</svg></svg>`, `${open}><rect width="3" height="3" fill="#AAbbCc"/><rect width="3" height="3" stroke="#aAbBcC"/><rect width="3" height="3" fill="#aabbcd"/></svg>`,
    `${open}><path d="M0 0h9v9z" fill="#ff0000"/><path d="M1 0h9v9z" fill="#00f"/><path d="M2 0h9v9z" fill="#00f"/><path d="M3 0h9v9z" fill="#ff0000"/></svg>`, `${open}><path d="M0 0h9v9z" fill="#ff0000"/><path d="M1 0h9v9z" fill="#0000fe"/></svg>`,
    `${open}><path d="M0 0h9v9z" fill="red"/><path d="M1 0h9v9z" fill="red"/></svg>`, `${open}><line x1="1" x2="9" y1="3" y2="9" stroke="#ff0000"/>${again}</svg>`, `${open}><rect width="3" height="3" fill="url(#ff0000)"/>${again}</svg>`, `${open}><title>It's</title>${again}</svg>`,
    `${open}>${again}<!-- é --></svg>`, `${open} font-family="é">${again}</svg>`, `${open} font-family="a'b">${again}</svg>`, `${open} font-family="a&amp;b">${again}</svg>`, `${open}>${again.repeat(400)}</svg>`, `${open}>${again.repeat(600)}</svg>`, `${open}>${again.repeat(800)}</svg>`, `${open}><script>noop()</script>${again}</svg>`, `${open}><ellipse rx="3" ry="4" ${red}/>${again}</svg>`,
].map((drawing, i) => [`drawing ${i}`, text(drawing)]);

// A picture that is as small as it can be, and lots of data that nobody needs behind it: another format can win, or not.
const sized = [svg, png(1, 1), png(5, 5), png(90, 70, true), small].map((file, i) => [`size ${i}`, file]);
// The first ones of these fit into the memory, and the last ones don't.
const large = [[1500, 1500], [2000, 2000], [2400, 2000], [2800, 2400], [3200, 2400], [3600, 2700], [4000, 3000], [5000, 4000]].map(([w, h]) => [`progressive, ${w} × ${h}`, flatJpeg(w, h, { progressive: true, sampling: [[1, 1], [1, 1], [1, 1]] })]);

// JPEG files with noise and simple codes, so that they can get shorter. Comments of any length fill them up to some size.
const noise = (w, h, quality) => { let n = 1; return sharp(Buffer.from(Array.from({ length: 3 * w * h }, (_, i) => 90 + i % 97 + (n = n * 48271 % 0x7fffffff) % 30)), { raw: { width: w, height: h, channels: 3 } }).jpeg({ quality, optimizeCoding: false }).toBuffer(); };
const comment = length => { const part = Buffer.alloc(length); part.writeUInt32BE(0xfffe0000 + length - 2); return part; };
const filled = (file, size) => { const parts = []; for (let rest = size - file.length; rest; rest -= parts.at(-1).length) parts.push(comment(rest > 65000 ? 60000 : rest)); return Buffer.concat([file.subarray(0, 2), ...parts, file.subarray(2)]); };
// A new file for `worst` has more than 90,001 bytes for the large one.
const wasteful = await noise(200, 150, 60), larger = await noise(540, 420, 60), worst = { format: "jpeg", quality: 100 };
const packed = [wasteful, larger, await noise(340, 260, 60), ...[70_000, 70_001, 90_000, 90_001].map(size => filled(larger, size))].map(file => [`a JPEG file with ${file.length} bytes and simple codes`, file]);
const efforts = ["balanced", "fast", "small"].map(effort => ({ effort })), exactly = { lossless: true };

// What a header lets through, and what becomes of pictures of each kind. A request without one has null, and "" in Go.
const headers = [
    null, "*/*", "image/webp", "image/avif,image/webp,image/apng,image/svg+xml,image/*,*/*;q=0.8", " Image/WebP ; Q = 0.1 , */*", "image/webp;q=0", "image/webp;q=0.00", "image/webp;q=0.01", "image/webp;q=0,image/webp", "image/webp;a=b;q=0",
    "image/jpeg;q=0", "image/png;q=0", "image/png;q=0,image/jpeg;q=0", "image/png;q=0,image/jpeg;q=0,image/webp", "image/jpeg;q=0,image/svg+xml;q=0", "image/webp,image/jpeg;q=0,image/svg+xml;q=0", "image/*;q=0,*/*;q=0", "image", ",;,",
].map(accept => ({ accept }));
const movie = await sharp(Buffer.concat([1, 2, 3].map(i => Buffer.alloc(40 * 30 * 3, 70 * i))), { raw: { width: 40, height: 90, channels: 3, pageHeight: 30 } }).gif().toBuffer();
const kinds = [["a photo", wasteful], ["a large photo", filled(wasteful, 70_001)], ["a small file", sized[3][1]], ["an animation", movie], ["a drawing", drawings[0][1]], ["a drawing that is shorter than its pixels", text(`<svg ${space} width="900" height="700"><circle cx="400" cy="300" r="290" ${red}/><path d="M0 0L900 650" stroke="#0000ff"/></svg>`)], ["a drawing with a script", text(`${open}><script>noop()</script>${again}</svg>`)], ["a file that is too large", large.at(-1)[1]]];

// Hills with some noise, flat areas with a few colors, and a round shape on nothing
const painted = (w, h, channels, color) => sharp(Buffer.from(Array.from({ length: w * h }, (_, i) => color(i % w, Math.floor(i / w))).flat().map(v => Math.max(0, Math.min(255, Math.round(v))))), { raw: { width: w, height: h, channels } });
const hills = painted(420, 310, 3, (x, y) => [0, 1, 2].map(c => 120 + 60 * Math.sin(x / 31 + c) + 40 * Math.cos(y / 23) + (x * 7919 + y * 104729 + c * 31) % 13)), flat = painted(400, 300, 3, (x, y) => (x >> 6) + (y >> 5) & 1 ? [250, 250, 250] : [30, 90 + 20 * (y >> 6), 200]);
const round = painted(300, 300, 4, (x, y) => [90 + x / 3, 200 - y / 2, 40 + (x * y) % 9, 255 * (Math.hypot(x - 150, y - 150) < 120)]), lines = painted(360, 240, 3, (x, y) => (x * 3 + y * 5) % 37 < 4 || y % 40 === 0 ? [20, 20, 20] : [255, 255, 255]);
const stills = [["hills", await hills.clone().jpeg({ quality: 92 }).toBuffer()], ["hills with whole colors", await hills.clone().jpeg({ quality: 90, chromaSubsampling: "4:4:4" }).toBuffer()], ["hills in P3", await hills.clone().withIccProfile("p3").jpeg({ quality: 88 }).toBuffer()], ["hills without losses", await hills.clone().png().toBuffer()], ["flat areas", await flat.png().toBuffer()], ["a round shape", await round.png().toBuffer()], ["lines", await lines.png().toBuffer()]];

// Animations of each kind, also with a picture that isn't a frame, with data behind the frames, and damaged ones. Then single frames of them.
const rows = color => Buffer.concat(Array.from({ length: 7 }, () => Buffer.concat([Buffer.alloc(1), Buffer.alloc(36, Buffer.from(color))])));
const steps = [[255, 0, 0, 255], [0, 0, 255, 128], [0, 9, 0, 255]].map((color, i) => ({ w: i ? 5 : 9, h: i ? 4 : 7, x: i, y: i, delay: 1, unit: 10, gone: i, blend: 0, rows: rows(color).subarray(0, i ? 4 * 21 : undefined) }));
const cells = await Promise.all([10, 200].map(v => sharp({ create: { width: 24, height: 16, channels: 4, background: { r: v, g: 90, b: 30, alpha: v > 99 ? 0.5 : 1 } } }).webp({ lossless: true }).toBuffer()));
const turned = Buffer.concat([animated(24, 16, cells, 50, [40, 30], [10, 8]), riff("EXIF", Buffer.from("49492a0008000000010012010300010000000600000000000000", "hex"))]);
turned[20] |= 8;
turned.writeUInt32LE(turned.length - 8, 4);
const films = [["GIF", colored()], ...[1, 2, 3, 4, 5, 6].map(seed => { const { w, h, colors, frames } = randomGif(random(seed)); return [`GIF ${seed}`, gifOf(w, h, colors, frames)]; }), ["WebP", turned],
    ["PNG", apngOf(9, 7, { frames: steps })], ["PNG in pieces", apngOf(9, 7, { frames: steps, size: 5 })], ["PNG with another picture", apngOf(9, 7, { frames: steps, poster: rows([9, 9, 9, 255]) })],
    ["PNG with one frame", apngOf(9, 7, { frames: steps.slice(0, 1) })]];
const cutFilms = films.flatMap(([name, file]) => [0.3, 0.6, 0.9].map(part => [`${name}, ${part}`, file.subarray(0, Math.floor(file.length * part))]));

export const rules = [
    ...films.flatMap(([name, file]) => [0, 1, 2, 99].flatMap(frame => [...["webp", "png", "jpeg", "avif"].map(format => ({ format })), { width: 7, quality: 80 }, { accept: "image/avif,image/webp" }, { format: "webp", dpr: 2, width: 5 },
        // Also cut to a shape, for turned files, too
        { width: 7, height: 5, fit: "cover", position: { x: 0.2, y: 1 } }, { width: 3, height: 9, fit: "cover", position: { y: 0.3 }, dpr: 2.5, format: "png" }, { width: 900, height: 200, fit: "cover", dpr: 4, accept: "image/avif,image/webp" }]
        .flatMap(options => ["convert", "optimize"].map(operation => [`frame ${frame} of ${name}`, file, operation, { ...options, frame }])))),
    ...cutFilms.flatMap(([name, file]) => [0, 1, 5].flatMap(frame => ["convert", "optimize"].map(operation => [`frame ${frame} of ${name}`, file, operation, { frame }]))),
    ...[["a photo", wasteful], ["a drawing", drawings[0][1]], ["a PNG file", png()]].flatMap(([name, file]) => ["convert", "optimize", "metadata"].map(operation => [`a frame of ${name}`, file, operation, { frame: 1 }])),
    ["a wrong frame", wasteful, "convert", { frame: -1 }],
    ...packed.flatMap(([name, file]) => efforts.flatMap(effort => [worst, exactly, { ...exactly, width: 100 }, { ...exactly, format: "png" }, { ...worst, format: "baseline-jpeg" }, { quality: 30 }].map(options => [name, file, "optimize", { ...options, ...effort }]))),
    // How long it may take
    ...packed.flatMap(([name, file]) => [0.1, 5, 7.35, 9.96, 10, 12.4, 12.5, 50, Infinity].flatMap(cpuMs => [{ ...worst, cpuMs }, { ...exactly, cpuMs }, { ...worst, effort: "small", cpuMs }].map(options => [name, file, "optimize", options]))),
    ...stills.flatMap(([name, file]) => [0.1, 1, 3, 5, 7.5, 15, 20, 50, Infinity].flatMap(cpuMs => [{}, { effort: "small" }, { lossless: true }].map(more => [name, file, "convert", { accept: "image/avif,image/webp", cpuMs, ...more }]))),
    ...stills.slice(0, 4).flatMap(([name, file]) => [[40, 2], [33, 1.5], [5000, 2], [3000, 2.5], [undefined, 3], [20, 0.5]].flatMap(([width, dpr]) => [{}, { quality: 60 }, { format: "avif" }, { accept: "image/avif,image/webp" }].map(more => [name, file, "convert", { ...more, width, dpr }]))),
    // What callers can say
    ...stills.flatMap(([name, file]) => [undefined, "fast", "balanced", "small", "high"].flatMap(effort => [{ accept: "image/avif,image/webp" }, { lossless: true, width: 90 }].map(more => [name, file, "convert", { ...more, effort, plain: true }]))),
    ...packed.flatMap(([name, file]) => [undefined, "fast", "balanced", "small"].flatMap(effort => [worst, exactly].map(options => [name, file, "optimize", { ...options, effort, plain: true }]))),
    ...[1e-5, 1e12].map(cpuMs => ["unusual times", wasteful, "convert", { width: 40, cpuMs }]),
    // How much smaller a new file has to be
    ...Array.from({ length: 20 }, (_, i) => ["a JPEG file with a long comment", filled(wasteful, 20_000), "optimize", { format: "jpeg", quality: 5 * i + 5, effort: "small" }]),
    [packed[0][0], wasteful.subarray(0, 9000), "optimize", exactly], [packed[0][0], Buffer.concat([more, wasteful]), "optimize", exactly],
    ...kinds.flatMap(([name, file]) => headers.flatMap(header => [[name, file, "optimize", header], ...name.includes("too large") ? [] : [[name, file, "convert", { ...header, quality: 80, width: 30 }], [name, file, "optimize", { ...header, quality: "auto" }], [name, file, "optimize", { ...header, ...exactly }], [name, file, "convert", { ...header, quality: 100 }]]])),
    ...["image/png;q=0", "*/*", "image/webp", "image/avif"].flatMap(accept => Array.from({ length: 100 }, (_, i) => ["each quality", wasteful, "convert", { accept, quality: i + 1, width: 40 }])),
    ...["webp", "png", "jpeg", "baseline-jpeg", "avif", "svg"].flatMap(format => ["convert", "optimize"].flatMap(operation => [["a photo", wasteful], ["a drawing", drawings[0][1]], ["an animation", movie]].map(([name, file]) => [name, file, operation, { format, quality: "auto" }]))),
    // Only the header
    ...headers.flatMap(({ accept }) => [["a photo", wasteful], ["an animation", movie]].flatMap(([name, file]) => [[name, file, "convert", { accept }], [name, file, "optimize", { accept, width: 50 }]])),
    ["options that don't fit", wasteful, "convert", { format: "webp", accept: "image/webp" }], ["options that don't fit", wasteful, "metadata", { accept: "image/webp" }], ["options that don't fit", wasteful, "metadata", { format: "webp" }], ["options that don't fit", wasteful, "convert", { format: "auto" }], ["options that don't fit", wasteful, "optimize", { format: "auto", accept: "image/webp" }], ["options that don't fit", wasteful, "metadata", { quality: "auto" }], ["options that don't fit", wasteful, "convert", { format: "simple" }],
    ...[...heads, ...brands, ...jpegs, ...pngs].flatMap(([name, file]) => [[name, file, "metadata", {}], [name, file, "optimize", { format: "svg" }]]),
    ...drawings.flatMap(([name, file]) => [[name, file, "optimize", { format: "svg" }], [name, file, "optimize", { format: "png", quality: 90 }], [name, file, "convert", {}], [name, file, "convert", { quality: 100, width: 90 }], [name, file, "metadata", {}]]),
    ...sized.flatMap(([name, file]) => ["webp", "png", "jpeg"].flatMap(format => [[name, file, "optimize", { format }], [name, file, "optimize", { format, width: 3 }], ...[{}, { width: 1 }, { height: 1 }, { width: 41, height: 7 }, { width: 8192, height: 13 }].map(bounds => [name, file, "metadata", bounds])])),
    ...large.flatMap(([name, file]) => [[name, file, "convert", { width: 300 }], [name, file, "convert", { format: "avif", quality: 40 }], [name, file, "optimize", {}], [name, file, "metadata", { width: 777, height: 555 }]]),
    ...["convert", "optimize"].flatMap(operation => ["webp", "png", "jpeg", "baseline-jpeg", "avif", "svg"].flatMap(format => ["auto", true, false].map(lossless => [`lossless ${lossless} as ${format}`, sized[3][1], operation, { format, lossless }]))),
    // Planes with both kinds of colors, pixels, transparent ones, a color profile, and pictures for which WebP is shorter than AVIF
    ...stills.flatMap(([name, file]) => [{ format: "avif" }, { format: "avif", quality: 100 }, { format: "avif", quality: 30, colors: "fine", effort: "small" }, { format: "avif", quality: 95, colors: "simple", effort: "fast" }, { format: "avif", quality: "auto", width: 111 },
        ...[80, "auto"].flatMap(quality => [{}, { effort: "small" }, { height: 90 }].map(more => ({ accept: "image/avif,image/webp", quality, ...more })))].map(options => [name, file, "convert", options])),
    // A part of each kind, one with the shape of the whole, and one where the screen counts as less dense
    ...[...kinds, ...drawings.slice(0, 3), ...stills.slice(0, 3), ...moving.slice(0, 6)].flatMap(([name, file]) => [{ width: 30, height: 30 }, { width: 30, height: 20, position: { x: 0.2, y: 0.9 } }, { width: 8192, height: 16, dpr: 2 }, { width: 40, height: 30 }, { width: 7, height: 90, dpr: 1.5, position: { x: 1 } }].flatMap((options, i) =>
        ["convert", "optimize", "metadata"].map(operation => [name + ", a part", file, operation, { ...options, fit: "cover", ...operation !== "metadata" && i % 2 && { accept: "image/avif,image/webp" } }]))),
    [drawings[0][0] + ", a part", drawings[0][1], "optimize", { format: "svg", width: 9, height: 40, fit: "cover" }], [drawings[0][0], drawings[0][1], "convert", { width: 9, height: 40, position: { x: 0 } }],
    ...moving,
    // This only fits with ways that need less memory.
    ["an animation of the largest size", source("fullDeepMovie", 1448, 1448), "convert", { width: 1447, quality: 100 }],
    ["too much", Buffer.alloc((32 << 20) + 1, "BM"), "convert", {}],
    // Just above 8 MiB, because all of these files are in one list
    ["a large JPEG file", above.jpeg[1](8.5 * MiB), "convert", { width: 200 }],
    ...Object.entries(eight).map(([kind, make]) => [`a large ${kind} file`, make(8.5 * MiB), "convert", { width: 20 }]),
];

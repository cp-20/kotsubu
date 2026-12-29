// Files for the rules that random ones rarely reach: how to recognize a format, how to shorten a drawing, which of two files is smaller, and
// what to do when memory runs out. Each has a name, the file, an operation and its options.
import { flatJpeg, png, svg } from "../../test/inputs.mjs";
import { source } from "../../test/memory-cases.mjs";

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

export const rules = [
    ...[...heads, ...brands, ...jpegs, ...pngs].flatMap(([name, file]) => [[name, file, "metadata", {}], [name, file, "optimize", { format: "svg" }]]),
    ...drawings.flatMap(([name, file]) => [[name, file, "optimize", { format: "svg" }], [name, file, "optimize", { format: "png", quality: 90 }], [name, file, "convert", {}], [name, file, "convert", { quality: 100, width: 90 }], [name, file, "metadata", {}]]),
    ...sized.flatMap(([name, file]) => ["webp", "png", "jpeg"].flatMap(format => [[name, file, "optimize", { format }], [name, file, "optimize", { format, width: 3 }], ...[{}, { width: 1 }, { height: 1 }, { width: 41, height: 7 }, { width: 8192, height: 13 }].map(bounds => [name, file, "metadata", bounds])])),
    ...large.flatMap(([name, file]) => [[name, file, "convert", { width: 300 }], [name, file, "optimize", {}], [name, file, "metadata", { width: 777, height: 555 }]]),
    ...["convert", "optimize"].flatMap(operation => ["webp", "png", "jpeg", "baseline-jpeg", "avif", "svg"].flatMap(format => ["auto", true, false].map(lossless => [`lossless ${lossless} as ${format}`, sized[3][1], operation, { format, lossless }]))),
    // This only fits with ways that need less memory.
    ["an animation of the largest size", source("fullDeepMovie", 1448, 1448), "convert", { width: 1447, quality: 100 }],
    ["too much", Buffer.alloc((8 << 20) + 1, "BM"), "convert", {}],
];

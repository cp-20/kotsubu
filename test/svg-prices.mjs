// SVG files that use one thing as often as they can. Everything has a price (native/svg/work.h), and a file is refused once the
// sum is worth 4 seconds of a laptop. So the time until then shows how wrong a price is:
//
//   node test/svg-prices.mjs [PART/COUNT] [NAME...]
//
// All kinds take about 20 minutes. It fails for those that take much longer than their price.
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "node:url";
import sharp from "sharp";
import { convert } from "kotsubu";
import { chance } from "../native/test/readers/sources.mjs";
import * as worst from "../native/test/readers/writers/worst.mjs";

// A drawing with this content, which is used 2^24 times: each group has two links to the one before. Definitions can come first,
// in front of a "|".
const many = (n, make) => Array.from({ length: n }, (_, i) => make(i)).join("");
export function repeated(content, side) {
    const [before, leaf] = content.includes("|") ? content.split("|") : ["", content];
    const links = many(24, i => `<g id="u${i + 1}"><use href="#u${i}"/><use href="#u${i}"/></g>`);
    return Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${side}" height="${side}"><defs>${before}<g id="u0">${leaf}</g>${links}</defs><use href="#u24"/></svg>`);
}

const all = 'width="1400" height="1400"', dot = '<rect width="1" height="1"/>', big = `<rect ${all} fill="red"/>`, letters = "The quick brown fox jumps over the lazy dog. ";
const spaces = " ".repeat(20000), name = "a".repeat(20000);
const stops = n => many(n, i => `<stop offset="${i / n}" stop-color="#${(i * 999 % 4096).toString(16).padStart(3, "0")}"/>`);
const place = (i, step) => i * step % 1400;
const lines = n => many(n, i => `L${place(i, 37)} ${place(i, 91)}`);
const curves = n => many(n, i => `C${place(i, 37)} ${place(i, 91)} ${place(i, 57)} ${place(i, 11)} ${place(i, 73)} ${place(i, 29)}`);
const arcs = n => many(n, i => `A${20 + i % 9} 9 9 0 1 ${place(i, 37)} ${place(i, 91)}`);
const filter = (steps, target = dot) => `<filter id="f" x="0" y="0" width="1" height="1">${steps}</filter>|<g filter="url(#f)">${target}</g>`;

const contents = {
    // Elements and styles
    "empty group": "<g/>",
    "group": `<g>${dot}</g>`,
    "deep groups": "<g>".repeat(60) + dot + "</g>".repeat(60),
    "rect": dot,
    "rect outside": '<rect x="9999" width="9" height="9"/>',
    "large rect": big,
    "round rect": '<rect width="900" height="900" rx="99" stroke="red"/>',
    "circle": '<circle r="1"/>',
    "large circle": '<circle r="1400"/>',
    "hidden": `<g display="none">${dot.repeat(50)}</g>`,
    "invisible": `<g visibility="hidden">${dot.repeat(50)}</g>`,
    "layer, small": `<g opacity=".5">${dot}</g>`,
    "layer, large": `<g opacity=".5">${big}</g>`,
    "layer, wide": `<g opacity=".5"><rect width="1400" height="1"/></g>`,
    "blend": `<g style="mix-blend-mode:luminosity">${big}</g>`,
    "blend, small": `<g style="mix-blend-mode:luminosity">${dot}</g>`,
    "isolated": `<g style="isolation:isolate">${dot}</g>`,
    "styles": `<style>${many(3000, i => `.a${i} g>rect{fill:red}`)}</style>|<g class="${many(300, i => `a${i} `)}">${dot}</g>`,
    "styles, children": `<style>${many(500, i => `g:nth-child(${i}n+1) rect:last-child{fill:red}`)}</style>|<g>${dot.repeat(200)}</g>`,
    "styles, attributes": `<style>${many(500, i => `[id*="${"a".repeat(50)}b"] rect{fill:red}`)}</style>|<g id="${"a".repeat(5000)}">${dot}</g>`,
    "long style, fonts": `<g style="${"font:9px a;".repeat(5000)}">${dot}</g>`,
    "long style, short declarations": `<g style="${"r:1;".repeat(5000)}">${dot}</g>`,
    "long style": `<g style="${"fill:red;".repeat(5000)}">${dot}</g>`,
    "inherited variables": `<g font-size="1.1em">`.repeat(50) + '<rect width="1em" height="1ex"/>' + "</g>".repeat(50),
    "variables, rules": `<style>${many(3000, i => `.a${i} g>rect{--a${i}:red}`)}</style>|<g class="${many(300, i => `a${i} `)}"><rect width="1" height="1" fill="var(--a, red)"/></g>`,
    "variables, far away": "<g>".repeat(9) + '<rect width="1" height="1" fill="var(--a, red)"/>' + "</g>".repeat(9),
    "variables, long style": `<g style="${"--b:1;".repeat(5000)}"><rect width="1" height="1" fill="var(--a)"/></g>`,
    "variables, many values": many(300, i => `<rect width="1" height="1" fill="var(--a, rgb(1, 2, ${i / 2}))"/>`),
    "variables, long": `<g style="--a:${"1 ".repeat(1500)}"><rect width="1" height="1" stroke="red" stroke-dasharray="var(--a) var(--a)"/></g>`,
    "variables, inside of each other": `<g style="--a0:1;${many(16, i => `--a${i + 1}:var(--a${i});`)}"><rect width="1" height="1" opacity="var(--a16)"/></g>`,
    "long transform": `<g transform="${"rotate(1)".repeat(5000)}">${dot}</g>`,
    "switch": `<switch>${`<g systemLanguage="${"xx,".repeat(500)}"/>`.repeat(9)}${dot}</switch>`,
    "missing links": '<use href="#nothing"/>'.repeat(9),
    "missing gradients": '<rect width="1" height="1" fill="url(#nothing) red" stroke="url(#nothing)"/>',
    "many colors": '<rect width="1" height="1" fill="hsl(120.5deg 50% 50% / .5)" stroke="rebeccapurple"/>',
    "many attributes": `<rect ${many(300, i => `a${i}="b" `)} width="1" height="1"/>`,
    "choices with features": `<switch>${'<g requiredFeatures="http://www.w3.org/TR/SVG11/feature#BasicFilter x"/>'.repeat(3000)}</switch>`,
    "many choices": `<switch>${'<g systemLanguage="xx"/>'.repeat(9000)}</switch>`,
    "words in choices": `<switch>${"<!---->a".repeat(9000)}</switch>`,
    "long title": `<title>${"a ".repeat(99999)}</title>`,
    "comments": `<g>${"<!---->a".repeat(9000)}</g>`,
    // Outlines
    "long path": `<path d="M0 0${lines(5000)}"/>`,
    "long path, tiny": `<path transform="scale(.001)" d="M0 0${lines(5000)}"/>`,
    "long path outside": `<path transform="translate(9999)" d="M0 0${lines(5000)}"/>`,
    "short lines": `<path d="M0 0${many(9000, i => `h.1v.1`)}"/>`,
    "curves": `<path d="M0 0${curves(2000)}"/>`,
    "curves, huge": `<path transform="scale(900)" d="M0 0${curves(2000)}"/>`,
    "arcs": `<path d="M0 0${arcs(1500)}"/>`,
    "points": `<polyline points="${many(5000, i => `${i % 1400},${i * 7 % 1400} `)}"/>`,
    "stroke": `<path fill="none" stroke="red" d="M0 0${lines(3000)}"/>`,
    "stroke, round": `<path fill="none" stroke="red" stroke-width="30" stroke-linejoin="round" stroke-linecap="round" d="M0 0${lines(2000)}"/>`,
    "stroke, curves": `<path fill="none" stroke="red" stroke-width="30" stroke-linejoin="round" d="M0 0${curves(1000)}"/>`,
    "dashes": `<path fill="none" stroke="red" stroke-dasharray=".5" d="M0 0${lines(500)}"/>`,
    "dashes, round": `<path fill="none" stroke="red" stroke-linecap="round" stroke-width="9" stroke-dasharray="0 1" d="M0 0${lines(50)}"/>`,
    "dashes, many": `<path fill="none" stroke="red" stroke-dasharray="${many(500, i => `${i % 7 + 1} `)}" d="M0 0H9"/>`,
    "dashes, outside": `<path transform="translate(9999)" fill="none" stroke="red" stroke-dasharray=".5" d="M0 0${lines(500)}"/>`,
    "thin stroke": `<path fill="none" stroke="red" stroke-width=".01" d="M0 0${lines(3000)}"/>`,
    "dashes, long list": `<path fill="none" stroke="red" stroke-dasharray="${many(20000, i => `${i % 7 + 1} `)}" d="M0 0H9"/>`,
    // Gradients, patterns, markers, masks and clips
    "gradient": `<linearGradient id="q">${stops(2)}</linearGradient>|<rect ${all} fill="url(#q)"/>`,
    "gradient, small": `<linearGradient id="q">${stops(2)}</linearGradient>|<rect width="1" height="1" fill="url(#q)"/>`,
    "gradient, stops": `<linearGradient id="q">${stops(2000)}</linearGradient>|<rect width="1" height="1" fill="url(#q)"/>`,
    "gradient, radial": `<radialGradient id="q" fx=".3">${stops(9)}</radialGradient>|<rect ${all} fill="url(#q)"/>`,
    "gradient, spread": `<radialGradient id="q" fx=".3" r=".01" spreadMethod="reflect">${stops(9)}</radialGradient>|<rect ${all} fill="url(#q)"/>`,
    "gradient, linear spread": `<linearGradient id="q" x2=".001" spreadMethod="repeat">${stops(9)}</linearGradient>|<rect ${all} fill="url(#q)"/>`,
    "gradient, links": `<linearGradient id="q0">${stops(9)}</linearGradient>${many(90, i => `<linearGradient id="q${i + 1}" href="#q${i}"/>`)}|<rect width="1" height="1" fill="url(#q90)"/>`,
    "gradient, hidden children": `<linearGradient id="q">${"<g/>".repeat(9000)}${stops(2)}</linearGradient>|<rect width="1" height="1" fill="url(#q)"/>`,
    "pattern": `<pattern id="p" width="9" height="9" patternUnits="userSpaceOnUse">${dot}</pattern>|<rect ${all} fill="url(#p)"/>`,
    "pattern, small": `<pattern id="p" width="9" height="9" patternUnits="userSpaceOnUse">${dot}</pattern>|<rect width="1" height="1" fill="url(#p)"/>`,
    "pattern, turned": `<pattern id="p" width="9" height="9" patternUnits="userSpaceOnUse" patternTransform="rotate(9)">${dot}</pattern>|<rect ${all} fill="url(#p)"/>`,
    "pattern, large tile": `<pattern id="p" width="1" height="1">${big}</pattern>|<rect ${all} fill="url(#p)"/>`,
    "pattern, large tile for a dot": `<pattern id="p" width="1400" height="1400" patternUnits="userSpaceOnUse">${big}</pattern>|<rect width="1" height="1" fill="url(#p)"/>`,
    "pattern, tiny tile": `<pattern id="p" width=".01" height=".01" patternUnits="userSpaceOnUse">${dot}</pattern>|<rect ${all} fill="url(#p)"/>`,
    "marker": `<marker id="m" markerWidth="9" markerHeight="9">${dot}</marker>|<path marker-mid="url(#m)" d="M0 0${lines(300)}"/>`,
    "marker, large": `<marker id="m" markerWidth="999" markerHeight="999" overflow="visible">${big}</marker>|<path marker-mid="url(#m)" d="M0 0${lines(30)}"/>`,
    "marker, empty": `<marker id="m"/>|<path fill="none" marker-mid="url(#m)" d="M0 0${lines(3000)}"/>`,
    "mask": `<mask id="k">${big}</mask>|<rect ${all} mask="url(#k)"/>`,
    "mask, small": `<mask id="k">${dot}</mask>|<rect width="1" height="1" mask="url(#k)"/>`,
    "mask, large for a dot": `<mask id="k" x="0" y="0" width="1400" height="1400" maskUnits="userSpaceOnUse">${big}</mask>|<rect width="1" height="1" mask="url(#k)"/>`,
    "clip": `<clipPath id="c"><circle r="900"/></clipPath>|<rect ${all} clip-path="url(#c)"/>`,
    "clip, small": `<clipPath id="c">${dot}</clipPath>|<rect width="1" height="1" clip-path="url(#c)"/>`,
    "clip, text": `<clipPath id="c"><text y="9">${letters.repeat(9)}</text></clipPath>|<rect ${all} clip-path="url(#c)"/>`,
    "clip, clipped": `<clipPath id="c0">${dot}</clipPath>${many(20, i => `<clipPath id="c${i + 1}" clip-path="url(#c${i})">${dot}</clipPath>`)}|<rect width="1" height="1" clip-path="url(#c20)"/>`,
    "clip, long": `<clipPath id="c"><path d="M0 0${lines(3000)}"/></clipPath>|<rect width="1" height="1" clip-path="url(#c)"/>`,
    "nested viewports": '<svg x="1" width="60" height="60" viewBox="0 0 60 61">'.repeat(9) + dot + "</svg>".repeat(9),
    "marker, hidden children": `<marker id="m" markerWidth="9">${"<title/>".repeat(9000)}</marker>|<path marker-mid="url(#m)" d="M0 0${many(99, i => "h1")}"/>`,
    // Texts
    "text": `<text y="20">${letters.repeat(20)}</text>`,
    "text, large": `<text y="900" font-size="900">${letters}</text>`,
    "text, tiny": `<text y="1" font-size=".01">${letters.repeat(20)}</text>`,
    "text, bold": `<text y="20" font-weight="bold" font-style="italic">${letters.repeat(20)}</text>`,
    "text, stroke": `<text y="90" font-size="90" stroke="red" stroke-width="9" stroke-linejoin="round">${letters}</text>`,
    "text, dashes": `<text y="90" font-size="90" stroke="red" stroke-dasharray=".5">${letters}</text>`,
    "text, one letter": '<text y="9">a</text>',
    "text, spans": `<text y="9">${many(200, i => `<tspan dx="1">a</tspan>`)}</text>`,
    "text, places": `<text x="${many(900, i => i + " ")}" y="9" rotate="${many(900, i => i + " ")}">${letters.repeat(20)}</text>`,
    "text, length": `<text y="9" textLength="900" letter-spacing="3" word-spacing="3" text-anchor="middle">${letters.repeat(20)}</text>`,
    "text, spaces": `<text y="9">${" ".repeat(9000)}a</text>`,
    "text, decoration": `<text y="9" text-decoration="underline line-through overline">${letters.repeat(9)}</text>`,
    "text on a path": `<path id="p" d="M0 0${curves(300)}"/>|<text><textPath href="#p">${letters.repeat(9)}</textPath></text>`,
    "a letter on a path": `<path id="p" d="M0 0${curves(3000)}"/>|<text><textPath href="#p">a</textPath></text>`,
    "text, gradient": `<linearGradient id="q">${stops(99)}</linearGradient>|<text y="20" fill="url(#q)">${letters.repeat(9)}</text>`,
    "text, long places": `<text x="${many(9000, i => i + " ")}">a</text>`,
    "text, fonts": `<text y="9" font-family="${"abc,".repeat(5000)}">a</text>`,
    // Filters
    "filter, blur": filter('<feGaussianBlur stdDeviation="3"/>', big),
    "filter, small blur": filter('<feGaussianBlur stdDeviation="3"/>'),
    "filter, huge blur": filter('<feGaussianBlur stdDeviation="300"/>', big),
    "filter, blur in one direction": filter('<feGaussianBlur stdDeviation="0 300"/>', big),
    "filter, blur of a turned dot": filter('<feGaussianBlur stdDeviation="9"/>', `<g transform="rotate(20)">${dot}</g>`),
    "filter, many steps": filter('<feOffset dx="1"/>'.repeat(300)),
    "filter, flood": filter("<feFlood/>", big),
    "filter, merge": filter(`<feMerge>${'<feMergeNode in="SourceGraphic"/>'.repeat(300)}</feMerge>`),
    "filter, large merge": filter(`<feMerge>${'<feMergeNode in="SourceGraphic"/>'.repeat(30)}</feMerge>`, big),
    "filter, morphology": filter('<feMorphology radius="99"/>', big),
    "filter, small morphology": filter('<feMorphology radius="99"/>'),
    "filter, thin morphology": filter('<feMorphology radius="1 700"/>', big),
    "filter, noise": filter('<feTurbulence baseFrequency=".1" numOctaves="9"/>', big),
    "filter, small noise": filter('<feTurbulence baseFrequency=".1" numOctaves="9"/>'),
    "filter, stitched noise": filter('<feTurbulence type="fractalNoise" stitchTiles="stitch" baseFrequency=".1" numOctaves="9"/>', big),
    "filter, matrix": filter(`<feConvolveMatrix order="9" kernelMatrix="${"1 ".repeat(81)}"/>`, big),
    "filter, small matrix": filter(`<feConvolveMatrix order="9" kernelMatrix="${"1 ".repeat(81)}"/>`),
    "filter, wrapped matrix": filter(`<feConvolveMatrix edgeMode="wrap" order="3" kernelMatrix="${"1 ".repeat(9)}"/>`, big),
    "filter, light": filter('<feDiffuseLighting surfaceScale="9"><fePointLight x="9" y="9" z="9"/></feDiffuseLighting>', big),
    "filter, spot": filter('<feSpecularLighting specularExponent="33.3" surfaceScale="9"><feSpotLight x="9" y="9" z="9" specularExponent="7.7" limitingConeAngle="80"/></feSpecularLighting>', big),
    "filter, tables": filter(`<feComponentTransfer><feFuncR type="table" tableValues="${".5 ".repeat(5000)}"/><feFuncG type="gamma" exponent="2.2"/></feComponentTransfer>`),
    "filter, transfer": filter('<feComponentTransfer><feFuncA type="gamma" exponent="2.2"/></feComponentTransfer>', big),
    "filter, colors": filter('<feColorMatrix type="hueRotate" values="9"/>', big),
    "filter, long values": filter(`<feColorMatrix type="matrix" values="${"0.123456789 ".repeat(5000)}"/>`),
    "filter, tile": filter('<feOffset x="0" y="0" width="2" height="2"/><feTile/>', big),
    "filter, displacement": filter('<feDisplacementMap in2="SourceGraphic" scale="99" xChannelSelector="R"/>', big),
    "filter, composite": filter('<feComposite in2="SourceGraphic" operator="arithmetic" k1=".5" k2=".5" k3=".5"/>', big),
    "filter, blend": filter('<feBlend in2="SourceGraphic" mode="luminosity"/>', big),
    "filter, an element": `<g id="i">${dot}</g>` + filter('<feImage href="#i"/>', big),
    "filter, sRGB": filter('<feGaussianBlur stdDeviation="3" color-interpolation-filters="sRGB"/><feOffset dx="1"/><feOffset dx="1" color-interpolation-filters="sRGB"/><feOffset dx="1"/>', big),
    "filter, functions": `|<g filter="blur(3px) hue-rotate(9deg) drop-shadow(3px 3px 3px red)">${big}</g>`,
    "filter, small functions": `|<g filter="blur(3px) hue-rotate(9deg) drop-shadow(3px 3px 3px red)">${dot}</g>`,
    "filter, hidden children": `<filter id="f">${"<g/>".repeat(9000)}<feFlood/></filter>|<g filter="url(#f)">${dot}</g>`,
    "filter, hidden lamp": filter(`<feDiffuseLighting>${"<g/>".repeat(9000)}<feDistantLight/></feDiffuseLighting>`),
    "words in filters": `<filter id="f">${"<!---->a".repeat(9000)}<feFlood/></filter>|<g filter="url(#f)">${dot}</g>`,
    // Values that take long to read
    "padded gradient": `<linearGradient id="q" x1="${spaces}0" x2="${spaces}1" y1="${spaces}0" y2="${spaces}1" gradientUnits="${spaces}" spreadMethod="${spaces}" gradientTransform="${spaces}">${stops(2)}</linearGradient>|<rect width="1" height="1" fill="url(#q)"/>`,
    "padded pattern": `<pattern id="p" x="${spaces}0" y="${spaces}0" width="${spaces}9" height="${spaces}9" patternUnits="userSpaceOnUse" patternTransform="${spaces}" viewBox="${spaces}0 0 9 9">${dot}</pattern>|<rect width="1" height="1" fill="url(#p)"/>`,
    "padded filter": `<filter id="f" x="${spaces}0" y="${spaces}0" width="${spaces}1" height="${spaces}1"><feFlood/></filter>|<g filter="url(#f)">${dot}</g>`,
    "padded step": filter(`<feGaussianBlur x="${spaces}0" y="${spaces}0" width="${spaces}1" height="${spaces}1" stdDeviation="${spaces}1" in="${spaces}SourceGraphic"/>`),
    "padded matrix": filter(`<feConvolveMatrix order="${spaces}3" divisor="${spaces}1" bias="${spaces}0" kernelMatrix="${spaces}1 1 1 1 1 1 1 1 1"/>`),
    "padded light": filter(`<feDiffuseLighting surfaceScale="${spaces}1"><fePointLight x="${spaces}1" y="${spaces}1" z="${spaces}1"/></feDiffuseLighting>`),
    "padded function": filter(`<feComponentTransfer><feFuncR type="gamma" amplitude="${spaces}1" exponent="${spaces}1" offset="${spaces}1"/></feComponentTransfer>`),
    "padded merge": filter(`<feMerge><feMergeNode in="${spaces}SourceGraphic"/></feMerge>`),
    "padded image step": `<g id="i">${dot}</g>` + filter(`<feImage href="${spaces}#i" preserveAspectRatio="${spaces}"/>`),
    "long names of steps": filter(`<feFlood result="${name}"/>${`<feOffset in="${name}"/>`.repeat(9)}`),
    "padded marker": `<marker id="m" markerWidth="${spaces}9" markerHeight="${spaces}9" refX="${spaces}1" refY="${spaces}1" orient="${spaces}9" viewBox="${spaces}0 0 9 9">${dot}</marker>|<path marker-start="url(#m)" d="M0 0H1"/>`,
    "padded mask": `<mask id="k" x="${spaces}0" y="${spaces}0" width="${spaces}1" height="${spaces}1">${dot}</mask>|<rect width="1" height="1" mask="url(#k)"/>`,
    "padded clip": `<clipPath id="c" transform="${spaces}" clipPathUnits="${spaces}userSpaceOnUse">${dot}</clipPath>|<rect width="1" height="1" clip-path="url(#c)"/>`,
    "padded path": `<path d="${spaces.repeat(9)}M0 0H1V1"/>`,
    "padded shape": `<rect x="${spaces}0" width="${spaces}1" height="${spaces}1"/>`,
    "padded link": `<use href="${spaces}#nothing"/>`,
    "long link": `<g id="${name}">${dot}</g>|<use href="#${name}"/>`,
    "long links": `<g id="${name}">${dot}</g>|${`<use href="#${name}"/>`.repeat(20)}`,
    "similar names": `${many(300, i => `<g id="${"a".repeat(1500)}${i}"/>`)}|<use href="#${"a".repeat(1500)}299"/>`,
    "padded path for text": `<path id="p" d="${spaces}M0 0H9"/>|<text><textPath href="${spaces}#p" startOffset="${spaces}1">a</textPath></text>`,
    "padded features": `<switch><g requiredFeatures="${"http://www.w3.org/TR/SVG11/feature#BasicFilter ".repeat(400)}x"/>${dot}</switch>`,
    "text, padded": `<text x="${spaces}1" dx="${spaces}1" rotate="${spaces}1" textLength="${spaces}1">a</text>`,
};

/* ---- Pictures ---- */

const noise = (w, h) => sharp(chance(1).noise(w * h * 3), { raw: { width: w, height: h, channels: 3 } });
const black = (w, h) => sharp({ create: { width: w, height: h, channels: 3, background: "black" } });
const image = (kind, data, side = 9) => `<image width="${side}" height="${side}" href="data:image/${kind};base64,${data.toString("base64")}"/>`;
// The first frame of an animation in a file of its own
function still(movie) {
    const at = movie.indexOf("VP8L"), size = 8 + movie.readUInt32LE(at + 4), chunk = movie.subarray(at, at + size + size % 2), head = Buffer.from("RIFF\0\0\0\0WEBP", "latin1");
    head.writeUInt32LE(4 + chunk.length, 4);
    return Buffer.concat([head, chunk]);
}

const inner = content => Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="1400" height="1400">${content}</svg>`);
const pictures = {
    "webp groups": () => still(worst.framesWithLargeCodes(1, 0)),
    "webp kept groups": () => still(worst.framesWithGroups(1)),
    "webp black": () => black(1000, 1000).webp({ lossless: true }).toBuffer(),
    "webp noise": () => noise(300, 300).webp({ quality: 100 }).toBuffer(),
    "webp lossless noise": () => noise(300, 300).webp({ lossless: true }).toBuffer(),
    "webp dot": () => black(1, 1).webp().toBuffer(),
    "webp animation": () => worst.framesWithLargeCodes(300, 0),
    "jpeg scans": () => worst.manyScans(150, 150, 880),
    "jpeg empty scans": () => worst.manyScans(1448, 1448, 63 * 14 + 1),
    "jpeg restarts": () => worst.restarts(512),
    "jpeg noise": () => noise(200, 200).jpeg({ quality: 100 }).toBuffer(),
    "jpeg dot": () => black(1, 1).jpeg().toBuffer(),
    "jpeg black": () => black(2000, 2000).jpeg().toBuffer(),
    "jpeg progressive black": () => black(1000, 1000).jpeg({ progressive: true }).toBuffer(),
    "gif clears": () => worst.clearedPixels(300),
    "gif frames": () => worst.smallFrames(300),
    "png blocks": () => worst.blocksForBytes(10),
    "png noise": () => noise(200, 200).png().toBuffer(),
    "png dot": () => black(1, 1).png().toBuffer(),
    "png profile": () => black(1, 1).withIccProfile("p3").png().toBuffer(),
    "png interlaced": () => black(1000, 1000).png({ progressive: true }).toBuffer(),
    "png deep": () => black(1000, 1000).toColourspace("rgb16").png({ progressive: true }).toBuffer(),
    "png line": () => black(8000, 1).png().toBuffer(),
    "png column": () => black(1, 8000).png().toBuffer(),
    "svg+xml dot": () => inner(dot),
    "svg+xml shape": () => inner(big),
    "svg+xml rules": () => inner(`<style>${"*{x:y}".repeat(9000)}</style>${"<g/>".repeat(60)}`),
    "svg+xml declarations": () => inner(`<style>g{${"fill:red;".repeat(9000)}}</style><g/>`),
    "svg+xml ids": () => inner(many(3000, i => `<g id="n${i}"/>`)),
    "svg+xml words": () => inner(`<desc>${"a ".repeat(40000)}</desc>`),
    "svg+xml attributes": () => inner(`<g ${many(200, i => `data-${i}=""`)}/>`.repeat(20)),
    "svg+xml references": () => inner(`<desc>${"&lt;".repeat(20000)}</desc>`),
    "svg+xml layers": () => inner(`<g opacity=".5">${big}${big}</g>`),
    "webp damaged groups": () => still(worst.framesWithLargeCodes(1, 0)).subarray(0, 32500),
};

// Two of the same take turns, as a program may keep the last one. They are drawn small, or as large as the drawing.
for (const [name, make] of Object.entries(pictures)) {
    const twice = side => async () => image(name.split(" ")[0], await make(), side).repeat(2);
    contents[`picture, ${name}`] = twice(9);
    contents[`picture, ${name}, large`] = twice(1400);
}
const two = () => Promise.all([300, 301].map(h => black(300, h).png().toBuffer()));
// All of these are cleaned once. Entities can make them long.
contents["long SVG files"] = () => image("svg+xml", Buffer.from(`<!DOCTYPE svg [<!ENTITY a "${"a".repeat(900)}"><!ENTITY b "${"&a;".repeat(40)}">]><svg xmlns="http://www.w3.org/2000/svg"><title>&b;</title></svg>`), 9).repeat(200);
contents["pictures in patterns"] = async () => {
    const uses = (await two()).map((data, i) => [`<pattern id="p${i}" width="9" height="9">${image("png", data)}</pattern>`, `<rect width="9" height="9" fill="url(#p${i})"/>`]);
    return [0, 1].map(k => uses.map(use => use[k]).join("")).join("|");
};
contents["pictures in filters"] = async () => {
    const uses = (await two()).map((data, i) => [`<filter id="f${i}"><feImage href="data:image/png;base64,${data.toString("base64")}"/></filter>`, `<rect width="9" height="9" filter="url(#f${i})"/>`]);
    return [0, 1].map(k => uses.map(use => use[k]).join("")).join("|");
};

export const contentOf = async name => typeof contents[name] === "string" ? contents[name] : contents[name]();

/* ---- Times ---- */

// Each file has a process of its own, which ends after a minute.
const MOST = 60, RIGHT = 20;
const own = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (own && process.env.CONTENT) {
    const [name, side] = JSON.parse(process.env.CONTENT), file = repeated(await contentOf(name), side);
    await convert(Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" width="9" height="9"/>'), { format: "png" });
    const start = process.cpuUsage(), result = await convert(file, { format: "png" }).then(() => "read", error => error.code);
    console.log(JSON.stringify([process.cpuUsage(start).user / 1e6, result, file.length]));
}
else if (own) {
    const shard = /^\d+\/\d+$/.test(process.argv[2]), [part, count] = shard ? process.argv[2].split("/") : [0, 1], names = process.argv.slice(shard ? 3 : 2);
    const chosen = Object.keys(contents).filter(name => !names.length || names.some(some => name.includes(some)));
    for (const [name, side] of chosen.flatMap(name => [[name, 1400], [name, 20]]).filter((_, i) => i % count === Number(part))) {
        const { stdout } = spawnSync(process.execPath, [process.argv[1]], { env: { ...process.env, CONTENT: JSON.stringify([name, side]) }, timeout: MOST * 1000, encoding: "utf8" });
        const [time, result, size] = stdout ? JSON.parse(stdout) : [MOST, "no end", 0], right = time < RIGHT && result === "LIMIT_EXCEEDED";
        console.log(`${right ? "" : "WRONG: "}${time.toFixed(1)} s: ${name}, ${side} pixels: ${result}, ${size} bytes`);
        if (!right) process.exitCode = 1;
    }
}

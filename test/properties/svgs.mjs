// Random drawings as SVG files: shapes, paint, outlines, turns, groups, clips, masks, patterns, markers, filters and style sheets, as programs and people write them. Each part is a text of its own, so that a
// drawing can get smaller. Texts and pictures inside of them are only for `own` drawings, since another program has other fonts and makes pictures larger in another way.
// What librsvg does in its own way isn't there either: it leaves a hole where two shapes of a clip overlap, and inside of a curve that is narrower than its line. A miter ends at another angle if a scale is different across and down,
// markers are only on lines, a flood fills the whole box around its turned region, a morphology has whole pixels, and a subpath without a length has other ends.
// It also exchanges the rows and columns of a convolution, mixes what is in a clipped group with what is behind it, and leaves out markers on lines without a width. Tiles that are not whole pixels begin elsewhere.
import sharp from "sharp";
import { picture } from "./pictures.mjs";
import { pngFile } from "./png.mjs";

/** Drawings that librsvg shows in its own way */
export const othersDiffer = parts => parts.some(part => /<feTile/.test(part) || /<clipPath/.test(part) && /mix-blend/.test(part) || /marker-/.test(part) && /stroke-width[:=]"?0(\.0\d*)?[";]/.test(part));
const two = v => String(+v.toFixed(2));

/** A list of parts for the space from (0, 0) to (w, h). Each one brings its own definitions. */
export function drawing(random, w, h, own = false, count = random.between(1, 6)) {
    const { some, one, often, between } = random, side = Math.min(w, h);
    // Turns that change angles are only in drawings without miters.
    const bent = often(50), floods = !bent && often(40);
    let ids = 0;
    const real = (from, to) => from + some(10001) / 10000 * (to - from), maybe = (percent, make) => often(percent) ? " " + make() : "";
    // Whole numbers are common, and code can treat them on their own.
    const at = (from, to) => two(often(40) ? Math.round(real(from, to)) : real(from, to)), x = () => at(-0.1 * w, 1.1 * w), y = () => at(-0.1 * h, 1.1 * h), length = (most = 0.6) => at(0.02 * side + 0.5, most * side + 1);
    const color = () => one([() => "#" + some(2 ** 24).toString(16).padStart(6, "0"), () => "#" + some(4096).toString(16).padStart(3, "0"), () => `rgb(${some(256)},${some(256)},${some(256)})`, () => `hsl(${some(360)},${some(101)}%,${some(101)}%)`,
        () => one(["red", "teal", "white", "black", "gold", "navy", "tomato"]), () => `rgba(${some(256)},${some(256)},${some(256)},${two(real(0, 1))})`])();
    const turn = () => one([...bent ? [() => `scale(${two(real(0.5, 1.5))},${two(real(0.5, 1.5))})`, () => `skewX(${at(-40, 40)})`,
        () => `matrix(${two(real(0.5, 1.2))} ${two(real(-0.5, 0.5))} ${two(real(-0.5, 0.5))} ${two(real(0.5, 1.2))} ${at(0, w / 5)} ${at(0, h / 5)})`] : [], () => `translate(${at(-w / 4, w / 4)} ${at(-h / 4, h / 4)})`, ...floods ? [] : [() => `rotate(${at(-180, 180)} ${two(w / 2)} ${two(h / 2)})`, () => `rotate(${one([45, 90, 180])},${two(w / 2)},${two(h / 2)})`, () => `scale(${two(real(0.4, 1.8))})`]])();
    const stops = full => { let p = 0; const n = between(2, 5); return Array.from({ length: n }, (_, i) => { p = full && !i ? 0 : full && i === n - 1 ? 100 : i ? Math.min(100, p + some(60)) : some(30); return `<stop offset="${often(50) ? p + "%" : p / 100}" stop-color="${color()}"${maybe(25, () => `stop-opacity="${two(real(0, 1))}"`)}/>`; }).join(""); };
    const spread = n => n > 1 ? ` spreadMethod="${n > 2 ? "reflect" : "repeat"}"` : maybe(10, () => 'spreadMethod="pad"'), tilted = () => maybe(25, () => `gradientTransform="${turn()}"`);
    /** The value of fill or stroke, and what it needs */
    function paint(deep) {
        // cairo repeats a gradient between its first and last stop, so these have to be at both ends.
        const id = "p" + ids++, kind = some(100), box = often(60), again = some(10), full = again > 1 && again < 4, how = full ? again : 0;
        if (kind < 64) return [color(), ""];
        const place = (n, most = 1) => box ? one([`${some(101 * most)}%`, two(real(0, most))]) : at(0, n);
        if (kind < 80) return [`url(#${id})`, `<linearGradient id="${id}"${box ? "" : ' gradientUnits="userSpaceOnUse"'} x1="${place(w)}" y1="${place(h)}" x2="${place(w)}" y2="${place(h)}"${spread(how)}${tilted()}>${stops(full)}</linearGradient>`];
        if (kind < 92 || deep) return [`url(#${id})`, `<radialGradient id="${id}"${box ? "" : ' gradientUnits="userSpaceOnUse"'} cx="${place(w)}" cy="${place(h)}" r="${box ? two(real(0.1, 0.9)) : length()}"${maybe(box ? 30 : 0, () => `fx="${place(w)}" fy="${place(h)}"`)}${spread(how)}${tilted()}>${stops(full)}</radialGradient>`];
        const [across, down] = [between(3, 14), between(3, 14)], [inner, needs] = shape(1);
        return [`url(#${id})`, `${needs}<pattern id="${id}" patternUnits="userSpaceOnUse" x="${some(5)}" y="${some(5)}" width="${across}" height="${down}"${maybe(30, () => `patternTransform="${turn()}"`)}><rect width="${two(across / 2)}" height="${down}" fill="${color()}"/>${often(40) ? inner : ""}</pattern>`];
    }
    function path() {
        const parts = [`M${x()} ${y()}`], relative = often(40), c = often(50), near = () => `${at(-side / 3, side / 3)}${one([" ", ","])}${at(-side / 3, side / 3)}`, point = () => relative ? near() : `${x()} ${y()}`, letter = l => relative ? l.toLowerCase() : l;
        for (let n = between(1, 7); n--;) parts.push(one([() => letter("L") + point(), () => letter("L") + point() + " " + point(), () => letter("H") + (relative ? at(-side / 3, side / 3) : x()), () => letter("V") + (relative ? at(-side / 3, side / 3) : y()),
            ...c ? [() => `${letter("C")}${point()} ${point()} ${point()}`, () => `${letter("S")}${point()} ${point()}`, () => `${letter("Q")}${point()} ${point()}`, () => letter("T") + point(),
                () => `${letter("A")}${length()} ${length()} ${some(180)} ${some(2)}${one([" ", ","])}${some(2)} ${point()}`] : [], () => parts.length < 3 || parts.slice(-2).some(part => /^[MZ]/.test(part)) ? letter("L") + point() : "Z"])(), ...often(6) && /Z$/i.test(parts.at(-1)) ? [`M${x()} ${y()}`] : []);
        if (parts.length > 1 && parts.at(-1)[0] === "M") parts.pop();
        return parts.join(often(50) ? " " : "") + (often(50) && parts.length > 2 && !parts.slice(-2).some(part => /^[MZ]/.test(part)) ? "z" : "");
    }
    const outline = () => one([() => `rect x="${x()}" y="${y()}" width="${length()}" height="${length()}"${maybe(35, () => `rx="${length(0.3)}"`)}${maybe(15, () => `ry="${length(0.3)}"`)}`, () => `circle cx="${x()}" cy="${y()}" r="${length(0.5)}"`,
        () => `ellipse cx="${x()}" cy="${y()}" rx="${length(0.5)}" ry="${length(0.5)}"`, () => `line x1="${x()}" y1="${y()}" x2="${x()}" y2="${y()}"`, () => `${one(["polyline", "polygon"])} points="${Array.from({ length: between(2, 7) }, () => `${x()},${y()}`).join(" ")}"`,
        // A star covers its middle twice.
        () => { const [a, b, r, turn] = [+x(), +y(), +length(0.4), real(0, 7)]; return `polygon points="${Array.from({ length: 5 }, (_, i) => `${two(a + r * Math.cos(turn + i * 0.8 * Math.PI))},${two(b + r * Math.sin(turn + i * 0.8 * Math.PI))}`).join(" ")}"`; },
        () => `path d="${path()}"`, () => `path d="${path()}"`, () => `path d="${path()}"`])();
    /** A shape with its paint: [text, definitions] */
    function shape(deep = 0) {
        const form = outline(),  [fill, needs] = often(12) ? ["none", ""] : paint(deep), more = [["fill", fill]], defs = [needs];
        if (often(35)) more.push(["fill-rule", "evenodd"]);
        if (often(20)) more.push(["fill-opacity", two(real(0, 1))]);
        if (fill === "none" || often(35)) {
            const [stroke, needs] = paint(1);
            defs.push(needs), more.push(["stroke", stroke], ["stroke-width", /circle|ellipse|r[xy]=|[CcSsQqTtAa][-\d]/.test(form) ? at(0.3, 0.03 * side + 0.7) : length(often(80) ? 0.12 : 0.4)]);
            if (often(30)) more.push(["stroke-linecap", one(["round", "square", "butt"])]);
            if (bent || often(30)) more.push(["stroke-linejoin", one(["round", "bevel", ...bent ? [] : ["miter"]])]);
            if (often(10)) more.push(["stroke-miterlimit", between(1, 10)]);
            if (often(20)) more.push(["stroke-dasharray", Array.from({ length: between(1, 4) }, () => length(0.2)).join(one([" ", ","]))]), often(50) && more.push(["stroke-dashoffset", at(-side / 4, side / 4)]);
            if (often(15)) more.push(["stroke-opacity", two(real(0, 1))]);
            // SVG 1.1 has markers only for these, and some programs still do.
            if (!deep && /^(path|line|polyl)/.test(form) && !/z/i.test(form) && often(8)) {
                const id = "p" + ids++;
                defs.push(`<marker id="${id}" markerWidth="4" markerHeight="4" refX="${between(0, 4)}" refY="2" orient="${one(["auto", "0", "45"])}" viewBox="0 0 4 4"${maybe(40, () => 'markerUnits="userSpaceOnUse"')}><path d="M0 0L4 2L0 4z" fill="${color()}"/></marker>`);
                more.push([one(["marker-start", "marker-mid", "marker-end"]), `url(#${id})`]);
            }
        }
        if (often(12)) more.push(["opacity", two(real(0, 1))]);
        if (often(6)) more.push(["mix-blend-mode", one(modes)]);
        const how = some(10), id = "s" + ids++, list = how < 7 && !more.some(([k]) => k === "mix-blend-mode") ? more.map(([k, v]) => ` ${k}="${v}"`).join("") : ` ${how > 8 ? `class="${id}"` : `style="${more.map(([k, v]) => `${k}:${v}`).join(";")}"`}`;
        if (how === 9) defs.push(`<style>.${id}{${more.map(([k, v]) => `${k}:${v}`).join(";")}}</style>`);
        return [`<${form}${list}${maybe(30, () => `transform="${turn()}"`)}/>`, defs.join("")];
    }
    const modes = ["multiply", "screen", "darken", "lighten", "normal", "overlay", "color-dodge", "color-burn", "hard-light", "soft-light", "difference", "exclusion", "hue", "saturation", "color", "luminosity"];
    const filters = [() => `<feGaussianBlur stdDeviation="${one([two(real(0.3, 4)), `${between(0, 4)} ${between(0, 4)}`])}"/>`, () => `<feOffset dx="${between(-6, 6)}" dy="${between(-6, 6)}"/>`,
        () => `<feColorMatrix ${one([`type="saturate" values="${two(real(0, 1))}"`, `type="hueRotate" values="${some(360)}"`, `values="${Array.from({ length: 20 }, (_, i) => i % 5 === 4 ? 0 : two(real(i % 6 ? -0.2 : 0.4, i % 6 ? 0.4 : 1))).join(" ")}"`])}/>`,
        () => `<feComponentTransfer><feFuncR type="${one(["linear", "gamma"])}" slope="${two(real(0.2, 1.5))}" exponent="${two(real(0.5, 2))}"/><feFuncB type="table" tableValues="${two(real(0, 1))} ${two(real(0, 1))} 1"/></feComponentTransfer>`,
        ...floods ? [() => `<feMorphology operator="${one(["erode", "dilate"])}" radius="${between(1, 2)}"/>`, () => `<feOffset in="SourceAlpha" dx="2" dy="2" result="a"/><feFlood flood-color="${color()}" flood-opacity="${two(real(0.2, 1))}"/><feComposite in2="a" operator="${one(["in", "out", "over", "atop", "xor"])}"/><feMerge><feMergeNode/><feMergeNode in="SourceGraphic"/></feMerge>`,
            () => `<feFlood flood-color="${color()}" result="f"/><feBlend in="SourceGraphic" in2="f" mode="${one(modes)}"/>`,
            () => `<feTurbulence type="${one(["turbulence", "fractalNoise"])}" baseFrequency="${one([two(real(0.01, 0.3)), `${two(real(0.01, 0.3))} ${two(real(0.01, 0.3))}`])}" numOctaves="${between(1, 4)}" seed="${some(100)}"/>${often(50) ? '<feComposite in2="SourceGraphic" operator="in"/>' : ""}`,
            () => { const n = one([3, 3, 5]), mirrored = (n, list) => own ? list : list.map((v, i) => i % n < Math.floor(i / n) ? list[i % n * n + Math.floor(i / n)] : v); return `<feConvolveMatrix order="${n}" kernelMatrix="${mirrored(n, Array.from({ length: n * n }, () => between(-1, 3))).join(" ")}" divisor="${n * n}" edgeMode="${one(["duplicate", "none"])}" preserveAlpha="${one(["true", "false"])}"/>`; },
            () => `<feOffset x="${some(w)}" y="${some(h)}" width="${between(3, 20)}" height="${between(3, 20)}" dx="0" dy="0"/><feTile/>`,
            () => `<feDisplacementMap in2="SourceGraphic" scale="${between(-10, 10)}" xChannelSelector="${one(["R", "G", "B", "A"])}" yChannelSelector="${one(["R", "G", "B", "A"])}"/>`,
            () => `<feGaussianBlur in="SourceAlpha" stdDeviation="${between(1, 3)}" result="b"/><${one(["feDiffuseLighting", "feSpecularLighting specularExponent=\"8\""])} surfaceScale="${between(1, 5)}" lighting-color="${color()}">${one([`<feDistantLight azimuth="${some(360)}" elevation="${between(20, 80)}"/>`, `<fePointLight x="${some(w)}" y="${some(h)}" z="${between(5, 40)}"/>`, `<feSpotLight x="${some(w)}" y="${some(h)}" z="${between(10, 40)}" pointsAtX="${w >> 1}" pointsAtY="${h >> 1}" pointsAtZ="0" limitingConeAngle="${between(20, 70)}"/>`])}</`,
            () => `<feComposite in2="SourceAlpha" operator="arithmetic" k1="${two(real(0, 1))}" k2="${two(real(0, 1))}" k3="${two(real(-0.5, 0.5))}" k4="${two(real(0, 0.3))}"/>`] : []].map(make => () => make().replace(/<(fe\w+Lighting)([^]*)<\/$/, "<$1$2</$1>"));
    /** A text, with parts of its own */
    function words() {
        const some_ = () => Array.from({ length: between(1, 4) }, () => one(["Build", "passing", "42 %", "A&amp;B", "fi", "To", "v1.2.3", "Wave", "x", "é"])).join(" "), size = between(5, 24);
        const how = () => maybe(30, () => `font-weight="${one(["bold", 300, 700])}"`) + maybe(20, () => `letter-spacing="${at(-1, 3)}"`) + maybe(15, () => `font-style="italic"`) + maybe(15, () => `stroke="${color()}" stroke-width="0.5"`) + maybe(20, () => `text-decoration="${one(["underline", "line-through"])}"`);
        return [`<text x="${x()}" y="${y()}" font-size="${size}" fill="${color()}"${how()}${maybe(40, () => `text-anchor="${one(["middle", "end"])}"`)}${maybe(20, () => `textLength="${between(10, w)}"`)}${maybe(30, () => `transform="${turn()}"`)}>${some_()}${often(40) ? `<tspan${maybe(50, () => `dx="${at(-4, 8)}" dy="${at(-4, 8)}"`)}${maybe(30, () => `fill="${color()}"`)}${how()}>${some_()}</tspan>` : ""}</text>`, ""];
    }
    function image() {
        if (often(20)) { const [a, b] = [between(4, 60), between(4, 60)], inside = Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${a} ${b}">${drawing(random, a, b, often(50), between(1, 2)).join("")}</svg>`); return [`<image x="${x()}" y="${y()}" width="${length(0.9)}" height="${length(0.9)}" href="data:image/svg+xml;base64,${inside.toString("base64")}"${maybe(30, () => `transform="${turn()}"`)}/>`, ""]; }
        const { w: a, h: b, pixels } = picture(random, { size: [between(1, 30), between(1, 30)] }), data = pngFile({ w: a, h: b, frames: [{ x: 0, y: 0, w: a, h: b, pixels }] }, [6, 8]);
        return [`<image x="${x()}" y="${y()}" width="${length(0.9)}" height="${length(0.9)}" href="data:image/png;base64,${data.toString("base64")}"${maybe(40, () => `preserveAspectRatio="${one(["none", "xMinYMin slice", "xMaxYMax meet"])}"`)}${maybe(20, () => 'image-rendering="pixelated"')}${maybe(30, () => `transform="${turn()}"`)}/>`, ""];
    }
    /** A part of the drawing: a shape, or something with shapes in it */
    function part(deep = 0) {
        const kind = some(100), id = "g" + ids++;
        if (own && often(45)) return often(60) ? words() : image();
        if (kind < 58 || deep > 2) return shape();
        const inner = Array.from({ length: between(1, 3) }, () => part(deep + 1)), text = inner.map(([t]) => t).join(""), defs = inner.map(([, d]) => d).join("");
        if (kind < 70) return [`<g${maybe(60, () => `transform="${turn()}"`)}${maybe(50, () => `opacity="${two(real(0.1, 1))}"`)}${maybe(20, () => `fill="${color()}"`)}>${text}</g>`, defs];
        if (kind < 79) return [`<g clip-path="url(#${id})">${text}</g>`, `${defs}<clipPath id="${id}"${maybe(20, () => `transform="${turn()}"`)}>${`<${outline()}${maybe(30, () => 'clip-rule="evenodd"')}/>`}</clipPath>`];
        if (kind < 85) { const [mask, needs] = shape(1); return [`<g mask="url(#${id})">${text}</g>`, `${defs}${needs}<mask id="${id}" maskUnits="userSpaceOnUse" x="0" y="0" width="${w}" height="${h}">${often(50) ? `<rect width="${w}" height="${h}" fill="${one(["#fff", "#888"])}"/>` : ""}${mask}</mask>`]; }
        if (kind < 91) return [Array.from({ length: between(1, 3) }, () => `<use href="#${id}"${maybe(70, () => `x="${at(-w / 3, w / 3)}" y="${at(-h / 3, h / 3)}"`)}${maybe(40, () => `transform="${turn()}"`)}/>`).join(""), `${defs}<defs><g id="${id}">${text}</g></defs>`];
        if (kind < 94) return [`<svg x="${at(0, w / 2)}" y="${at(0, h / 2)}" width="${length(0.9)}" height="${length(0.9)}" viewBox="0 0 ${w} ${h}"${maybe(40, () => `preserveAspectRatio="${one(["none", "xMinYMin", "xMidYMid slice", "xMaxYMax meet"])}"`)}>${text}</svg>`, defs];
        // librsvg doesn't convert the color of a light to linear light.
        const filter = one(filters)(), plain = !own && filter.includes("Lighting");
        return [`<g filter="url(#${id})">${text}</g>`, `${defs}<filter id="${id}" filterUnits="userSpaceOnUse" x="${-w}" y="${-h}" width="${3 * w}" height="${3 * h}"${maybe(plain ? 100 : 60, () => 'color-interpolation-filters="sRGB"')}>${filter}</filter>`];
    }
    return Array.from({ length: count }, () => { const [text, defs] = part(); return defs + text; });
}

/** The file of an example, or one with so many pixels more at each side */
export const svgOf = ({ w, h, source: { parts } }, more = 0) => {
    const [across, down] = [w, h].map(n => n + 2 * more);
    return Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${across}" height="${down}" viewBox="${-more} ${-more} ${across} ${down}">${parts.join("\n")}</svg>`);
};

/** The same picture from librsvg, which is in sharp. What it draws outside of the picture is lost for its filters. So it gets a larger one. */
export async function drawnByOthers({ w, h, source }, more = 40) {
    const data = await sharp(svgOf({ w, h, source }, more)).ensureAlpha().extract({ left: more, top: more, width: w, height: h }).raw().toBuffer();
    return new Uint32Array(new Uint8Array(data).buffer);
}

/** How much two pictures differ, as one sees it on white and on black: the largest difference of a channel after the mean of 5 × 5 pixels (for `near` = 2), and the mean of all */
export function apartBy(a, b, w, h, near = 2) {
    let most = 0, place = 0, sum = 0;
    for (const ground of [0, 255]) {
        const over = [a, b].map(list => { const out = new Float32Array(3 * w * h); list.forEach((p, i) => { const alpha = p >>> 24; for (let k = 0; k < 3; k++) out[3 * i + k] = ((p >>> 8 * k & 255) * alpha + ground * (255 - alpha)) / 255; }); return out; });
        const off = over[0].map((v, i) => v - over[1][i]);
        for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) for (let k = 0; k < 3; k++) {
            let all = 0;
            for (let j = -near; j <= near; j++) for (let i = -near; i <= near; i++) all += off[3 * (Math.min(h - 1, Math.max(0, y + j)) * w + Math.min(w - 1, Math.max(0, x + i))) + k];
            sum += Math.abs(off[3 * (y * w + x) + k]);
            if (Math.abs(all) / (2 * near + 1) ** 2 > most) most = Math.abs(all) / (2 * near + 1) ** 2, place = y * w + x;
        }
    }
    return { most, place, mean: sum / (6 * w * h) };
}

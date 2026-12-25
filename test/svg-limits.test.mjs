// SVG files which are made to need much time, or much of the stack. They are
// refused, or drawn, but never end the module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { convert, KotsubuError } from "kotsubu";
import { convertSvg, DRAW } from "../dist/engine/core.mjs";
import { instantiate } from "../dist/engine/modules.mjs";
import { flat } from "./inputs.mjs";
import { contentOf, repeated } from "./svg-prices.mjs";

const file = (content, more = 'width="1400" height="1400"') =>
    new TextEncoder().encode(`<svg xmlns="http://www.w3.org/2000/svg" ${more}>${content}</svg>`);
const every = 'width="1400" height="1400"', stops = '<stop stop-color="red"/><stop offset="1" stop-color="blue"/>';
const picture = `<image width="9" height="9" href="data:image/png;base64,${Buffer.from(flat.gray(4000, 2000)).toString("base64")}"/>`;

const slow = Object.entries({
    "links to links": '<g id="a0"/>' + Array.from({ length: 40 }, (_, i) => `<g id="a${i + 1}"><use href="#a${i}"/><use href="#a${i}"/></g>`).join(""),
    "rules for elements": `<style>${"*{x:y}".repeat(80000)}</style>${"<g/>".repeat(120000)}`,
    "gradients on top of each other": `<radialGradient id="a">${stops}</radialGradient>` + `<rect ${every} fill="url(#a)"/>`.repeat(9000),
    "filters": '<filter id="a"><feTurbulence baseFrequency=".1" numOctaves="24"/><feGaussianBlur stdDeviation="300"/></filter>' + `<rect ${every} filter="url(#a)"/>`.repeat(9000),
    "pictures": `<defs>${picture.replace("<image", '<image id="a"')}${picture.replace("<image", '<image id="b"')}</defs>` + '<use href="#a"/><use href="#b"/>'.repeat(3000),
}).map(([name, content]) => [name, async () => file(content)]);
// svg-prices.mjs has many more. Without the right price, these take minutes.
for (const name of ["many choices", "picture, webp groups"])
    slow.push([name, async () => repeated(await contentOf(name), 20)]);
for (const [name, make] of slow)
    test(`no file takes long because of ${name}`, async () => {
        const data = await make(), start = performance.now();
        await assert.rejects(convert(data), error => error instanceof KotsubuError && error.code === "LIMIT_EXCEEDED");
        // It is about 4 seconds on a laptop. This only finds what has no limit.
        assert(performance.now() - start < 60000);
    });

// Things that can contain others. Each level has its own number for its names.
const area = 'width="60" height="60"', half = 'patternUnits="userSpaceOnUse" width="40" height="40"';
const levels = {
    group: t => `<g>${t}</g>`,
    layer: t => `<g opacity=".9">${t}</g>`,
    turned: t => `<g transform="rotate(9)" opacity=".9" style="mix-blend-mode:hue">${t}</g>`,
    choice: t => `<switch><g>${t}</g></switch>`,
    viewport: t => `<svg x="1" ${area} viewBox="0 0 60 61" transform="rotate(3)">${t}</svg>`,
    use: (t, i) => `<defs><g id="u${i}">${t}</g></defs><use href="#u${i}"/>`,
    symbol: (t, i) => `<symbol id="s${i}" viewBox="0 0 60 60">${t}</symbol><use href="#s${i}" ${area} transform="rotate(3)"/>`,
    pattern: (t, i) => `<pattern id="p${i}" ${half}>${t}</pattern><rect ${area} fill="url(#p${i})"/>`,
    line: (t, i) => `<pattern id="l${i}" ${half}>${t}</pattern><rect ${area} fill="none" stroke="url(#l${i})" stroke-width="30" stroke-dasharray="9 1"/>`,
    letters: (t, i) => `<pattern id="t${i}" ${half}>${t}</pattern><text y="50" font-size="60" fill="url(#t${i})" stroke="url(#t${i})">ab</text>`,
    mask: (t, i) => `<mask id="m${i}">${t}</mask><rect ${area} mask="url(#m${i})"/>`,
    marker: (t, i) => `<marker id="k${i}" markerWidth="60" markerHeight="60" refX="30" refY="30" orient="3">${t}</marker><path d="M0 30H30V60" stroke="red" marker-mid="url(#k${i})"/>`,
    filter: (t, i) => `<defs><g id="i${i}">${t}</g></defs><filter id="f${i}"><feImage href="#i${i}"/></filter><rect ${area} filter="url(#f${i})"/>`,
    context: (t, i) => `<defs><g id="c${i}">${t}</g><path id="d${i}" d="M0 0H60V60" fill="context-fill" stroke="context-stroke"/></defs>` +
        `<pattern id="e${i}" ${half}><use href="#c${i}"/></pattern><g fill="url(#e${i})" stroke="url(#e${i})"><use href="#d${i}"/></g>`,
};
// These only contain shapes and texts.
const clips = {
    clip: (t, i) => `<clipPath id="a${i}">${t}</clipPath><rect ${area} clip-path="url(#a${i})"/>`,
    text: (t, i) => `<clipPath id="b${i}">${t}</clipPath><text y="50" clip-path="url(#b${i})">ab</text>`,
    both: (t, i) => `<clipPath id="g${i}">${t}</clipPath><clipPath id="h${i}" clip-path="url(#g${i})"><rect ${area}/></clipPath><rect ${area} clip-path="url(#h${i})"/>`,
};
const spans = { span: t => `<tspan dx="1">${t}</tspan>`, link: t => `<a>${t}</a>` };

const raster = readFileSync(new URL("../dist/wasm/raster.wasm", import.meta.url)), factory = await import("../dist/wasm/raster.mjs");
const wasm = new WebAssembly.Module(raster), size = 512 << 10;
// The stack grows down from the first value of the first global variable.
const top = (() => {
    const number = at => {
        let value = 0, shift = 0, byte;
        do {
            byte = raster[at++];
            value += (byte & 127) * 2 ** shift;
            shift += 7;
        } while (byte & 128);
        return [value, at];
    };
    for (let at = 8; ;) {
        const kind = raster[at], [length, start] = number(at + 1);
        if (kind === 6) {
            const [, first] = number(start);
            assert.deepEqual([...raster.subarray(first, first + 3)], [0x7f, 1, 0x41], "a variable, which starts with a constant");
            return number(first + 3)[0];
        }
        at = start + length;
    }
})();

// How many bytes of the stack it takes to draw a file
function stackFor(content) {
    const module = instantiate(factory.default, wasm);
    return Promise.resolve(module).then(m => {
        m.HEAPU8.fill(0xa5, top - size, top);
        const { status } = convertSvg(m, file(content, area), { width: 0, height: 0, quality: 80, format: "png" }, DRAW);
        assert(!status || status === 413, `${status}`);
        let at = top - size;
        while (m.HEAPU8[at] === 0xa5) at++;
        return top - at;
    });
}
const nested = (count, kind, inner) => Array.from({ length: count }, (_, i) => i).reduce((t, i) => kind(i)(t, i), inner);
const shape = `<rect ${area} fill="red" stroke="blue"/>`;

test("the stack is large enough for everything that can be inside of each other", async t => {
    const used = {};
    for (const [name, level] of Object.entries(levels))
        used[name] = Math.max(await stackFor(nested(70, () => level, shape)), await stackFor(nested(30, () => level, shape)));
    for (const [name, level] of Object.entries(clips)) used[name] = await stackFor(nested(70, () => level, shape));
    for (const [name, level] of Object.entries(spans)) used[name] = await stackFor(`<text y="20">${nested(70, () => level, "abc")}</text>`);
    // All of them mixed, in an order that is always the same
    let seed = 1;
    const some = n => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0, (seed >>> 8) % n), all = Object.values(levels);
    for (let round = 0; round < 100; round++) {
        const inner = round & 1 ? shape : `<text y="20" fill="none" stroke="red">${nested(9, () => spans.span, "abc")}</text>`;
        used["mixed " + round] = await stackFor(nested(20 + some(50), () => all[some(all.length)], inner));
    }
    const [name, most] = Object.entries(used).sort((a, b) => b[1] - a[1])[0];
    t.diagnostic(`${name} takes ${most} of ${size} bytes`);
    if (process.env.STACK) console.log(used);
    // Another compiler can need more than this one.
    assert(most < size * 0.7, `${name} takes ${most} of ${size} bytes`);
});

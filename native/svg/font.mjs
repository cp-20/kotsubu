// Turn a TrueType font into a table for text.c:
// node native/svg/font.mjs FONT.ttf LICENSE.txt OUT.h
//
// It works for simple fonts: outlines without instructions or parts of other glyphs, one table with
// pairs of letters, and no ligatures.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";

const LEAST = -1024; // of all coordinates. The most is LEAST + 4095.
const ON = 1 << 24, LAST = 1 << 25;

const [path, license, out] = process.argv.slice(2), font = readFileSync(path);
const tables = {};
for (let i = 0; i < font.readUInt16BE(4); i++) {
    const at = 12 + 16 * i, start = font.readUInt32BE(at + 8);
    tables[font.toString("latin1", at, at + 4)] = font.subarray(start, start + font.readUInt32BE(at + 12));
}
assert(!tables.GSUB && !tables.GPOS, "a font with rules for other letters");

/** The glyph of each character */
function characters(cmap) {
    let at;
    for (let i = 0; i < cmap.readUInt16BE(2); i++)
        if (cmap.readUInt32BE(4 + 8 * i) === 0x30001) at = cmap.readUInt32BE(8 + 8 * i);
    assert(at && cmap.readUInt16BE(at) === 4, "a font without a simple table of Unicode characters");
    const size = cmap.readUInt16BE(at + 6), number = (list, i) => cmap.readUInt16BE(at + 14 + list * size + (list ? 2 : 0) + i);
    const found = new Map();
    for (let i = 0; i < size; i += 2) {
        const [end, start, move, offset] = [0, 1, 2, 3].map(list => number(list, i));
        for (let c = start; c <= Math.min(end, 0xfffe); c++) {
            const listed = offset ? number(3, i + offset + 2 * (c - start)) : c, glyph = listed + move & 0xffff;
            if (glyph && (listed || !offset)) found.set(c, glyph);
        }
    }
    return found;
}

/** Lists of points: x, y, and whether it is on the outline */
function contours(glyph) {
    if (!glyph.length) return [];
    const count = glyph.readInt16BE(0);
    assert(count > 0, "a glyph that is made of others");
    const ends = Array.from({ length: count }, (_, i) => glyph.readUInt16BE(10 + 2 * i)), flags = [];
    let at = 12 + 2 * count + glyph.readUInt16BE(10 + 2 * count);
    while (flags.length <= ends.at(-1)) {
        const flag = glyph[at++], times = flag & 8 ? glyph[at++] + 1 : 1;
        for (let i = 0; i < times; i++) flags.push(flag);
    }
    const [x, y] = [[2, 16], [4, 32]].map(([short, same]) => {
        let value = 0;
        return flags.map(flag => {
            if (flag & short) value += flag & same ? glyph[at++] : -glyph[at++];
            else if (!(flag & same)) {
                value += glyph.readInt16BE(at);
                at += 2;
            }
            return value;
        });
    });
    const points = flags.map((flag, i) => [x[i], y[i], flag & 1]);
    return ends.map((end, i) => points.slice(i ? ends[i - 1] + 1 : 0, end + 1));
}

/** Each contour starts with a point on the outline. */
function pack(contour) {
    const first = contour.findIndex(point => point[2]);
    assert(first >= 0 && contour.length > 1);
    assert(contour.every(([x, y]) => x >= LEAST && y >= LEAST && x < LEAST + 4096 && y < LEAST + 4096));
    const packed = [...contour.slice(first), ...contour.slice(0, first)].map(([x, y, on]) => x - LEAST | y - LEAST << 12 | (on && ON));
    packed[packed.length - 1] |= LAST;
    return packed;
}

/** How much closer two glyphs are to each other */
function pairs(kern) {
    const found = [];
    for (let i = 0, at = 4; i < kern.readUInt16BE(2); i++) {
        assert.equal(kern.readUInt16BE(at + 4), 1);
        for (let j = 0, pair = at + 14; j < kern.readUInt16BE(at + 6); j++, pair += 6)
            found.push([kern.readUInt16BE(pair), kern.readUInt16BE(pair + 2), kern.readInt16BE(pair + 4)]);
        at += kern.readUInt16BE(at + 2);
    }
    return found;
}

const { head, hhea, post, loca, glyf, hmtx, "OS/2": os2 } = tables, long = head.readInt16BE(50);
const place = glyph => long ? loca.readUInt32BE(4 * glyph) : 2 * loca.readUInt16BE(2 * glyph);
const given = characters(tables.cmap);
// Combining marks would need a place above or below the letter before them.
const known = [...given.keys()].filter(c => !/\p{M}/u.test(String.fromCodePoint(c))).sort((a, b) => a - b);
const number = new Map(known.map((c, i) => [given.get(c), i]));
assert(number.size === known.length && known.length < 255, "one glyph for several characters, or too many");

const shapes = known.map(c => contours(glyf.subarray(place(given.get(c)), place(given.get(c) + 1))));
const points = shapes.map(shape => shape.flatMap(pack)), every = shapes.flat(2), starts = [0];
for (const list of points) starts.push(starts.at(-1) + list.length);
const close = pairs(tables.kern).filter(([left, right]) => number.has(left) && number.has(right))
    .map(([left, right, move]) => [number.get(left), number.get(right), move]).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
const widths = hhea.readUInt16BE(34);

const values = {
    UNITS: head.readUInt16BE(18), GLYPHS: known.length, POINTS: starts.at(-1), PAIRS: close.length,
    ASCENT: hhea.readInt16BE(4), DESCENT: hhea.readInt16BE(6), X_HEIGHT: os2.readInt16BE(86),
    UNDERLINE: post.readInt16BE(8), THICKNESS: post.readInt16BE(10), STRIKE: os2.readInt16BE(28),
    LOWERED: os2.readInt16BE(16), RAISED: os2.readInt16BE(24), LEAST,
    // A box around all glyphs
    LEFT: Math.min(...every.map(p => p[0])), RIGHT: Math.max(...every.map(p => p[0])),
    BOTTOM: Math.min(...every.map(p => p[1])), TOP: Math.max(...every.map(p => p[1])),
};

function array(type, name, size, list) {
    const lines = ["\t"];
    for (const value of list) {
        if (lines.at(-1).length + `${value},`.length > 150) lines.push("\t");
        lines[lines.length - 1] += `${value},`;
    }
    return `static const ${type} ${name}[${size}] = {\n${lines.join("\n")}\n};\n`;
}

writeFileSync(out, `/* Made by font.mjs from a font under the SIL Open Font License, version 1.1.
 * ${readFileSync(license, "utf8").split("\n")[0].trim()} */
#pragma once
#include <stdint.h>

enum {
${Object.entries(values).map(([name, value]) => `\tFONT_${name} = ${value},\n`).join("")}};
` + array("uint16_t", "font_characters", "FONT_GLYPHS", known)
    + array("uint16_t", "font_widths", "FONT_GLYPHS", known.map(c => hmtx.readUInt16BE(4 * Math.min(given.get(c), widths - 1))))
    + array("uint16_t", "font_starts", "FONT_GLYPHS + 1", starts)
    + array("uint32_t", "font_points", "FONT_POINTS", points.flat())
    + array("uint16_t", "font_edges", "FONT_GLYPHS + 1", starts.map((_, i) => close.filter(pair => pair[0] < i).length))
    + array("uint8_t", "font_next", "FONT_PAIRS", close.map(pair => pair[1]))
    + array("int16_t", "font_moves", "FONT_PAIRS", close.map(pair => pair[2])));

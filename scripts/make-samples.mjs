// node scripts/make-samples.mjs: writes src/engine/samples.mjs, the PNG files that warmUp() converts. Without its writer for
// PNG, Kotsubu cannot make them there. They have to be small, because they are a part of each Worker.
import { writeFileSync } from "node:fs";
import { deflateSync } from "node:zlib";
import { chunk } from "../test/inputs.mjs";

function png(width, height, { palette, filter, pixel }) {
    const n = palette ? 1 : 3, rows = [];
    let above = Buffer.alloc(n * width);
    for (let y = 0; y < height; y++) {
        const row = Buffer.from(Array.from({ length: width }, (_, x) => pixel(x, y)).flat()), kind = filter(y);
        rows.push(kind, ...row.map((value, i) => {
            const a = row[i - n] ?? 0, b = above[i], c = above[i - n] ?? 0, [x, y, z] = [b - c, a - c, a + b - 2 * c].map(Math.abs);
            return value - [0, a, b, a + b >> 1, x <= y && x <= z ? a : y <= z ? b : c][kind];
        }));
        above = row;
    }
    const head = Buffer.alloc(13);
    head.writeUInt32BE(width);
    head.writeUInt32BE(height, 4);
    head.set([8, palette ? 3 : 2], 8);
    const colors = palette ? [chunk("PLTE", Buffer.from(palette)), chunk("tRNS", Buffer.from([0]))] : [];
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), ...colors,
        chunk("IDAT", deflateSync(Buffer.from(rows), { level: 9, memLevel: 9 })), chunk("IEND")]);
}

// The areas of a screenshot, and rows of something like letters. All filters of PNG are there.
const letters = [0x9a, 0x35, 0xc6, 0x5b, 0xe1, 0x2d, 0x74, 0xb3];
const screenshot = png(528, 264, {
    filter: y => y % 16 ? (y >> 2) % 4 + 1 : 0,
    pixel(x, y) {
        if (y < 24) return [36, 48, 82];
        if (x < 96) return [240, 242, 246];
        const row = y % 16, part = x & 7, ink = letters[(x >> 3) % letters.length] >> (row >> 2) + (part >> 1) & 1;
        return row > 3 && row < 12 && x % 88 > 12 && part < 6 && ink ? [40, 52, 76] : [255, 255, 255];
    },
});
// A star on a round area, with a palette whose first color is transparent
const icon = png(112, 112, {
    palette: [0, 0, 0, 51, 136, 221, 255, 255, 255],
    filter: () => 0,
    pixel(x, y) {
        const radius = Math.hypot(x - 55.5, y - 55.5), angle = Math.atan2(y - 55.5, x - 55.5);
        return radius > 53 ? 0 : radius > 24 + 8 * Math.sin(5 * angle) ? 1 : 2;
    },
});
const file = ([name, about, data]) => `// ${about}\nexport const ${name} = "${data.toString("base64")}";\n`;
writeFileSync(new URL("../src/engine/samples.mjs", import.meta.url), `// PNG files for warmUp(), from scripts/make-samples.mjs\n\n${[
    ["screenshot", "528 × 264 pixels in RGB", screenshot], ["icon", "112 × 112 pixels with a palette", icon],
].map(file).join("")}`);
console.log(screenshot.length, icon.length);

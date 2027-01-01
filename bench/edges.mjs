// node bench/edges.mjs [--smoke | --every=N] [--part=I/N] [--package=dist] [--json=FILE]: do pictures with one color all around keep it?
//
// A product on white, or a logo on the color of its page, is seen as a box if the edge of the result has a slightly different color. So this converts
// each still picture whose outermost pixels all have one color, and compares these pixels with it. An edge has changed if most of its pixels aren't white or
// black any longer, or if they are more than 2 away from another color in red, green or blue. Less is the rounding between the colors of a screen and those in
// a file. It fails if that happens to an AVIF. Edges of WebP and JPEG are only listed. This takes some seconds for each picture that has such an edge.
import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import sharp from "sharp";
import { moving, present, scope } from "./pictures.mjs";

const option = (name, usual) => process.argv.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? usual;
const { convert } = await import(pathToFileURL(resolve(option("package", "dist"), "node.mjs")));
const accept = "image/avif,image/webp,*/*", sides = [360, 1000];
const ways = { usual: { accept }, small: { accept, effort: "small" }, dense: { accept, dpr: 2 }, avif: { format: "avif" }, webp: { format: "webp" }, jpeg: { format: "jpeg" } };
// The ground around this product is narrower than a block. So its edge has parts of the product, too, and is 1 off.
const known = new Set(["products/038"]);
sharp.concurrency(1);

const pixels = data => sharp(data, { limitInputPixels: false }).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });

/** All pixels at the edge, each as [red, green, blue, alpha] */
function edgeOf({ data, info: { width, height } }) {
    const places = [];
    for (let x = 0; x < width; x++) places.push(x, (height - 1) * width + x);
    for (let y = 1; y < height - 1; y++) places.push(y * width, y * width + width - 1);
    return places.map(at => data.subarray(4 * at, 4 * at + 4));
}

/** The color of an edge that has only one, and isn't transparent */
function colorOf(edge) {
    const [first] = edge;
    return first[3] === 255 && edge.every(p => p.every((value, i) => value === first[i])) ? [...first.subarray(0, 3)] : undefined;
}

const { there } = present(scope().chosen.filter(p => !moving.includes(p.group))), rows = [];
for (const { id, path } of there) {
    const file = readFileSync(path);
    for (const side of sides) {
        const size = { width: side, height: side };
        let color;
        try {
            // The same picture in this size without any loss
            color = colorOf(edgeOf(await pixels((await convert(file, { ...size, format: "png" })).data)));
        } catch { /* A file that isn't read has no edge. */ }
        if (!color) continue;
        for (const [way, options] of Object.entries(ways)) {
            let result;
            try {
                result = await convert(file, { ...size, ...options });
            } catch (error) {
                console.log(id, side, way, error.message);
                continue;
            }
            const apart = edgeOf(await pixels(result.data)).map(p => Math.max(...color.map((value, i) => Math.abs(p[i] - value)))).sort((a, b) => a - b);
            const strict = color.every(value => value === 255) || color.every(value => value === 0), middle = apart[apart.length >> 1];
            rows.push({ id, side, way, format: result.format, color, bytes: result.data.length, middle, most: apart.at(-1), changed: middle > (strict ? 0 : 2) });
        }
    }
}

for (const way of Object.keys(ways)) {
    const all = rows.filter(r => r.way === way), changed = all.filter(r => r.changed);
    console.log(`${way.padEnd(6)} ${String(all.length).padStart(4)} results, ${changed.length} with another color at the edge`);
    for (const r of changed) console.log(`    ${r.id}, ${r.side} pixels, ${r.format}: ${r.color.join(", ")} is off by ${r.middle}, at most ${r.most}`);
}
if (option("json")) writeFileSync(option("json"), JSON.stringify(rows));
process.exitCode = rows.some(r => r.changed && r.format === "avif" && !known.has(r.id)) ? 1 : 0;

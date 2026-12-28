// Which ways of writing do these PNG files need? Like ways.mjs, but for PNG files.
//
//     node native/proofs/ways-png.mjs FOLDER...
//
// A way is what one part of the writer does: the kind of colors, the filters of the rows, and the kinds of blocks and matches in the
// compressed data. Each file is read to its last byte, so a way only counts if the file has it. "Writers" in docs/proofs.md says
// what is proven about each of them.
import { readdirSync, readFileSync, statSync } from "node:fs";
import { join } from "node:path";

const lengthOf = s => s < 265 ? [s - 254, 0] : s === 285 ? [258, 0] : [(4 + (s - 261) % 4) * 2 ** ((s - 261) >> 2) + 3, (s - 261) >> 2];
const distanceOf = s => s < 4 ? [s + 1, 0] : [(2 + s % 2) * 2 ** ((s >> 1) - 1) + 1, (s >> 1) - 1];
const order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** The bytes of a zlib stream and its blocks: { kind, last, from, literals, matches, copied, longest, after, own }. `after` counts matches
 * without a literal before them, and `own` those that copy bytes which they have just written. */
export function readStream(data) {
    let at = 16;
    const bit = () => { if (at >= 8 * data.length) throw new Error("the data ends too early"); const b = data[at >> 3] >> (at & 7) & 1; at++; return b; };
    const bits = n => { let x = 0; for (let i = 0; i < n; i++) x += bit() * 2 ** i; return x; };
    const codeOf = lengths => {
        const counts = Array(16).fill(0), sorted = lengths.flatMap((n, s) => n ? [[n, s]] : []).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(([, s]) => s);
        for (const n of lengths) if (n) counts[n]++;
        return () => {
            for (let n = 1, word = 0, first = 0, before = 0; n < 16; n++) {
                word = 2 * word + bit(); first *= 2;
                if (word - first < counts[n]) return sorted[before + word - first];
                first += counts[n]; before += counts[n];
            }
            throw new Error("no such codeword");
        };
    };
    const fixed = [codeOf(Array.from({ length: 288 }, (_, i) => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8)), codeOf(Array(30).fill(5))];
    const readCodes = () => {
        const all = 257 + bits(5), distances = 1 + bits(5), first = Array(19).fill(0), n = 4 + bits(4), lengths = [];
        for (let i = 0; i < n; i++) first[order[i]] = bits(3);
        const read = codeOf(first);
        while (lengths.length < all + distances) {
            const s = read();
            if (s < 16) lengths.push(s);
            else { const x = s === 16 ? lengths.at(-1) : 0; for (let k = s === 16 ? 3 + bits(2) : s === 17 ? 3 + bits(3) : 11 + bits(7); k; k--) lengths.push(x); }
        }
        return [codeOf(lengths.slice(0, all)), codeOf(lengths.slice(all))];
    };
    const out = [], blocks = [];
    for (let last = 0; !last;) {
        const from = at;
        last = bit();
        const kind = ["stored", "fixed codes", "own codes"][bits(2)], block = { kind, last, literals: 0, matches: 0, copied: 0, longest: 0, after: 0, own: 0 };
        if (kind === undefined) throw new Error("no such kind of block");
        blocks.push(block);
        if (kind === "stored") {
            at = Math.ceil(at / 8) * 8;
            const n = bits(16); at += 16;
            for (let i = 0; i < n; i++) out.push(data[at / 8 + i]);
            at += 8 * n; block.literals = n;
        } else {
            const [symbol, distance] = kind === "fixed codes" ? fixed : readCodes();
            for (let s, match = false; (s = symbol()) !== 256;) {
                if (s < 256) { out.push(s); block.literals++; match = false; continue; }
                const [n, more] = lengthOf(s), length = n + bits(more), [d, far] = distanceOf(distance()), back = d + bits(far);
                if (back > out.length) throw new Error("a match begins before the data");
                for (let i = 0; i < length; i++) out.push(out[out.length - back]);
                block.matches++; block.copied += length; block.longest = Math.max(block.longest, length);
                block.after += match; block.own += back < length; match = true;
            }
        }
        block.bits = at - from;
    }
    return { bytes: Uint8Array.from(out), blocks, end: Math.ceil(at / 8) + 4 };
}

/** Everything that the ways are made of */
export function readPng(file) {
    const parts = [];
    let head, colors = 0, transparent = false;
    for (let i = 8; i < file.length;) {
        const n = file.readUInt32BE(i), type = file.toString("latin1", i + 4, i + 8), data = file.subarray(i + 8, i + 8 + n);
        if (type === "IHDR") head = { w: data.readUInt32BE(0), h: data.readUInt32BE(4), depth: data[8], kind: data[9] };
        if (type === "PLTE") colors = n / 3;
        if (type === "tRNS") transparent = true;
        if (type === "acTL") head.moves = true;
        if (type === "IDAT") parts.push(data);
        i += 12 + n;
    }
    const data = Buffer.concat(parts), stream = readStream(data), channels = [1, 0, 3, 1, 2, 0, 4][head.kind], row = 1 + Math.ceil(head.w * channels * head.depth / 8), filters = [0, 0, 0, 0, 0];
    if (stream.bytes.length !== row * head.h) throw new Error("the data has another size than the picture");
    for (let y = 0; y < head.h; y++) filters[stream.bytes[y * row]]++;
    return { ...head, colors, transparent, chunks: parts.length, size: data.length, exact: stream.end === data.length, raw: stream.bytes.length, filters, blocks: stream.blocks };
}

const filterNames = ["none", "left", "up", "average", "Paeth"];
/** The ways of a file by the part of the writer: one for the colors, one for the filters, and all kinds of the others */
export function waysOf(p) {
    const used = p.filters.flatMap((n, i) => n ? [i] : []), some = f => p.blocks.some(f);
    return {
        colors: p.kind === 3 ? `table, ${p.depth} bits` : { 0: "gray", 2: "RGB", 4: "gray with alpha", 6: "RGBA" }[p.kind],
        filters: used.join() === "0" ? "none" : used.every(f => f === 0 || f === 2) && p.kind === 3 ? "none, and up for equal rows" : used.includes(0) ? "some rows without" : used.length === 1 ? "the same for all rows" : "several",
        blocks: [...new Set(p.blocks.map(b => b.kind))].sort().join(" and "),
        parts: p.blocks.length === 1 ? "one block" : p.blocks.length < 5 ? "2 to 4 blocks" : "5 blocks or more",
        matches: !some(b => b.matches) ? "none" : some(b => b.after) ? "also one behind the other" : "only with literals between them",
        size: p.raw <= 66000 ? "all bytes fit into the window" : "larger than the window",
    };
}

if (process.argv[1] === import.meta.filename) {
    const files = process.argv.slice(2).flatMap(path => statSync(path).isDirectory() ? readdirSync(path, { recursive: true }).map(name => join(path, name)) : [path]).filter(name => name.endsWith(".png"));
    if (!files.length) { console.log("No PNG files. Say in which folders they are."); process.exit(1); }
    const found = files.map(name => readPng(readFileSync(name))), sum = (list, f) => list.reduce((s, x) => s + f(x), 0), bytes = sum(found, p => p.size);
    const percent = (a, b) => (b ? `${(100 * a / b).toFixed(1)} %` : "-").padStart(8), blocks = found.flatMap(p => p.blocks), rows = sum(found, p => p.h);
    const table = (title, name) => {
        console.log(`\n${title}: pictures, and bytes of their data`);
        for (const [way, list] of [...Map.groupBy(found, name)].sort((a, b) => b[1].length - a[1].length).slice(0, 24)) console.log(`${percent(list.length, found.length)} ${percent(sum(list, p => p.size), bytes)}  ${way}`);
    };
    for (const part of ["colors", "filters", "blocks", "parts", "matches", "size"]) table(part, p => waysOf(p)[part]);
    table("all together", p => Object.values(waysOf(p)).join(" | "));
    console.log("\nfilters: rows");
    for (const [i, name] of filterNames.entries()) console.log(`${percent(sum(found, p => p.filters[i]), rows)}  ${name}`);
    console.log("\nblocks: number, and bits");
    for (const [kind, list] of Map.groupBy(blocks, b => b.kind)) console.log(`${percent(list.length, blocks.length)} ${percent(sum(list, b => b.bits), sum(blocks, b => b.bits))}  ${kind}`);
    const [matches, literals, copied] = ["matches", "literals", "copied"].map(k => sum(blocks, b => b[k]));
    console.log(`\n${percent(copied, copied + literals)} of all bytes before compression are in ${matches} matches, the others are ${literals} literals`);
    console.log(`${percent(sum(blocks, b => b.after), matches)} of the matches begin where another one ends, ${percent(sum(blocks, b => b.own), matches)} copy bytes that they have just written`);
    console.log(`${found.length} pictures in ${files.length} files, ${found.filter(p => p.moves).length} are the first frame of an animation, ${found.filter(p => p.chunks > 1).length} have several IDAT chunks`);
    if (!found.every(p => p.exact)) console.log(`${found.filter(p => !p.exact).length} pictures have bytes behind their data, so this program or their writer is wrong`);
}

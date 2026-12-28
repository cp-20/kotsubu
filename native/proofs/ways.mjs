// Which ways of writing do these lossless WebP files need, and how many of the files only need ways with a proof?
//
//     node native/proofs/ways.mjs FOLDER...
//
// A way is what one part of the writer does: a table of colors, predictions, copies, and so on. Each file is read to its last pixel,
// so a way only counts if the file has it. `proven` below has the lists of ways that a file can have so that Lean proves the whole
// file, from the pixels to the bytes: see "Writers" in docs/proofs.md.
import { readdirSync, readFileSync, statSync } from "node:fs";
import { join } from "node:path";

/** Files with exactly these ways are proven. The first way of a list names the function that writes the file. */
const proven = [["the simple way"], ["the fast way with a table"], ["the frame that changes nothing"]];
/** The payload of `hold` in native/webp.c. The theorem `hold_right` in Spec/WriterHold.lean is about these bytes. */
const hold = Buffer.from([0x2f, 0, 0, 0, 0x10, 0x88, 0x88, 0x08]);
/** For still pictures with these ways, Lean proves the part from the list of indices and copies to the bytes, and that a reader gets the
 *  indices and their colors back from them. That the list stands for the pixels isn't proven. */
const inPart = [["a table of up to 16 colors"], ["a table of more colors"], ["a table of up to 16 colors", "copies"], ["a table of more colors", "copies"]];

const order = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/** All that the data of a VP8L chunk has: { w, h, transforms, cacheBits, groups, literals, copies, those from further away than the
 *  row above or the pixel on the left, cached, and the bytes up to the last pixel } */
export function readWays(data) {
    let at = 0;
    const bit = () => { if (at >= 8 * data.length) throw new Error("the file ends too early"); const b = data[at >> 3] >> (at & 7) & 1; at++; return b; };
    const bits = n => { let x = 0; for (let i = 0; i < n; i++) x += bit() * 2 ** i; return x; };
    // A code is a map from the length and the bits of each codeword to its symbol.
    const codeOf = lengths => {
        const used = lengths.flatMap((n, s) => n ? [[n, s]] : []).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        if (used.length === 1) return () => used[0][1];
        const words = new Map();
        let next = 0, long = 0;
        for (const [n, s] of used) { next *= 2 ** (n - long); long = n; words.set(n * 65536 + next++, s); }
        if (!used.length || next !== 2 ** long) throw new Error("a code isn't complete");
        return () => { let x = 0; for (let n = 1; n < 16; n++) { x = 2 * x + bit(); const s = words.get(n * 65536 + x); if (s !== undefined) return s; } throw new Error("no such codeword"); };
    };
    const readCode = size => {
        const lengths = Array(size).fill(0);
        if (bit()) {
            const two = bit(), wide = bit();
            lengths[bits(wide ? 8 : 1)] = 1;
            if (two) lengths[bits(8)] = 1;
            return codeOf(lengths);
        }
        const first = Array(19).fill(0), n = 4 + bits(4);
        for (let i = 0; i < n; i++) first[order[i]] = bits(3);
        let left = bit() ? 2 + bits(2 + 2 * bits(3)) : size, last = 8;
        const read = codeOf(first);
        for (let i = 0; i < size && left; left--) {
            const s = read();
            if (s < 16) { lengths[i++] = s; if (s) last = s; continue; }
            const run = s === 16 ? 3 + bits(2) : s === 17 ? 3 + bits(3) : 11 + bits(7);
            for (let k = 0; k < run; k++) lengths[i++] = s === 16 ? last : 0;
        }
        return codeOf(lengths);
    };
    const value = s => { if (s < 4) return s + 1; const n = s - 2 >> 1; return (2 + s % 2) * 2 ** n + bits(n) + 1; };
    const image = (w, h, main) => {
        const cacheBits = bit() ? bits(4) : 0;
        let shift = 0, map, groups = 1;
        if (main && bit()) {
            shift = 2 + bits(3);
            const tiles = image(Math.ceil(w / 2 ** shift), Math.ceil(h / 2 ** shift), false);
            map = tiles.pixels.map(p => p >>> 8 & 0xffff);
            groups = Math.max(...map) + 1;
            map.w = tiles.w;
        }
        const codes = Array.from({ length: groups }, () => [280 + (cacheBits ? 2 ** cacheBits : 0), 256, 256, 256, 40].map(readCode));
        const all = w * h, pixels = [], cache = new Uint32Array(2 ** cacheBits), found = { w, h, cacheBits, groups, literals: 0, copies: 0, far: 0, cached: 0, pixels };
        const push = p => { pixels.push(p); if (cacheBits) cache[Math.imul(p, 0x1e35a7bd) >>> 32 - cacheBits] = p; };
        while (pixels.length < all) {
            const x = pixels.length % w, y = Math.floor(pixels.length / w), code = codes[map ? map[(y >> shift) * map.w + (x >> shift)] : 0], green = code[0]();
            if (green < 256) { const red = code[1](), blue = code[2](), alpha = code[3](); push((alpha << 24 | red << 16 | green << 8 | blue) >>> 0); found.literals++; }
            else if (green < 280) {
                const length = value(green - 256), distance = value(code[4]());
                // The pixels of a main image don't matter here, except for those in the cache. Only their number does.
                const back = distance > 120 ? distance - 120 : near(distance, w);
                for (let i = 0; i < length; i++) push(pixels[pixels.length - back]);
                found.copies++, found.far += distance > 2;
            } else { push(cache[green - 280]); found.cached++; }
        }
        return found;
    };
    if (bits(8) !== 0x2f) throw new Error("no lossless WebP");
    const w = bits(14) + 1, h = bits(14) + 1, transforms = [];
    bits(4);
    let inner = w;
    while (bit()) {
        const type = bits(2);
        if (type === 2) { transforms.push({ type: "green" }); continue; }
        if (type === 3) {
            const colors = bits(8) + 1;
            image(colors, 1, false);
            transforms.push({ type: "table", colors });
            inner = Math.ceil(w / (colors <= 2 ? 8 : colors <= 4 ? 4 : colors <= 16 ? 2 : 1));
            continue;
        }
        const size = bits(3) + 2, tiles = image(Math.ceil(inner / 2 ** size), Math.ceil(h / 2 ** size), false);
        transforms.push({ type: type ? "factors" : "predictions", size, modes: new Set(tiles.pixels.map(p => p >>> 8 & 255)).size });
    }
    const { cacheBits, groups, literals, copies, far, cached } = image(inner, h, true);
    return { w, h, transforms, cacheBits, groups, literals, copies, far, cached, bytes: Math.ceil(at / 8), holds: hold.equals(data) };
}

// RFC 9649, 3.6.2.2.1: the pixels nearby in the order of how far away they are
const nearby = Array.from({ length: 8 * 16 }, (_, i) => [i % 16 - 7, i >> 4]).filter(([x, y]) => y > 0 || x > 0)
    .sort(([a, b], [c, d]) => a * a + b * b - c * c - d * d || Math.abs(a) - Math.abs(c) || c - a);
const near = (code, w) => Math.max(1, nearby[code - 1][0] + nearby[code - 1][1] * w);

/** The names of the ways that a file, or a frame of an animation, has. The first one names the function that writes it. */
export function waysOf({ transforms, cacheBits, groups, copies, far, cached, holds }, frame = false) {
    const is = transforms.map(t => t.type).join(" "), table = transforms.find(t => t.type === "table");
    // Only vp8l_write_plain() takes green away first, and has tiles of 512 pixels.
    if (frame && holds) return ["the frame that changes nothing"];
    // vp8l_colors() finds only the nearest copies, and always writes a byte for each index. The search of the first frame can find the same.
    if (frame && is === "table" && table.colors > 16 && groups === 1 && !cacheBits && !far) return ["the fast way with a table"];
    const first = is === "green predictions" && transforms[1].size === 9 ? "the simple way" : table ? `a table of ${table.colors <= 16 ? "up to 16" : "more"} colors` : is.includes("predictions") ? "predictions" : "colors as they are";
    return [first, ...is.includes("factors") ? ["factors between colors"] : [], ...copies ? ["copies"] : [], ...cacheBits && cached ? ["the cache"] : [], ...groups > 1 ? ["groups of codes"] : []];
}

/** The data of all VP8L chunks of a file, also inside of frames. Those have `frame`. */
function chunks(file, from = 12, to = file.length, frame = false) {
    const found = [];
    for (let i = from; i + 8 <= to;) {
        const name = file.toString("latin1", i, i + 4), size = file.readUInt32LE(i + 4);
        if (name === "VP8L") found.push({ data: file.subarray(i + 8, i + 8 + size), frame });
        if (name === "ANMF") found.push(...chunks(file, i + 24, i + 8 + size, true));
        i += 8 + size + size % 2;
    }
    return found;
}

if (process.argv[1] === import.meta.filename) {
    const files = process.argv.slice(2).flatMap(path => statSync(path).isDirectory() ? readdirSync(path, { recursive: true }).map(name => join(path, name)) : [path]).filter(name => name.endsWith(".webp"));
    if (!files.length) { console.log("No WebP files. Say in which folders they are."); process.exit(1); }
    let longer = 0;
    const kinds = new Map(), sum = { files: 0, pictures: 0, bytes: 0, proven: 0, provenBytes: 0, part: 0, partBytes: 0 }, among = (lists, ways) => lists.some(list => list.join() === ways.join());
    for (const name of files) {
        const parts = chunks(readFileSync(name));
        if (!parts.length) continue;
        let whole = true, most = true;
        for (const { data, frame } of parts) {
            const read = readWays(data), ways = waysOf(read, frame), right = among(proven, ways), part = right || among(inPart, ways), kind = `${ways.join(", ")}${frame ? " (a frame)" : ""}`, k = kinds.get(kind) ?? { pictures: 0, bytes: 0, says: right ? "proven" : part ? "in part" : "" };
            if (read.bytes !== data.length) longer++;
            k.pictures++, k.bytes += data.length, kinds.set(kind, k);
            sum.pictures++, sum.bytes += data.length, sum.provenBytes += right ? data.length : 0, sum.partBytes += part ? data.length : 0;
            whole &&= right, most &&= part;
        }
        sum.files++, sum.proven += whole, sum.part += most;
    }
    const percent = (a, b) => b ? `${(100 * a / b).toFixed(1)} %` : "-";
    for (const [kind, { pictures, bytes, says }] of [...kinds].sort((a, b) => b[1].pictures - a[1].pictures)) console.log(`${String(pictures).padStart(6)} pictures ${percent(pictures, sum.pictures).padStart(7)}  ${percent(bytes, sum.bytes).padStart(7)} of the bytes  ${says.padEnd(9)}${kind}`);
    console.log(`${sum.proven} of ${sum.files} files with lossless WebP (${percent(sum.proven, sum.files)}) only have ways with a proof, and ${percent(sum.provenBytes, sum.bytes)} of the bytes of their pictures`);
    console.log(`${sum.part} of them (${percent(sum.part, sum.files)}) have a proof at least for the part behind the list of indices and copies, and ${percent(sum.partBytes, sum.bytes)} of the bytes`);
    if (longer) console.log(`${longer} pictures don't end with their last pixel, so this program or their writer is wrong`);
}

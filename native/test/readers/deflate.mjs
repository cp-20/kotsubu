// Is zlib_says(), which the proofs of the zlib reader have (native/zlib-says.h), the same program as
// step() in native/proofs/Spec/DeflatePlaces.lean? After each step for a random stream, both have to know the same.
// Then the reader has to give the bytes which the definition has for the stream, if there are any.
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { constants, deflateRawSync } from "node:zlib";
import { chanceFor, many, parts } from "./sources.mjs";
import { Bits, codes, dynamic, expand, fixed, pair, stored } from "./writers/png.mjs";

const { some, one, between, often, noise } = chanceFor(51), build = new URL("../../../build/", import.meta.url).pathname;
const { Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE, Z_DEFAULT_STRATEGY } = constants;

// The lengths of a complete code for `count` symbols: split a codeword until there are enough. Not all symbols get one.
function complete(count, wanted, most) {
    const used = Math.min(count, wanted), found = [1, 1], sizes = Array(count).fill(0), deep = often(30);
    while (found.length < used) {
        const i = deep ? found.length - 1 : some(found.length);
        if (found[i] === most) {
            const free = found.findIndex(n => n < most);
            found.push(++found[free]);
        } else found.push(++found[i]);
    }
    const symbols = many(count, i => i);
    for (const n of found) sizes[symbols.splice(some(symbols.length), 1)[0]] = n;
    return sizes;
}

// Symbols that these codes have. Copies stay inside of what is there, but not always.
function symbols([literals, distances], count, before) {
    const items = [], usable = many(286, i => i).filter(i => literals[i] && i !== 256), far = many(30, i => i).filter(i => distances[i]);
    let there = before;
    for (let i = 0; i < count && usable.length; i++) {
        const symbol = one(usable);
        if (symbol < 256) {
            items.push(symbol);
            there++;
        } else if (far.length) {
            const extra = symbol < 265 || symbol === 285 ? 0 : symbol - 261 >> 2, d = one(far), more = d < 4 ? 0 : (d >> 1) - 1;
            const item = [symbol, some(1 << extra), d, some(1 << more)];
            if (distanceOf(item) > there && often(99.9)) continue;
            items.push(item);
            there += expand([item]).length;
        }
    }
    items.push(256);
    return { items, there };
}
// How far back a copy starts
const distanceOf = ([, , d, more]) => (d < 4 ? d + 1 : (2 + d % 2 << (d >> 1) - 1) + 1) + more;

// A stream with blocks of all kinds
function blocks() {
    const bits = new Bits(), count = 1 + some(4);
    let there = 0;
    for (let i = 0; i < count; i++) {
        const last = i === count - 1, kind = some(8), size = one([some(4), some(40), some(400)]);
        if (kind === 0) {
            const data = noise(one([0, some(30), some(300)]));
            stored(bits, data, last, often(3) ? 1 : 0);
            there += data.length;
            continue;
        }
        if (kind === 1) {
            const next = symbols([Array(288).fill(8), Array(32).fill(5)], size, there);
            fixed(bits, next.items, last);
            there = next.there;
            continue;
        }
        // A block can have one codeword for distances, or none.
        const literals = complete(between(257, 286), between(2, one([4, 30, 257])), 15), distances = often(10) ? [often(50) ? 1 : 0] : complete(between(2, 32), between(2, one([2, 32])), 15);
        const all = often(2) ? Array(257).fill(0) : literals;
        if (!all[256]) {
            const from = all.findIndex(n => n);
            if (from >= 0) [all[256], all[from]] = [all[from], 0];
            else all[256] = 1;
        }
        const next = symbols([all, distances], size, there);
        dynamic(bits, next.items, [all, distances], { last, ...often(50) && shorter([...all, ...distances]) });
        there = next.there;
    }
    return bits.bytes();
}

// Describe the lengths with repetitions, and with a random code for that.
function shorter(sizes) {
    const runs = [];
    for (let i = 0; i < sizes.length;) {
        let n = 1;
        while (i + n < sizes.length && sizes[i + n] === sizes[i]) n++;
        if (often(20)) n = 1 + some(n);
        if (!sizes[i] && n >= 11) runs.push([18, (n = Math.min(n, 138)) - 11]);
        else if (!sizes[i] && n >= 3) runs.push([17, (n = Math.min(n, 10)) - 3]);
        else if (n > 3) {
            n = Math.min(n, 7);
            runs.push(sizes[i], [16, n - 4]);
        } else {
            n = 1;
            runs.push(sizes[i]);
        }
        i += n;
    }
    return { runs };
}

// One thing that just keeps a rule, or just breaks it. The reader has another way for the last bytes, so there can
// be more behind it.
const edges = {
    symbol(bits) {
        fixed(bits, [...noise(some(20)), one([285, 286, 287])].map(v => v === 285 ? [285, 0, 0, 0] : v), false);
    },
    distance(bits) {
        fixed(bits, [...noise(1 + some(20))], false);
        bits.code([1 + some(8), 7]);
        bits.code([one([0, 30, 31]), 5]);
    },
    // As far back as possible, and one more
    start(bits) {
        const many = often(50) ? 1 + some(700) : between(24570, 33100), items = [...noise(Math.min(many, 1 + some(40)))], own = often(50);
        const sizes = [Array(286).fill(8, 0, 226).fill(9, 226), Array(30).fill(5, 0, 28).fill(4, 28)];
        let there = items.length;
        for (; there + 258 <= many; there += 258) items.push(pair(258, 1 + some(there)));
        items.push(...noise(many - there));
        const last = pair(one([3, 5, 20, 258]), Math.min(many + some(2), 32768)), rest = [...noise(some(30)), 256];
        if (own) dynamic(bits, [...items, last, ...rest], sizes);
        else fixed(bits, [...items, last, ...rest]);
    },
    repeat(bits) {
        const runs = one([[[16, some(4)]], [0, [16, some(4)]]]);
        dynamic(bits, [], [complete(257, 100, 15), complete(20, 10, 15)], { runs: [...runs, ...Array(300).fill(4)] });
    },
    // The last run ends with the lengths, or one behind them.
    count(bits) {
        const sizes = [complete(270, 100, 15), Array(20).fill(0)];
        if (!sizes[0][256]) sizes[0][256] = sizes[0].splice(sizes[0].findIndex(n => n), 1, 0)[0];
        dynamic(bits, [256], sizes, { runs: [...sizes[0], ...Array(9).fill(0), [18, some(2)]] });
    },
    end(bits) {
        const sizes = complete(286, 100, 15);
        if (often(70) && sizes[256]) [sizes[256], sizes[sizes.indexOf(0)]] = [0, sizes[256]];
        dynamic(bits, [], [sizes, [1, 1]]);
    },
    more(bits) {
        dynamic(bits, [], [[...Array(256).fill(9), 1, ...Array(one([29, 30, 31])).fill(0)], [1]]);
        noise(20).forEach(b => bits.number(b, 8));
    },
    // Codes with a bit too much or too little, and those with one codeword
    codes(bits) {
        const sizes = [complete(286, between(2, 200), 14), complete(30, between(2, 20), 14)], list = one(sizes), first = [...Array(13).fill(4), ...Array(6).fill(5)];
        const i = one(list.flatMap((n, k) => n ? [k] : []));
        if (often(20)) first[some(19)] += one([-1, 1]);
        else if (often(80)) list[i] = one([list[i] + 1, list[i] - 1, 0]);
        dynamic(bits, [], sizes, { first });
    },
    single(bits) {
        const sizes = [Array(257).fill(0), Array(5).fill(0)];
        sizes[0][256] = one([1, 1, 1, 2]);
        if (often(70)) sizes[1][some(5)] = one([1, 1, 2]);
        dynamic(bits, [256], sizes);
        if (often(50)) return;
        // Such a code for distances has a codeword without a meaning.
        const literals = [...complete(258, 257, 15)], far = [1];
        if (!literals[256] || !literals[257]) return;
        dynamic(bits, [literals.findIndex(n => n)], [literals, far], { last: false });
        bits.code(codes(literals).get(257));
        bits.number(some(2), 1);
    },
};
function edge(i) {
    const bits = new Bits();
    if (often(50)) stored(bits, noise(some(40)), false);
    Object.values(edges)[i % Object.keys(edges).length](bits);
    return Buffer.concat([bits.bytes(), noise(one([0, some(30), 400]))]);
}

// What zlib writes for some text
function byZlib() {
    const words = many(1 + some(30), () => noise(1 + some(12)).map(b => often(50) ? b : 97 + b % 9));
    const data = Buffer.concat(many(one([some(20), some(300), some(3000)]), () => one(words)));
    return deflateRawSync(data, { level: some(10), memLevel: 1 + some(9), windowBits: 9 + some(7), strategy: one([Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE, Z_DEFAULT_STRATEGY]) });
}

// Two bytes, mostly with the right remainder
function header() {
    const cmf = one([0x88, 0x98, 0x78, 0x79, 0x18, some(256)]), flags = some(8) << 5;
    return [cmf, flags + 31 - (cmf * 256 + flags) % 31 - (often(80) ? 0 : 1)];
}

// The place of a byte in the output comes first.
function file(start, data) {
    const place = Buffer.alloc(4);
    place.writeUInt32LE(some(one([10, 300, 3000, 40000])));
    return Buffer.concat([place, Buffer.from(start), data]);
}

const files = many(4000, i => {
    if (i % 4 === 3) return file([0x78, 0x9c], edge(i >> 2));
    let data = i % 3 ? blocks() : byZlib();
    if (i % 50 === 7) data = noise(some(60));
    const start = often(97) ? one([[0x78, 0x9c], [0x78, 0x01], [0x08, 0x1d], [0x58, 0x85]]) : header();
    data = Buffer.concat([Buffer.from(start), data, noise(some(8))]);
    if (often(20)) data = data.subarray(0, some(data.length + 1));
    if (often(20) && data.length) data = Buffer.from(data).fill(some(256), some(data.length)).subarray(0, data.length);
    else if (often(20) && data.length) (data = Buffer.from(data))[some(Math.min(data.length, 200))] ^= 1 << some(8);
    return file([], data);
});
const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), ends = {};
let steps = 0, wrong = 0;
try {
    const names = files.map((file, i) => join(folder, String(i)));
    names.forEach((name, i) => writeFileSync(name, files[i]));
    for (const [p, some] of parts(names, 100).entries()) {
        const options = { encoding: "utf8", maxBuffer: 1 << 29 };
        const [ours, defined] = [["node", [build + "readers/deflate.cjs", ...some]], [build + "native/lake/bin/show", ["--deflate", ...some]]]
            .map(([program, words]) => execFileSync(program, words, options).trimEnd().split("\n\n"));
        for (let k = 0; k < some.length; k++) {
            const a = ours[k].split("\n"), b = defined[k].split("\n"), at = a.findIndex((line, j) => line !== b[j] && b[j] !== "=");
            steps += a.length - 1;
            ends[a.at(-2)[0]] = (ends[a.at(-2)[0]] ?? 0) + 1;
            if (at < 0 && a.length === b.length) continue;
            if (wrong++ < 5) console.log(`file ${100 * p + k}, step ${at} of ${a.length - 1}: ${a[at]?.slice(0, 200)} in C, ${b[at]?.slice(0, 200)} in Lean`);
        }
    }
} finally {
    rmSync(folder, { recursive: true });
}
console.log(`${files.length} streams with ${steps} steps, ${wrong} are different. ${ends[1]} are complete, ${ends[2]} end too early, ${ends[3]} are wrong.`);
if (wrong || !(ends[1] > 300 && ends[2] > 300 && ends[3] > 300)) process.exitCode = 1;

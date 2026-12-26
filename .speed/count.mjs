// Which symbols a lossless WebP file has, and how well one can guess the kind of the next one. node count.mjs ID...
import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const { pictures, folder } = await import(resolve("bench/pictures.mjs"));
const order = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
function open(d) {
    let at = 0; const get = n => { let v = 0; for (let i = 0; i < n; i++, at++) v += (d[at >> 3] >> (at & 7) & 1) * 2 ** i; return v; };
    const peek = n => { let v = 0; for (let i = 0; i < n; i++) v += (d[(at + i) >> 3] >> ((at + i) & 7) & 1) * 2 ** i; return v; }; return { get, peek, at: () => at };
}
const code = lens => { // canonical tree as a map
    const used = lens.map((l, s) => [l, s]).filter(x => x[0]).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    if (used.length <= 1) return { one: used.length ? used[0][1] : 0, lens };
    const map = new Map(); let c = 0, last = used[0][0]; for (const [l, s] of used) { c *= 2 ** (l - last); last = l; map.set(2 ** l + c, s); c++; } return { map, lens };
};
const read = (b, c) => { if (c.one !== undefined) return c.one; let v = 1; for (;;) { v = 2 * v + b.get(1); const s = c.map.get(v); if (s !== undefined) return s; if (v > 65536) throw 0; } };
function readCode(b, size) {
    const lens = Array(size).fill(0);
    if (b.get(1)) { const two = b.get(1); lens[b.get(b.get(1) ? 8 : 1)] = 1; if (two) lens[b.get(8)] = 1; return code(lens); }
    const first = Array(19).fill(0), n = 4 + b.get(4); for (let i = 0; i < n; i++) first[order[i]] = b.get(3); const c = code(first); let most = b.get(1) ? 2 + b.get(2 + 2 * b.get(3)) : size, last = 8;
    for (let i = 0; i < size && most--;) { const s = read(b, c); if (s < 16) { lens[i++] = s; if (s) last = s; } else { let r = s === 16 ? 3 + b.get(2) : s === 17 ? 3 + b.get(3) : 11 + b.get(7); while (r--) lens[i++] = s === 16 ? last : 0; } }
    return code(lens);
}
const extra = (b, s) => { if (s < 4) return s + 1; const e = (s - 2) >> 1; return (2 + (s & 1)) * 2 ** e + b.get(e) + 1; };
// The first cache: 64 sets with 8 lines each, the oldest one goes
class Lines { constructor(name) { this.name = name; this.sets = Array.from({ length: 64 }, () => []); this.miss = {}; }
    see(kind, a) { const l = Math.floor(a / 64), s = this.sets[l % 64], k = s.indexOf(l); if (k >= 0) s.splice(k, 1); else { this.miss[kind] = (this.miss[kind] ?? 0) + 1; if (s.length === 8) s.shift(); } s.push(l); } }
// Several tables with histories of 0 to 64 outcomes; the longest one that knows something decides.
class Guess {
    constructor(name) { this.name = name; this.t = [0, 3, 6, 12, 24, 48].map(n => ({ n, m: new Map() })); this.wrong = 0; this.all = 0; }
    see(h, yes) {
        let p; for (const { n, m } of this.t) { const k = h.slice(-n || h.length); const c = m.get(n ? k : ""); if (c !== undefined && Math.abs(c) > 1 || !n) p = (c ?? 0) > 0; }
        this.all++; if (p !== !!yes) this.wrong++;
        for (const { n, m } of this.t) { const k = n ? h.slice(-n) : "", c = m.get(k) ?? 0; m.set(k, yes ? Math.min(3, c + 1) : Math.max(-3, c - 1)); }
    }
}
function pictureOf(b, w, h, main, info) {
    const cacheBits = b.get(1) ? b.get(4) : 0; let groups = 1, tiles, tw, shift = 0;
    if (main && b.get(1)) { shift = b.get(3) + 2; tw = Math.ceil(w / 2 ** shift); tiles = pictureOf(b, tw, Math.ceil(h / 2 ** shift)).map(p => p >>> 8 & 65535); groups = Math.max(...tiles) + 1; }
    const all = Array.from({ length: groups }, () => [256 + 24 + (cacheBits ? 2 ** cacheBits : 0), 256, 256, 256, 40].map(n => readCode(b, n)));
    const out = new Uint32Array(w * h), cache = new Uint32Array(cacheBits ? 2 ** cacheBits : 1), s = { cacheBits, groups, literals: 0, places: 0, copies: 0, copied: 0, short: 0, lookups: 0, pairs: 0, segments: 0, long: 0, wide: 0, same: 0 }, start = b.at();
    let fresh = 0; const seen = new Uint8Array(cache.length), scan = { copies: 0, chunks: 0, masks: 0, bits: 0, replaced: 0, runs: 0 }, wide = new Lines("wide"), narrow = new Lines("narrow"), slot = 4608 + 2 * (3 * 630 + 410 + 656 + 1024), pairs = { 9: 0, 8: 0 };
    const place = c => Math.imul(0x1e35a7bd, c) >>> (32 - cacheBits);
    const put = (i, c) => { out[i] = c; if (cacheBits) { const p = place(c); if (cache[p] !== c || !seen[p]) { if (seen[p]) fresh = i; seen[p] = 1; cache[p] = c; } } };
    const scanned = (i, n, d) => { if (!cacheBits || !(d > i - fresh)) return; scan.copies++; const before = fresh; let from = i, stop = Math.min(i + n, i + d - (i - fresh)), f2 = fresh;
        for (;;) { for (let c = from; c < stop; c += 16) { scan.chunks++; let any = 0, m = 0; for (let k = c; k < Math.min(c + 16, stop); k++) { const v = out[i - d + (k - i) % d]; const left = k ? k === i ? out[i - 1] : out[i - d + (k - 1 - i) % d] : -1; if (v !== left) { any = 1; scan.bits++; const p = place(v); if (cache[p] !== v || !seen[p]) { m = 1; scan.replaced++; f2 = k; } } } scan.masks += any; scan.missing = (scan.missing ?? 0) + m; } if (f2 === before || stop === i + n) break; from = stop; stop = i + n; } };
    const isPlace = new Guess("place or not"), isCopy = new Guess("copy or literal"), kind = new Guess("copy or not"); let hist = "", before, runs = { };
    for (let i = 0, y = 0; i < w * h;) {
        const g = tiles ? tiles[(Math.floor(i / w) >> shift) * tw + (i % w >> shift)] : 0, c = all[g]; if (g !== before) { s.segments++; before = g; }
        if (main) { const x = b.peek(9); wide.see("table", 1e8 + g * slot + 4 * x); narrow.see("table", 1e8 + g * slot + 4608 + 2 * (x & 255)); }
        const a0 = b.at(), sym = read(b, c[0]), size = b.at() - a0; if (size > 9) s.long++;
        const k = sym < 256 ? "l" : sym < 280 ? "c" : "p"; if (main) { isPlace.see(hist, k === "p"); if (k !== "p") isCopy.see(hist, k === "c"); kind.see(hist, k === "c"); hist = (hist + k).slice(-48); }
        if (k === "l") { s.literals++; const r = read(b, c[1]), bl = read(b, c[2]), al = read(b, c[3]); if (b.at() - a0 - size > 9) s.wide++; put(i++, ((al << 24 | r << 16 | sym << 8 | bl) >>> 0)); }
        else if (k === "c") { const n = extra(b, sym - 256), far = extra(b, read(b, c[4])); let d;
            if (far > 120) d = far - 120; else { const [dx, dy] = near(far); d = Math.max(1, dx + dy * w); }
            s.copies++; s.copied += n; if (n <= 4) s.short++; const m = 32 - Math.clz32(n); runs[m] = (runs[m] ?? 0) + 1; scanned(i, n, d); for (let j = 0; j < n && i < w * h; j++, i++) { if (main && !(i & 15)) for (const l of [wide, narrow]) { l.see("source", 4 * (i - d)); l.see("out", 4 * i); } put(i, out[i - d]); } }
        else { s.places++; const v = cache[sym - 280]; if (i && v === out[i - 1]) s.same++; for (const l of [wide, narrow]) { l.see("cache", 9e8 + 4 * (sym - 280)); l.see("out", 4 * i); } put(i++, v); }
    }
    if (main) { Object.assign(info, s, { bits: b.at() - start, wrongPlace: isPlace.wrong, wrongCopy: isCopy.wrong, wrongCopyAlone: kind.wrong, runs, scan, wideMiss: wide.miss, narrowMiss: narrow.miss }); }
    return out;
}
const nearList = []; for (let y = 0; y <= 7; y++) for (let x = -8; x <= 8; x++) if (y || x > 0) nearList.push([x, y]);
const text = "0x18 0x07 0x17 0x19 0x28 0x06 0x27 0x29 0x16 0x1a 0x26 0x2a 0x38 0x05 0x37 0x39 0x15 0x1b 0x36 0x3a 0x25 0x2b 0x48 0x04 0x47 0x49 0x14 0x1c 0x35 0x3b 0x46 0x4a 0x24 0x2c 0x58 0x45 0x4b 0x34 0x3c 0x03 0x57 0x59 0x13 0x1d 0x56 0x5a 0x23 0x2d 0x44 0x4c 0x55 0x5b 0x33 0x3d 0x68 0x02 0x67 0x69 0x12 0x1e 0x66 0x6a 0x22 0x2e 0x54 0x5c 0x43 0x4d 0x65 0x6b 0x32 0x3e 0x78 0x01 0x77 0x79 0x53 0x5d 0x11 0x1f 0x64 0x6c 0x42 0x4e 0x76 0x7a 0x21 0x2f 0x75 0x7b 0x31 0x3f 0x63 0x6d 0x52 0x5e 0x00 0x74 0x7c 0x41 0x4f 0x10 0x20 0x62 0x6e 0x30 0x73 0x7d 0x51 0x5f 0x40 0x72 0x7e 0x61 0x6f 0x50 0x71 0x7f 0x60 0x70".split(" ").map(Number);
const near = f => { const v = text[f - 1]; return [8 - (v & 15), v >> 4]; };
for (const id of process.argv.slice(2)) {
    const p = pictures.find(p => p.group === "screens-webp" && p.id.endsWith("/" + id)), f = readFileSync(folder + p.file); let at = 12; while (f.toString("latin1", at, at + 4) !== "VP8L") at += 8 + ((f.readUInt32LE(at + 4) + 1) & ~1);
    const b = open(f.subarray(at + 9)), w = b.get(14) + 1, h = b.get(14) + 1; b.get(4); let mw = w; const kinds = [];
    while (b.get(1)) { const t = b.get(2); kinds.push("PCGT"[t]); if (t < 2) { const n = b.get(3) + 2; pictureOf(b, Math.ceil(mw / 2 ** n), Math.ceil(h / 2 ** n)); } else if (t === 3) { const n = b.get(8) + 1; pictureOf(b, n, 1); mw = Math.ceil(mw / (n <= 2 ? 8 : n <= 4 ? 4 : n <= 16 ? 2 : 1)); } }
    const info = {}; pictureOf(b, mw, h, 1, info); console.log(id, `${w}x${h}`, kinds.join(""), JSON.stringify(info));
}
